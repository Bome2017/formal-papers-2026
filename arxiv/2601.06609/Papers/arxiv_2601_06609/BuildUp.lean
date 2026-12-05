module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Symplectic
   Hulls over a Non-Unital Ring", arXiv:2601.06609 (v1), https://arxiv.org/abs/2601.06609.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06609.SymplecticHulls

/-!
# Build-Up Constructions for Symplectic Hulls over `E`

This module formalizes Section 4 of `Symplectic_Hulls_over_a_Non-Unital_Ring.tex`
(`arXiv:2601.06609v1`, lines 534–958): the symplectic Gram-matrix hull-dimension formula of
Li and Zhu (`Thm4`), Construction I (with its repaired parity-check matrix and `τ`/`ζ`
discrepancy witnesses), Construction II (with its universal refutation of part (b) and standing
non-vacuity witness), and the two worked examples constructing free `[8, 3]`, `[10, 3]`,
`[10, 4]`, and `[12, 4]` codes.

## Main declarations

* `Thm4`: `finrank_symplecticHull_eq_finrank_sub_rank`,
  `finrank_symplecticHull_eq_card_sub_rank`, `finrank_symplecticHull_eq_card_sub_rank_of_charTwo`.
* Construction I: `constIMatG`, `constIBinMatG`, `constructionI_a`, `constIMatHWith`,
  `constIMatH`, `constIBinMatH`, `constructionI_b_repaired`,
  `constIMatH_tau_not_isSympParityCheckMatrix`, `constIMatH_zeta_not_isSympParityCheckMatrix`.
* Construction II: `constIIMatG`, `constIIBinMatG`, `constructionII_a`, `constIIMatH`,
  `constIIBinMatH`, `constructionII_b_not_isSympParityCheckMatrix`, `not_constructionII_b`,
  `constructionII_b_hypotheses_nonvacuous`.
* Worked examples: `ex893M`, `ex893G`, `ex893x`, `ex893G1`, `ex893G2`, `example893_base`,
  `example893_constI`, `example893_constII`, `ex933M`, `ex933G`, `ex933x`, `ex933G1`, `ex933G2`,
  `example933_base`, `example933_constI`, `example933_constII`.

## Formalization Notes

* **Construction I(b) (lines 567–584)**: the `z_j` column entries in `H'` omit the factor `κ`
  (`constIMatH_tau_not_isSympParityCheckMatrix`, `constIMatH_zeta_not_isSympParityCheckMatrix`);
  replacing `z_j` with `z_j • ERing.kappa` gives a valid symplectic parity-check matrix
  (`constructionI_b_repaired`).
* **Construction II(b) (lines 726–742)**: under all stated hypotheses, `H'` cannot be a
  symplectic parity-check matrix of `D` (`constructionII_b_not_isSympParityCheckMatrix`,
  `not_constructionII_b`), while all hypotheses are jointly satisfiable
  (`constructionII_b_hypotheses_nonvacuous`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_06609

open Matrix

/-! ### 1. Symplectic Gram-matrix hull-dimension theorem (`Thm4`) -/

section Thm4

/-- Symplectic hull dimension formula (subspace-dimension form) via the symplectic Gram matrix
`G * (Matrix.J ι F)ᵀ * Gᵀ`. -/
theorem finrank_symplecticHull_eq_finrank_sub_rank {F ι ρ : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] [Fintype ρ] {S : Submodule F ((ι → F) × (ι → F))}
    {G : Matrix ρ (ι ⊕ ι) F}
    (hG : S.map (CodingTheory.sumProdEquiv F ι).toLinearMap = G.generatedBy) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Module.finrank F S - (G * (Matrix.J ι F)ᵀ * Gᵀ).rank :=
  CodingTheory.finrank_symplecticHull_eq_finrank_sub_rank hG

/-- Symplectic hull dimension formula (full-row-rank form) over a field `F`. -/
theorem finrank_symplecticHull_eq_card_sub_rank {F ι ρ : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] [Fintype ρ] {S : Submodule F ((ι → F) × (ι → F))}
    {G : Matrix ρ (ι ⊕ ι) F}
    (hG : S.map (CodingTheory.sumProdEquiv F ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent F G.row) :
    Module.finrank F (TauCeti.symplecticHull S) =
      Fintype.card ρ - (G * (Matrix.J ι F)ᵀ * Gᵀ).rank :=
  CodingTheory.finrank_symplecticHull_eq_card_sub_rank hG hli

/-- Binary (`ZMod 2`) symplectic hull dimension formula using `Matrix.fromBlocks 0 1 1 0`. -/
theorem finrank_symplecticHull_eq_card_sub_rank_of_charTwo {ι ρ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ρ] {S : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    {G : Matrix ρ (ι ⊕ ι) (ZMod 2)}
    (hG : S.map (CodingTheory.sumProdEquiv (ZMod 2) ι).toLinearMap = G.generatedBy)
    (hli : LinearIndependent (ZMod 2) G.row) :
    Module.finrank (ZMod 2) (TauCeti.symplecticHull S) =
      Fintype.card ρ - (G * Matrix.fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0 * Gᵀ).rank :=
  CodingTheory.finrank_symplecticHull_eq_card_sub_rank_of_charTwo hG hli

end Thm4

/-! ### 2. Shared linear-algebra helpers -/

section Helpers

private lemma linearIndependent_rows_of_resCode_map_eq {n k : ℕ} {C : ECode (Fin n)}
    (hfree : C.IsFree) (hk : C.eRank = k) {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)}
    (hG : C.resCode.map
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy) :
    LinearIndependent (ZMod 2) G.row := by
  have hdim : Module.finrank (ZMod 2) C.resCode = k := by
    rw [← ECode.resDim_def, ← hfree.eRank_eq_resDim, hk]
  have hrank : G.rank = k := by
    rw [← Matrix.finrank_generatedBy, ← hG,
      LinearEquiv.finrank_map_eq (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)) C.resCode, hdim]
  have hfin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G.row)) =
      Fintype.card (Fin k) := by
    rw [← G.rank_eq_finrank_span_row, hrank, Fintype.card_fin]
  exact linearIndependent_iff_card_eq_finrank_span.mpr hfin.symm

private lemma resDim_le_two_mul {n : ℕ} (C : ECode (Fin n)) : C.resDim ≤ 2 * n := by
  rw [ECode.resDim_def]
  simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul] using
    Submodule.finrank_le C.resCode

private lemma rank_consZero {k : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (M₀ : Matrix (Fin k) (Fin k) F)
    (hrow0 : ∀ j, M 0 j = 0) (hcol0 : ∀ i, M i 0 = 0)
    (hblock : ∀ i j : Fin k, M i.succ j.succ = M₀ i j) : M.rank = M₀.rank := by
  classical
  let f : (Fin k → F) →ₗ[F] (Fin (k + 1) → F) :=
    { toFun := fun u ↦ Fin.cons (0 : F) u
      map_add' := fun u v ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun c u ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i }
  have hf_inj : Function.Injective f := fun u v h ↦ by ext i; simpa [f] using congrFun h i.succ
  have hmul : ∀ v : Fin (k + 1) → F, M *ᵥ v = f (M₀ *ᵥ Fin.tail v) := fun v ↦ by
    ext i
    refine Fin.cases (by simp [f, Matrix.mulVec, dotProduct, hrow0]) (fun i' ↦ ?_) i
    simp [f, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hcol0, hblock]; rfl
  have hrange : LinearMap.range M.mulVecLin = (LinearMap.range M₀.mulVecLin).map f := by
    ext w; rw [LinearMap.mem_range, Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩; exact ⟨M₀ *ᵥ Fin.tail v, ⟨Fin.tail v, rfl⟩, (hmul v).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨Fin.cons (0 : F) u, by rw [Matrix.mulVecLin_apply, hmul]; simp [Fin.tail_cons]⟩
  rw [Matrix.rank, Matrix.rank, hrange]
  exact (Submodule.equivMapOfInjective f hf_inj (LinearMap.range M₀.mulVecLin)).finrank_eq.symm

private lemma linearIndependent_rows_of_head_one {k : ℕ} {ι ι₀ : Type*}
    (M : Matrix (Fin (k + 1)) ι (ZMod 2)) (G : Matrix (Fin k) ι₀ (ZMod 2))
    (col0 : ι) (colMap : ι₀ → ι) (h0 : M 0 col0 = 1) (hM0 : ∀ i : Fin k, M i.succ col0 = 0)
    (hcol : ∀ (i : Fin k) (c : ι₀), M i.succ (colMap c) = G i c)
    (hli : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) M.row := by
  rw [Fintype.linearIndependent_iff]; intro a ha r
  have ha0 : a 0 = 0 := by
    have h := congrFun ha col0
    simpa [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      Fin.sum_univ_succ, h0, hM0] using h
  have hsum : ∑ i : Fin k, a i.succ • G.row i = 0 := by
    ext c
    have h := congrFun ha (colMap c)
    simpa [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      Fin.sum_univ_succ, ha0, hcol] using h
  exact Fin.cases ha0 ((Fintype.linearIndependent_iff.mp hli) _ hsum) r

private lemma charTwo_sympGram_apply {ρ ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ρ (ι ⊕ ι) (ZMod 2)) (r s : ρ) :
    (A * (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) * Aᵀ) r s =
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (A.row r))
        ((CodingTheory.sumProdEquiv (ZMod 2) ι).symm (A.row s)) := by
  rw [Matrix.mul_apply, TauCeti.symplecticForm_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, CodingTheory.sumProdEquiv_symm_apply,
    Function.comp_apply, Matrix.row_apply, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, sub_eq_add_neg,
    CharTwo.neg_eq]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_) <;> simp [Finset.sum_ite_eq']

private lemma symplecticForm_zmod2_symm {ι : Type*} [Fintype ι]
    (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    TauCeti.symplecticForm u v = TauCeti.symplecticForm v u := by
  rw [TauCeti.symplecticForm_apply, TauCeti.symplecticForm_apply, dotProduct_comm u.1,
    dotProduct_comm u.2, sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq,
    add_comm]

private lemma buildUp_params_of_kappaLift {n m k l : ℕ} {C : ECode (Fin n)} (hfree : C.IsFree)
    (hk : C.eRank = k) (hl : C.sympHull.eRank = l)
    {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)}
    (hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy)
    (G' : Matrix (Fin (k + 1)) (Fin m ⊕ Fin m) (ZMod 2))
    (hliG' : LinearIndependent (ZMod 2) G'.row)
    (h0 : ∀ i : Fin k,
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).symm (G'.row 0))
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).symm (G'.row i.succ)) = 0)
    (hblk : ∀ i j : Fin k,
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).symm (G'.row i.succ))
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).symm (G'.row j.succ)) =
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i))
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row j))) :
    (generatedBy (kappaLiftMatrix G')).IsFree ∧
      (generatedBy (kappaLiftMatrix G')).eRank = k + 1 ∧
      (generatedBy (kappaLiftMatrix G')).sympHull.eRank = l + 1 := by
  have hliG := linearIndependent_rows_of_resCode_map_eq hfree hk hG
  have hDfree := isFree_generatedBy_kappaLiftMatrix G'
  have hDrank : (generatedBy (kappaLiftMatrix G')).eRank = k + 1 := by
    rw [eRank_generatedBy_kappaLiftMatrix, hliG'.rank_matrix, Fintype.card_fin]
  let Jm : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) := Matrix.fromBlocks 0 1 1 0
  let Jn : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) := Matrix.fromBlocks 0 1 1 0
  have hGramRank : (G' * Jm * G'ᵀ).rank = (G * Jn * Gᵀ).rank := by
    refine rank_consZero _ _ (fun j ↦ ?_) (fun i ↦ ?_) fun i j ↦ ?_
    · refine Fin.cases ?_ (fun i ↦ ?_) j <;> rw [charTwo_sympGram_apply]
      · exact TauCeti.isAlt_symplecticForm _
      · exact h0 i
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> rw [charTwo_sympGram_apply]
      · exact TauCeti.isAlt_symplecticForm _
      · rw [symplecticForm_zmod2_symm]; exact h0 j
    · rw [charTwo_sympGram_apply, charTwo_sympGram_apply]; exact hblk i j
  have hDres : (generatedBy (kappaLiftMatrix G')).resCode.map
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).toLinearMap = G'.generatedBy := by
    rw [generatedBy_kappaLiftMatrix_resCode]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin m)).surjective _
  have hl_eq : l = k - (G * Jn * Gᵀ).rank := by
    rw [← hl, hfree.eRank_sympHull_eq_finrank_symplecticHull,
      finrank_symplecticHull_eq_card_sub_rank_of_charTwo hG hliG, Fintype.card_fin]
  have hle : (G * Jn * Gᵀ).rank ≤ k := by
    simpa [Fintype.card_fin] using (G * Jn * Gᵀ).rank_le_card_height
  have hDhull : (generatedBy (kappaLiftMatrix G')).sympHull.eRank = l + 1 := by
    rw [hDfree.eRank_sympHull_eq_finrank_symplecticHull,
      finrank_symplecticHull_eq_card_sub_rank_of_charTwo hDres hliG', Fintype.card_fin, hGramRank]
    omega
  exact ⟨hDfree, hDrank, hDhull⟩

end Helpers

/-! ### 3. Construction I (lines 546–584, including repaired parity-check matrix) -/

section ConstructionI

/-- Binary generator matrix `G₁` for the residue code in Construction I(a). -/
def constIBinMatG {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun r c ↦
    Fin.cases (Sum.elim (Fin.cases 1 x.1) (Fin.cases 1 x.2) c)
      (fun i ↦ Sum.elim (Fin.cases 0 fun j ↦ G i (.inl j))
        (Fin.cases 0 fun j ↦ G i (.inr j)) c) r

/-- Generator matrix `G'` over `ERing` in Construction I(a). -/
def constIMatG {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ERing :=
  Matrix.of fun r c ↦
    Fin.cases
      (Sum.elim (Fin.cases ERing.kappa fun j ↦ x.1 j • ERing.kappa)
        (Fin.cases ERing.kappa fun j ↦ x.2 j • ERing.kappa) c)
      (fun i ↦ Sum.elim (Fin.cases 0 fun j ↦ G i (.inl j) • ERing.kappa)
        (Fin.cases 0 fun j ↦ G i (.inr j) • ERing.kappa) c) r

theorem constIBinMatG_def {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIBinMatG G x = Matrix.of fun r c ↦
      Fin.cases (Sum.elim (Fin.cases 1 x.1) (Fin.cases 1 x.2) c)
        (fun i ↦ Sum.elim (Fin.cases 0 fun j ↦ G i (.inl j))
          (Fin.cases 0 fun j ↦ G i (.inr j)) c) r := by rfl

theorem constIMatG_def {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIMatG G x = Matrix.of fun r c ↦
      Fin.cases
        (Sum.elim (Fin.cases ERing.kappa fun j ↦ x.1 j • ERing.kappa)
          (Fin.cases ERing.kappa fun j ↦ x.2 j • ERing.kappa) c)
        (fun i ↦ Sum.elim (Fin.cases 0 fun j ↦ G i (.inl j) • ERing.kappa)
          (Fin.cases 0 fun j ↦ G i (.inr j) • ERing.kappa) c) r := by rfl

@[simp, grind =] theorem constIBinMatG_zero_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (j : Fin (n + 1)) : constIBinMatG G x 0 (.inl j) = Fin.cases 1 x.1 j := by rfl
@[simp, grind =] theorem constIBinMatG_zero_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (j : Fin (n + 1)) : constIBinMatG G x 0 (.inr j) = Fin.cases 1 x.2 j := by rfl
@[simp, grind =] theorem constIBinMatG_succ_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin k) (j : Fin (n + 1)) :
    constIBinMatG G x i.succ (.inl j) = Fin.cases 0 (fun t ↦ G i (.inl t)) j := by rfl
@[simp, grind =] theorem constIBinMatG_succ_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin k) (j : Fin (n + 1)) :
    constIBinMatG G x i.succ (.inr j) = Fin.cases 0 (fun t ↦ G i (.inr t)) j := by rfl

@[simp, grind =] theorem constIMatG_zero_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (j : Fin (n + 1)) :
    constIMatG G x 0 (.inl j) = Fin.cases ERing.kappa (fun t ↦ x.1 t • ERing.kappa) j := by rfl
@[simp, grind =] theorem constIMatG_zero_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (j : Fin (n + 1)) :
    constIMatG G x 0 (.inr j) = Fin.cases ERing.kappa (fun t ↦ x.2 t • ERing.kappa) j := by rfl
@[simp, grind =] theorem constIMatG_succ_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin k) (j : Fin (n + 1)) :
    constIMatG G x i.succ (.inl j) = Fin.cases 0 (fun t ↦ G i (.inl t) • ERing.kappa) j := by
  rfl
@[simp, grind =] theorem constIMatG_succ_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin k) (j : Fin (n + 1)) :
    constIMatG G x i.succ (.inr j) = Fin.cases 0 (fun t ↦ G i (.inr t) • ERing.kappa) j := by
  rfl

/-- The Construction I matrix `constIMatG G x` is the `κ`-lift of `constIBinMatG G x`. -/
@[simp] theorem kappaLiftMatrix_constIBinMatG {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    kappaLiftMatrix (constIBinMatG G x) = constIMatG G x := by
  refine Matrix.ext fun r c ↦ ?_
  rcases c with j | j <;> refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ j <;> simp

private lemma linearIndependent_constIBinMatG {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) (constIBinMatG G x).row :=
  linearIndependent_rows_of_head_one (constIBinMatG G x) G (.inl 0) (Sum.map Fin.succ Fin.succ)
    rfl (fun i ↦ by simp) (fun i c ↦ by cases c <;> simp) hli

/-- **Construction I(a)**: extending a free `[2n, k]` code with symplectic hull rank `l`
by an orthogonal binary vector `x` yields a free `[2n + 2, k + 1]` code with hull rank `l + 1`. -/
theorem constructionI_a {n k l : ℕ} {C : ECode (Fin n)} (hfree : C.IsFree) (hk : C.eRank = k)
    (hl : C.sympHull.eRank = l) {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)}
    (hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy)
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hx : ∀ i, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) :
    (generatedBy (constIMatG G x)).IsFree ∧
      (generatedBy (constIMatG G x)).eRank = k + 1 ∧
      (generatedBy (constIMatG G x)).sympHull.eRank = l + 1 := by
  rw [← kappaLiftMatrix_constIBinMatG]
  refine buildUp_params_of_kappaLift hfree hk hl hG (constIBinMatG G x)
    (linearIndependent_constIBinMatG G x (linearIndependent_rows_of_resCode_map_eq hfree hk hG))
    (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [TauCeti.symplecticForm_apply]
    simp only [CodingTheory.sumProdEquiv_symm_apply, Function.comp_apply, Matrix.row_apply,
      dotProduct, Fin.sum_univ_succ, constIBinMatG_zero_inl, constIBinMatG_succ_inr,
      constIBinMatG_zero_inr, constIBinMatG_succ_inl, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_add]
    simpa [TauCeti.symplecticForm_apply, dotProduct] using hx i
  · rw [TauCeti.symplecticForm_apply, TauCeti.symplecticForm_apply]
    simp [dotProduct, Fin.sum_univ_succ]

/-- Binary parity-check matrix `H₁` for the residue code in Construction I(b). -/
def constIBinMatH {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (2 * n - k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) (ZMod 2) :=
  let delta := TauCeti.symplecticForm x y
  let z := fun j ↦
    TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j))
  Matrix.of fun r c ↦
    Fin.cases (Sum.elim (Fin.cases 1 y.1) (Fin.cases (1 + delta) y.2) c)
      (fun j ↦ Sum.elim (Fin.cases 0 fun i ↦ H j (.inl i))
        (Fin.cases (z j) fun i ↦ H j (.inr i)) c) r

/-- Parameterized parity-check matrix `H'` over `ERing` where `z_j` is embedded via `c : ERing`
(`ERing.kappa` gives the repaired matrix; `ERing.tau` and `ERing.zeta` witness the omission of
`κ` in the paper). -/
def constIMatHWith (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (2 * n - k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ERing :=
  let delta := TauCeti.symplecticForm x y
  let z := fun j ↦
    TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j))
  Matrix.of fun r d ↦
    Fin.cases
      (Sum.elim (Fin.cases ERing.kappa fun i ↦ y.1 i • ERing.kappa)
        (Fin.cases ((1 + delta) • ERing.kappa) fun i ↦ y.2 i • ERing.kappa) d)
      (fun j ↦ Sum.elim (Fin.cases 0 fun i ↦ H j (.inl i) • ERing.kappa)
        (Fin.cases (z j • c) fun i ↦ H j (.inr i) • ERing.kappa) d) r

/-- Repaired parity-check matrix `H'` for Construction I(b), restoring `κ` on each `z_j`. -/
def constIMatH {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (2 * n - k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ERing :=
  constIMatHWith ERing.kappa H x y

theorem constIBinMatH_def {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIBinMatH H x y =
      let delta := TauCeti.symplecticForm x y
      let z := fun j ↦
        TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j))
      Matrix.of fun r c ↦
        Fin.cases (Sum.elim (Fin.cases 1 y.1) (Fin.cases (1 + delta) y.2) c)
          (fun j ↦ Sum.elim (Fin.cases 0 fun i ↦ H j (.inl i))
            (Fin.cases (z j) fun i ↦ H j (.inr i)) c) r := by rfl

theorem constIMatHWith_def (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIMatHWith c H x y =
      let delta := TauCeti.symplecticForm x y
      let z := fun j ↦
        TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j))
      Matrix.of fun r d ↦
        Fin.cases
          (Sum.elim (Fin.cases ERing.kappa fun i ↦ y.1 i • ERing.kappa)
            (Fin.cases ((1 + delta) • ERing.kappa) fun i ↦ y.2 i • ERing.kappa) d)
          (fun j ↦ Sum.elim (Fin.cases 0 fun i ↦ H j (.inl i) • ERing.kappa)
            (Fin.cases (z j • c) fun i ↦ H j (.inr i) • ERing.kappa) d) r := by rfl

theorem constIMatH_def {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIMatH H x y = constIMatHWith ERing.kappa H x y := by rfl

@[simp, grind =] theorem constIBinMatH_zero_inl {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 1)) :
    constIBinMatH H x y 0 (.inl i) = Fin.cases 1 y.1 i := by rfl
@[simp, grind =] theorem constIBinMatH_zero_inr {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 1)) :
    constIBinMatH H x y 0 (.inr i) = Fin.cases (1 + TauCeti.symplecticForm x y) y.2 i := by rfl
@[simp, grind =] theorem constIBinMatH_succ_inl {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 1)) :
    constIBinMatH H x y j.succ (.inl i) = Fin.cases 0 (fun t ↦ H j (.inl t)) i := by rfl
@[simp, grind =] theorem constIBinMatH_succ_inr {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 1)) :
    constIBinMatH H x y j.succ (.inr i) =
      Fin.cases
        (TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)))
        (fun t ↦ H j (.inr t)) i := by rfl

@[simp, grind =] theorem constIMatHWith_zero_inl (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 1)) :
    constIMatHWith c H x y 0 (.inl i) =
      Fin.cases ERing.kappa (fun t ↦ y.1 t • ERing.kappa) i := by rfl
@[simp, grind =] theorem constIMatHWith_zero_inr (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 1)) :
    constIMatHWith c H x y 0 (.inr i) =
      Fin.cases ((1 + TauCeti.symplecticForm x y) • ERing.kappa)
        (fun t ↦ y.2 t • ERing.kappa) i := by rfl
@[simp, grind =] theorem constIMatHWith_succ_inl (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 1)) :
    constIMatHWith c H x y j.succ (.inl i) =
      Fin.cases 0 (fun t ↦ H j (.inl t) • ERing.kappa) i := by rfl
@[simp, grind =] theorem constIMatHWith_succ_inr (c : ERing) {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 1)) :
    constIMatHWith c H x y j.succ (.inr i) =
      Fin.cases
        (TauCeti.symplecticForm x ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)) •
          c)
        (fun t ↦ H j (.inr t) • ERing.kappa) i := by rfl

/-- The repaired Construction I(b) matrix `constIMatH H x y` is the `κ`-lift of
`constIBinMatH H x y`. -/
@[simp] theorem kappaLiftMatrix_constIBinMatH {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    kappaLiftMatrix (constIBinMatH H x y) = constIMatH H x y := by
  refine Matrix.ext fun r c ↦ ?_
  rcases c with j | j <;> refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ j <;>
    simp [constIMatH_def]

/-- **Construction I(b) (repaired)**: replacing `z_j` with `z_j • κ` yields a valid symplectic
parity-check matrix for the Construction I(a) code `D` (without requiring `x` to be orthogonal
to `G`). -/
theorem constructionI_b_repaired {n k : ℕ} {C : ECode (Fin n)} (hfree : C.IsFree)
    (hk : C.eRank = k) {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)}
    (hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2)}
    (hH : IsBinSympParityCheckMatrix C.resCode H)
    {y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hy : y ∈ TauCeti.symplecticDual C.resCode) :
    (generatedBy (constIMatG G x)).IsSympParityCheckMatrix (constIMatH H x y) := by
  let D := generatedBy (constIMatG G x)
  have hDfree : D.IsFree := by
    dsimp [D]; rw [← kappaLiftMatrix_constIBinMatG]; exact isFree_generatedBy_kappaLiftMatrix _
  rw [← kappaLiftMatrix_constIBinMatH]
  refine hDfree.isSympParityCheckMatrix_kappaLiftMatrix ?_
  rw [isBinSympParityCheckMatrix_def]
  have hDres : D.resCode = (constIBinMatG G x).generatedBy.comap
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).toLinearMap := by
    dsimp [D]; rw [← kappaLiftMatrix_constIBinMatG, generatedBy_kappaLiftMatrix_resCode]
  have hk_le : k ≤ 2 * n := by rw [← hk, hfree.eRank_eq_resDim]; exact resDim_le_two_mul C
  have hdimC : Module.finrank (ZMod 2) C.resCode = k := by
    rw [← ECode.resDim_def, ← hfree.eRank_eq_resDim, hk]
  have hsumC := CodingTheory.finrank_add_finrank_symplecticDual C.resCode
  rw [Fintype.card_fin, hdimC] at hsumC
  have hrankH : H.rank = 2 * n - k := by
    rw [isBinSympParityCheckMatrix_def] at hH
    rw [← Matrix.finrank_generatedBy, ← hH,
      LinearEquiv.finrank_map_eq (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)) _]
    omega
  have hliH : LinearIndependent (ZMod 2) H.row := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    rw [Set.finrank, ← H.rank_eq_finrank_span_row, hrankH, Fintype.card_fin]
  have hliH1 : LinearIndependent (ZMod 2) (constIBinMatH H x y).row :=
    linearIndependent_rows_of_head_one (constIBinMatH H x y) H (.inl 0)
      (Sum.map Fin.succ Fin.succ) rfl (fun _ ↦ by simp) (fun _ c ↦ by cases c <;> simp) hliH
  have hliG1 := linearIndependent_constIBinMatG G x
    (linearIndependent_rows_of_resCode_map_eq hfree hk hG)
  have hdimD : Module.finrank (ZMod 2) D.resCode = k + 1 := by
    rw [hDres, ← LinearEquiv.finrank_map_eq
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))) _,
      Submodule.map_comap_eq_of_surjective
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).surjective,
      Matrix.finrank_generatedBy, hliG1.rank_matrix, Fintype.card_fin]
  have hsumD := CodingTheory.finrank_add_finrank_symplecticDual D.resCode
  rw [Fintype.card_fin, hdimD] at hsumD
  have hrowG : ∀ i : Fin k,
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i) ∈ C.resCode := fun i ↦ by
    have hi : G.row i ∈ C.resCode.map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap := by
      rw [hG]; exact G.row_mem_generatedBy i
    obtain ⟨w, hw, hweq⟩ := hi
    rwa [← hweq, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hy_G : ∀ i : Fin k,
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) y =
        0 := fun i ↦ TauCeti.mem_symplecticDual.mp hy _ (hrowG i)
  have hs_G : ∀ (j : Fin (2 * n - k)) (i : Fin k),
      TauCeti.symplecticForm ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i))
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)) = 0 := fun j i ↦ by
    rw [isBinSympParityCheckMatrix_def] at hH
    have hj : H.row j ∈ (TauCeti.symplecticDual C.resCode).map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap := by
      rw [hH]; exact H.row_mem_generatedBy j
    obtain ⟨w, hw, hweq⟩ := hj
    have hmem_s : (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j) ∈
        TauCeti.symplecticDual C.resCode := by
      rwa [← hweq, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact TauCeti.mem_symplecticDual.mp hmem_s _ (hrowG i)
  have hle_dual : (constIBinMatH H x y).generatedBy ≤
      (TauCeti.symplecticDual D.resCode).map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).toLinearMap := by
    rw [Matrix.generatedBy_le_iff]; intro r
    refine ⟨(CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).symm
        ((constIBinMatH H x y).row r), ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [SetLike.mem_coe, TauCeti.mem_symplecticDual]; intro u hu
    rw [hDres, Submodule.mem_comap, LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff] at hu
    obtain ⟨a, ha⟩ := hu
    have hu_sum : u = ∑ i : Fin (k + 1), a i •
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).symm ((constIBinMatG G x).row i) := by
      have ha' := congrArg (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))).symm ha
      rw [LinearEquiv.symm_apply_apply, Matrix.vecMul_eq_sum, map_sum] at ha'
      rw [← ha']; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    rw [hu_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]; right
    rw [TauCeti.symplecticForm_apply]
    cases r using Fin.cases <;> cases i using Fin.cases with
    | zero =>
      simp only [CodingTheory.sumProdEquiv_symm_apply, Function.comp_apply, Matrix.row_apply,
        dotProduct, Fin.sum_univ_succ, constIBinMatG_zero_inl, constIBinMatH_zero_inr,
        constIBinMatG_zero_inr, constIBinMatH_zero_inl, constIBinMatH_succ_inr,
        constIBinMatH_succ_inl, Fin.cases_zero, Fin.cases_succ, mul_one, one_mul, mul_zero,
        zero_add, TauCeti.symplecticForm_apply, dotProduct]
      first
      | exact (by decide : ∀ a b : ZMod 2, 1 + (a - b) + a - (1 + b) = 0) _ _
      | exact (by decide : ∀ a b : ZMod 2, a - b + a - b = 0) _ _
    | succ i' =>
      simp only [CodingTheory.sumProdEquiv_symm_apply, Function.comp_apply, Matrix.row_apply,
        dotProduct, Fin.sum_univ_succ, constIBinMatG_succ_inl, constIBinMatH_zero_inr,
        constIBinMatG_succ_inr, constIBinMatH_zero_inl, constIBinMatH_succ_inr,
        constIBinMatH_succ_inl, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      first
      | simpa [TauCeti.symplecticForm_apply, dotProduct] using hy_G i'
      | simpa [TauCeti.symplecticForm_apply, dotProduct] using hs_G _ i'
  symm; refine Submodule.eq_of_le_of_finrank_eq hle_dual ?_
  rw [Matrix.finrank_generatedBy, hliH1.rank_matrix, Fintype.card_fin,
    LinearEquiv.finrank_map_eq (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 1))) _]
  omega

private def witnessG_I : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  (!![1, 0, 0, 0] : Matrix (Fin 1) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv

private def witnessH_I : Matrix (Fin 3) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1] :
    Matrix (Fin 3) (Fin 4) (ZMod 2)).submatrix id finSumFinEquiv

private lemma finSumFin2_0 : finSumFinEquiv (m := 2) (n := 2) (.inl 0) = 0 := by decide
private lemma finSumFin2_1 : finSumFinEquiv (m := 2) (n := 2) (.inl 1) = 1 := by decide
private lemma finSumFin2_2 : finSumFinEquiv (m := 2) (n := 2) (.inr 0) = 2 := by decide
private lemma finSumFin2_3 : finSumFinEquiv (m := 2) (n := 2) (.inr 1) = 3 := by decide

private lemma witnessG_I_vecMul (a : Fin 1 → ZMod 2) :
    a ᵥ* witnessG_I = Sum.elim ![a 0, 0] ![0, 0] := by
  ext (c | c) <;> fin_cases c <;>
    simp [Matrix.vecMul_eq_sum, witnessG_I,
      finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]

private lemma witnessH_I_vecMul (a : Fin 3 → ZMod 2) :
    a ᵥ* witnessH_I = Sum.elim ![a 0, a 1] ![0, a 2] := by
  ext (c | c) <;> fin_cases c <;>
    simp [Matrix.vecMul_eq_sum, Fin.sum_univ_three, witnessH_I,
      finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]

private lemma witnessI_setup :
    let C := generatedBy (kappaLiftMatrix witnessG_I)
    let x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (![0, 0], ![0, 1])
    let y : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (0, 0)
    C.IsFree ∧ C.eRank = 1 ∧
      C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap =
        witnessG_I.generatedBy ∧
      (∀ i, TauCeti.symplecticForm x
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessG_I.row i)) = 0) ∧
      IsBinSympParityCheckMatrix C.resCode witnessH_I ∧
      y ∈ TauCeti.symplecticDual C.resCode ∧
      TauCeti.symplecticForm x
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessH_I.row 1)) = 1 := by
  intro C x y
  have hfree : C.IsFree := isFree_generatedBy_kappaLiftMatrix witnessG_I
  have hliG : LinearIndependent (ZMod 2) witnessG_I.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha r; fin_cases r
    simpa [witnessG_I, finSumFin2_0] using congrFun ha (.inl 0)
  have hrank : C.eRank = 1 := by
    rw [eRank_generatedBy_kappaLiftMatrix, hliG.rank_matrix, Fintype.card_fin]
  have hCres : C.resCode = witnessG_I.generatedBy.comap
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap :=
    generatedBy_kappaLiftMatrix_resCode witnessG_I
  have hmapG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).toLinearMap =
      witnessG_I.generatedBy := by
    rw [hCres]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).surjective _
  have hx : ∀ i, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessG_I.row i)) = 0 := by
    intro i; fin_cases i
    simp [x, witnessG_I, TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two,
      finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  have hdual_mem : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      u ∈ TauCeti.symplecticDual C.resCode ↔ u.2 0 = 0 := by
    intro u; rw [TauCeti.mem_symplecticDual]; constructor
    · intro h
      have h0 : (![1, 0], ![0, 0]) ∈ C.resCode := by
        rw [hCres, Submodule.mem_comap, LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff]
        refine ⟨![1], ?_⟩
        rw [witnessG_I_vecMul, CodingTheory.sumProdEquiv_apply]
        ext (c | c) <;> fin_cases c <;> decide
      simpa [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two] using h _ h0
    · intro hu2 v hv
      rw [hCres, Submodule.mem_comap, LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff] at hv
      obtain ⟨a, ha⟩ := hv; rw [witnessG_I_vecMul] at ha
      have hv' : v = (a 0 • ![1, 0], ![0, 0]) := by
        ext c <;> fin_cases c <;>
          first
          | simpa using (congrFun ha (.inl 0)).symm | simpa using (congrFun ha (.inl 1)).symm
          | simpa using (congrFun ha (.inr 0)).symm | simpa using (congrFun ha (.inr 1)).symm
      rw [hv', TauCeti.symplecticForm_apply, dotProduct, dotProduct, Fin.sum_univ_two]; simp [hu2]
  have hH : IsBinSympParityCheckMatrix C.resCode witnessH_I := by
    rw [isBinSympParityCheckMatrix_def]; refine le_antisymm ?_ ?_
    · rintro w ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, hdual_mem] at hu
      rw [LinearEquiv.coe_toLinearMap, Matrix.mem_generatedBy_iff]
      refine ⟨![u.1 0, u.1 1, u.2 1], ?_⟩
      rw [witnessH_I_vecMul]; ext (c | c) <;> fin_cases c <;> simp [hu]
    · rw [Matrix.generatedBy_le_iff]; intro j
      refine ⟨(CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessH_I.row j), ?_,
        LinearEquiv.apply_symm_apply _ _⟩
      rw [SetLike.mem_coe, hdual_mem]; fin_cases j <;> simp [witnessH_I, finSumFin2_2]
  have hz1 : TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessH_I.row 1)) = 1 := by
    simp [x, witnessH_I, TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two,
      finSumFin2_0, finSumFin2_1, finSumFin2_2, finSumFin2_3]
  exact ⟨hfree, hrank, hmapG, hx, hH, Submodule.zero_mem _, hz1⟩

private lemma witnessI_not_par (c : ERing) (hc : c.tor ≠ 0)
    (hz1 : TauCeti.symplecticForm ((![0, 0], ![0, 1]) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (witnessH_I.row 1)) = 1) :
    ¬ (generatedBy (constIMatG witnessG_I (![0, 0], ![0, 1]))).IsSympParityCheckMatrix
        (constIMatHWith (n := 2) (k := 1) c witnessH_I (![0, 0], ![0, 1]) (0, 0)) := by
  intro hpar; rw [ECode.isSympParityCheckMatrix_iff] at hpar
  let row1 : (Fin 3 → ERing) × (Fin 3 → ERing) :=
    (fun i ↦ constIMatHWith (n := 2) (k := 1) c witnessH_I (![0, 0], ![0, 1]) (0, 0)
      (Fin.succ 1) (.inl i),
     fun i ↦ constIMatHWith (n := 2) (k := 1) c witnessH_I (![0, 0], ![0, 1]) (0, 0)
      (Fin.succ 1) (.inr i))
  have hmem1 : row1 ∈
      generatedBy (constIMatHWith (n := 2) (k := 1) c witnessH_I (![0, 0], ![0, 1]) (0, 0)) := by
    rw [generatedBy_def]; exact subset_eSpan _ ⟨Fin.succ 1, rfl⟩
  rw [hpar, ECode.mem_sympDual_iff_piWord_torWord] at hmem1
  have hrow0 : (fun i ↦ constIMatG witnessG_I (![0, 0], ![0, 1]) 0 (.inl i),
      fun i ↦ constIMatG witnessG_I (![0, 0], ![0, 1]) 0 (.inr i)) ∈
      generatedBy (constIMatG witnessG_I (![0, 0], ![0, 1])) := by
    rw [generatedBy_def]; exact subset_eSpan _ ⟨0, rfl⟩
  have hres0 : piWord (fun i ↦ constIMatG witnessG_I (![0, 0], ![0, 1]) 0 (.inl i),
      fun i ↦ constIMatG witnessG_I (![0, 0], ![0, 1]) 0 (.inr i)) ∈
      (generatedBy (constIMatG witnessG_I (![0, 0], ![0, 1]))).resCode :=
    ECode.mem_resCode.mpr ⟨_, hrow0, rfl⟩
  have hform := TauCeti.mem_symplecticDual.mp hmem1.2 _ hres0
  rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct] at hform
  simp only [torWord_fst, torWord_snd, piWord_fst, piWord_snd, row1, Fin.sum_univ_succ,
    constIMatHWith_succ_inl, constIMatHWith_succ_inr, constIMatG_zero_inl, constIMatG_zero_inr,
    Fin.cases_zero, Fin.cases_succ, hz1, ERing.zero_tor, ERing.smul_tor, ERing.kappa_tor,
    ERing.kappa_res, ERing.pi_apply, one_smul, mul_zero, one_mul, Finset.sum_const_zero,
    add_zero, sub_zero] at hform
  exact hc hform

/-- Counterexample witness: replacing `z_j • ERing.kappa` by `z_j • ERing.tau` in `H'` fails
to yield a parity-check matrix of `D` (at `n = 2, k = 1`). -/
theorem constIMatH_tau_not_isSympParityCheckMatrix :
    ∃ (n k : ℕ) (C : ECode (Fin n)) (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
      (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2))
      (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2)),
      C.IsFree ∧ C.eRank = k ∧
        C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy ∧
        (∀ i, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) ∧
        IsBinSympParityCheckMatrix C.resCode H ∧ y ∈ TauCeti.symplecticDual C.resCode ∧
        ¬ (generatedBy (constIMatG G x)).IsSympParityCheckMatrix
            (constIMatHWith ERing.tau H x y) := by
  obtain ⟨hfree, hrank, hmapG, hx, hH, hy, hz1⟩ := witnessI_setup
  exact ⟨2, 1, _, witnessG_I, (![0, 0], ![0, 1]), (0, 0), witnessH_I, hfree, hrank, hmapG, hx,
    hH, hy, witnessI_not_par ERing.tau (by simp) hz1⟩

/-- Counterexample witness: replacing `z_j • ERing.kappa` by `z_j • ERing.zeta` in `H'` fails
to yield a parity-check matrix of `D` (at `n = 2, k = 1`). -/
theorem constIMatH_zeta_not_isSympParityCheckMatrix :
    ∃ (n k : ℕ) (C : ECode (Fin n)) (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
      (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2))
      (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2)),
      C.IsFree ∧ C.eRank = k ∧
        C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy ∧
        (∀ i, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) ∧
        IsBinSympParityCheckMatrix C.resCode H ∧ y ∈ TauCeti.symplecticDual C.resCode ∧
        ¬ (generatedBy (constIMatG G x)).IsSympParityCheckMatrix
            (constIMatHWith ERing.zeta H x y) := by
  obtain ⟨hfree, hrank, hmapG, hx, hH, hy, hz1⟩ := witnessI_setup
  exact ⟨2, 1, _, witnessG_I, (![0, 0], ![0, 1]), (0, 0), witnessH_I, hfree, hrank, hmapG, hx,
    hH, hy, witnessI_not_par ERing.zeta (by simp) hz1⟩

end ConstructionI

/-! ### 4. Construction II (lines 707–742, including universal refutation of part (b)) -/

section ConstructionII

/-- Binary generator matrix `G₁` for the residue code in Construction II(a). -/
def constIIBinMatG {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (k + 1)) (Fin (n + 2) ⊕ Fin (n + 2)) (ZMod 2) :=
  Matrix.of fun r c ↦
    Fin.cases (Sum.elim (Fin.cases 1 (Fin.cases 1 x.1)) (Fin.cases 1 (Fin.cases 1 x.2)) c)
      (fun i ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inl j)))
        (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inr j))) c) r

/-- Generator matrix `G'` over `ERing` in Construction II(a). -/
def constIIMatG {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (k + 1)) (Fin (n + 2) ⊕ Fin (n + 2)) ERing :=
  Matrix.of fun r c ↦
    Fin.cases
      (Sum.elim (Fin.cases ERing.kappa (Fin.cases ERing.kappa fun j ↦ x.1 j • ERing.kappa))
        (Fin.cases ERing.kappa (Fin.cases ERing.kappa fun j ↦ x.2 j • ERing.kappa)) c)
      (fun i ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inl j) • ERing.kappa))
        (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inr j) • ERing.kappa)) c) r

theorem constIIBinMatG_def {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIIBinMatG G x = Matrix.of fun r c ↦
      Fin.cases (Sum.elim (Fin.cases 1 (Fin.cases 1 x.1)) (Fin.cases 1 (Fin.cases 1 x.2)) c)
        (fun i ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inl j)))
          (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inr j))) c) r := by rfl

theorem constIIMatG_def {n k : ℕ} (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIIMatG G x = Matrix.of fun r c ↦
      Fin.cases
        (Sum.elim (Fin.cases ERing.kappa (Fin.cases ERing.kappa fun j ↦ x.1 j • ERing.kappa))
          (Fin.cases ERing.kappa (Fin.cases ERing.kappa fun j ↦ x.2 j • ERing.kappa)) c)
        (fun i ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inl j) • ERing.kappa))
          (Fin.cases 0 (Fin.cases 0 fun j ↦ G i (.inr j) • ERing.kappa)) c) r := by rfl

@[simp, grind =] theorem constIIBinMatG_zero_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (n + 2)) :
    constIIBinMatG G x 0 (.inl j) = Fin.cases 1 (Fin.cases 1 x.1) j := by rfl
@[simp, grind =] theorem constIIBinMatG_zero_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (n + 2)) :
    constIIBinMatG G x 0 (.inr j) = Fin.cases 1 (Fin.cases 1 x.2) j := by rfl
@[simp, grind =] theorem constIIBinMatG_succ_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin k) (j : Fin (n + 2)) :
    constIIBinMatG G x i.succ (.inl j) = Fin.cases 0 (Fin.cases 0 fun t ↦ G i (.inl t)) j := by
  rfl
@[simp, grind =] theorem constIIBinMatG_succ_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin k) (j : Fin (n + 2)) :
    constIIBinMatG G x i.succ (.inr j) = Fin.cases 0 (Fin.cases 0 fun t ↦ G i (.inr t)) j := by
  rfl

@[simp, grind =] theorem constIIMatG_zero_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (n + 2)) :
    constIIMatG G x 0 (.inl j) =
      Fin.cases ERing.kappa (Fin.cases ERing.kappa fun t ↦ x.1 t • ERing.kappa) j := by rfl
@[simp, grind =] theorem constIIMatG_zero_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (n + 2)) :
    constIIMatG G x 0 (.inr j) =
      Fin.cases ERing.kappa (Fin.cases ERing.kappa fun t ↦ x.2 t • ERing.kappa) j := by rfl
@[simp, grind =] theorem constIIMatG_succ_inl {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin k) (j : Fin (n + 2)) :
    constIIMatG G x i.succ (.inl j) =
      Fin.cases 0 (Fin.cases 0 fun t ↦ G i (.inl t) • ERing.kappa) j := by rfl
@[simp, grind =] theorem constIIMatG_succ_inr {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin k) (j : Fin (n + 2)) :
    constIIMatG G x i.succ (.inr j) =
      Fin.cases 0 (Fin.cases 0 fun t ↦ G i (.inr t) • ERing.kappa) j := by rfl

/-- The Construction II matrix `constIIMatG G x` is the `κ`-lift of `constIIBinMatG G x`. -/
@[simp] theorem kappaLiftMatrix_constIIBinMatG {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    kappaLiftMatrix (constIIBinMatG G x) = constIIMatG G x := by
  refine Matrix.ext fun r c ↦ ?_
  rcases c with j | j <;> refine Fin.cases ?_ (fun r ↦ ?_) r <;>
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun t ↦ ?_) j) j <;>
    simp only [kappaLiftMatrix_apply, constIIBinMatG_zero_inl, constIIBinMatG_zero_inr,
      constIIBinMatG_succ_inl, constIIBinMatG_succ_inr, constIIMatG_zero_inl,
      constIIMatG_zero_inr, constIIMatG_succ_inl, constIIMatG_succ_inr,
      Fin.cases_zero, Fin.cases_succ, one_smul, zero_smul]

private lemma linearIndependent_constIIBinMatG {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) (constIIBinMatG G x).row :=
  linearIndependent_rows_of_head_one (constIIBinMatG G x) G (.inl 0)
    (Sum.map (fun j ↦ j.succ.succ) (fun j ↦ j.succ.succ)) rfl
    (fun i ↦ by simp) (fun i c ↦ by cases c <;> simp) hli

/-- **Construction II(a)**: extending a free `[2n, k]` code with symplectic hull rank `l`
by an orthogonal binary vector `x` yields a free `[2n + 4, k + 1]` code with hull rank `l + 1`. -/
theorem constructionII_a {n k l : ℕ} {C : ECode (Fin n)} (hfree : C.IsFree) (hk : C.eRank = k)
    (hl : C.sympHull.eRank = l) {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)}
    (hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy)
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hx : ∀ i, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) :
    (generatedBy (constIIMatG G x)).IsFree ∧
      (generatedBy (constIIMatG G x)).eRank = k + 1 ∧
      (generatedBy (constIIMatG G x)).sympHull.eRank = l + 1 := by
  rw [← kappaLiftMatrix_constIIBinMatG]
  refine buildUp_params_of_kappaLift hfree hk hl hG (constIIBinMatG G x)
    (linearIndependent_constIIBinMatG G x (linearIndependent_rows_of_resCode_map_eq hfree hk hG))
    (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [TauCeti.symplecticForm_apply]
    simp only [CodingTheory.sumProdEquiv_symm_apply, Function.comp_apply, Matrix.row_apply,
      dotProduct, Fin.sum_univ_succ, constIIBinMatG_zero_inl, constIIBinMatG_succ_inr,
      constIIBinMatG_zero_inr, constIIBinMatG_succ_inl, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_add]
    simpa [TauCeti.symplecticForm_apply, dotProduct] using hx i
  · rw [TauCeti.symplecticForm_apply, TauCeti.symplecticForm_apply]
    simp [dotProduct, Fin.sum_univ_succ]

/-- Binary parity-check matrix `H₁` claimed in the proof of Construction II(b). -/
def constIIBinMatH {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (2 * n - k + 3)) (Fin (n + 2) ⊕ Fin (n + 2)) (ZMod 2) :=
  Matrix.of fun r c ↦
    Fin.cases
      (Sum.elim (Fin.cases 1 (Fin.cases 0 fun _ ↦ 0)) (Fin.cases 0 (Fin.cases 1 fun _ ↦ 0)) c)
      (Fin.cases
        (Sum.elim (Fin.cases 0 (Fin.cases 1 fun _ ↦ 0)) (Fin.cases 1 (Fin.cases 0 fun _ ↦ 0)) c)
        (Fin.cases (Sum.elim (Fin.cases 0 (Fin.cases 0 y.1)) (Fin.cases 0 (Fin.cases 0 y.2)) c)
          (fun j ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inl i)))
            (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inr i))) c))) r

/-- Literal parity-check matrix `H'` claimed in Construction II(b) (lines 729–742). -/
def constIIMatH {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Matrix (Fin (2 * n - k + 3)) (Fin (n + 2) ⊕ Fin (n + 2)) ERing :=
  Matrix.of fun r c ↦
    Fin.cases
      (Sum.elim (Fin.cases ERing.kappa (Fin.cases 0 fun _ ↦ 0))
        (Fin.cases 0 (Fin.cases ERing.kappa fun _ ↦ 0)) c)
      (Fin.cases
        (Sum.elim (Fin.cases 0 (Fin.cases ERing.kappa fun _ ↦ 0))
          (Fin.cases ERing.kappa (Fin.cases 0 fun _ ↦ 0)) c)
        (Fin.cases
          (Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ y.1 i • ERing.kappa))
            (Fin.cases 0 (Fin.cases 0 fun i ↦ y.2 i • ERing.kappa)) c)
          (fun j ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inl i) • ERing.kappa))
            (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inr i) • ERing.kappa)) c))) r

theorem constIIBinMatH_def {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIIBinMatH H y = Matrix.of fun r c ↦
      Fin.cases
        (Sum.elim (Fin.cases 1 (Fin.cases 0 fun _ ↦ 0)) (Fin.cases 0 (Fin.cases 1 fun _ ↦ 0)) c)
        (Fin.cases
          (Sum.elim (Fin.cases 0 (Fin.cases 1 fun _ ↦ 0)) (Fin.cases 1 (Fin.cases 0 fun _ ↦ 0)) c)
          (Fin.cases (Sum.elim (Fin.cases 0 (Fin.cases 0 y.1)) (Fin.cases 0 (Fin.cases 0 y.2)) c)
            (fun j ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inl i)))
              (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inr i))) c))) r := by rfl

theorem constIIMatH_def {n k : ℕ} (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    constIIMatH H y = Matrix.of fun r c ↦
      Fin.cases
        (Sum.elim (Fin.cases ERing.kappa (Fin.cases 0 fun _ ↦ 0))
          (Fin.cases 0 (Fin.cases ERing.kappa fun _ ↦ 0)) c)
        (Fin.cases
          (Sum.elim (Fin.cases 0 (Fin.cases ERing.kappa fun _ ↦ 0))
            (Fin.cases ERing.kappa (Fin.cases 0 fun _ ↦ 0)) c)
          (Fin.cases
            (Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ y.1 i • ERing.kappa))
              (Fin.cases 0 (Fin.cases 0 fun i ↦ y.2 i • ERing.kappa)) c)
            (fun j ↦ Sum.elim (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inl i) • ERing.kappa))
              (Fin.cases 0 (Fin.cases 0 fun i ↦ H j (.inr i) • ERing.kappa)) c))) r := by
  rfl

@[simp, grind =] theorem constIIBinMatH_row2_inl {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 2)) :
    constIIBinMatH H y 2 (.inl i) = Fin.cases 0 (Fin.cases 0 y.1) i := by
  rw [← Fin.succ_one_eq_two, ← Fin.succ_zero_eq_one]; rfl
@[simp, grind =] theorem constIIBinMatH_row2_inr {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin (n + 2)) :
    constIIBinMatH H y 2 (.inr i) = Fin.cases 0 (Fin.cases 0 y.2) i := by
  rw [← Fin.succ_one_eq_two, ← Fin.succ_zero_eq_one]; rfl
@[simp, grind =] theorem constIIBinMatH_tail_inl {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 2)) :
    constIIBinMatH H y j.succ.succ.succ (.inl i) =
      Fin.cases 0 (Fin.cases 0 fun t ↦ H j (.inl t)) i := by rfl
@[simp, grind =] theorem constIIBinMatH_tail_inr {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (j : Fin (2 * n - k)) (i : Fin (n + 2)) :
    constIIBinMatH H y j.succ.succ.succ (.inr i) =
      Fin.cases 0 (Fin.cases 0 fun t ↦ H j (.inr t)) i := by rfl

@[simp] theorem kappaLiftMatrix_constIIBinMatH {n k : ℕ}
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    kappaLiftMatrix (constIIBinMatH H y) = constIIMatH H y := by
  refine Matrix.ext fun r c ↦ ?_
  rw [kappaLiftMatrix_apply, constIIBinMatH_def, constIIMatH_def]
  rcases c with j | j <;>
    refine Fin.cases ?_ (fun r ↦ Fin.cases ?_ (fun r ↦ Fin.cases ?_ (fun j' ↦ ?_) r) r) r <;>
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun t ↦ ?_) j) j <;>
    simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr,
      zero_smul, one_smul]

/-- **Universal refutation of Construction II(b)**: under every valid assignment of all
hypotheses of Construction II(a) and (b), row `2` of `H₁` lies in the span of the bottom
`2n - k` rows (since `y ∈ (C_Res)^{⊥_S} = ⟨H⟩`), so `rank(H₁) ≤ 2n - k + 2 < 2n - k + 3` and
`constIIMatH H y` is never a symplectic parity-check matrix of `D`. -/
theorem constructionII_b_not_isSympParityCheckMatrix (n k l : ℕ) (C : ECode (Fin n))
    (hfree : C.IsFree) (hk : C.eRank = k) (_hl : C.sympHull.eRank = l)
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (_hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (_hx : ∀ i, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0)
    (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
    (hH : IsBinSympParityCheckMatrix C.resCode H)
    (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (hy_mem : y ∈ TauCeti.symplecticDual C.resCode)
    (_hy_ne : y ≠ 0) (_hxy : TauCeti.symplecticForm x y = 0)
    (_hxs : ∀ j, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)) = 0) :
    ¬ (generatedBy (constIIMatG G x)).IsSympParityCheckMatrix (constIIMatH H y) := by
  intro hpar
  let D := generatedBy (constIIMatG G x)
  have hDfree : D.IsFree := by
    dsimp [D]; rw [← kappaLiftMatrix_constIIBinMatG]; exact isFree_generatedBy_kappaLiftMatrix _
  rw [← kappaLiftMatrix_constIIBinMatH, isSympParityCheckMatrix_kappaLiftMatrix_iff hDfree,
    isBinSympParityCheckMatrix_def] at hpar
  have hk_le : k ≤ 2 * n := by rw [← hk, hfree.eRank_eq_resDim]; exact resDim_le_two_mul C
  have hliG1 := linearIndependent_constIIBinMatG G x
    (linearIndependent_rows_of_resCode_map_eq hfree hk _hG)
  have hDres : D.resCode = (constIIBinMatG G x).generatedBy.comap
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 2))).toLinearMap := by
    dsimp [D]; rw [← kappaLiftMatrix_constIIBinMatG, generatedBy_kappaLiftMatrix_resCode]
  have hdimD : Module.finrank (ZMod 2) D.resCode = k + 1 := by
    rw [hDres, ← LinearEquiv.finrank_map_eq
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 2))) _,
      Submodule.map_comap_eq_of_surjective
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 2))).surjective,
      Matrix.finrank_generatedBy, hliG1.rank_matrix, Fintype.card_fin]
  have hsumD := CodingTheory.finrank_add_finrank_symplecticDual D.resCode
  rw [Fintype.card_fin, hdimD] at hsumD
  have hrankH1 : (constIIBinMatH H y).rank = 2 * n - k + 3 := by
    rw [← Matrix.finrank_generatedBy, ← hpar,
      LinearEquiv.finrank_map_eq (CodingTheory.sumProdEquiv (ZMod 2) (Fin (n + 2))) _]
    omega
  have hy_gen : CodingTheory.sumProdEquiv (ZMod 2) (Fin n) y ∈ H.generatedBy := by
    rw [isBinSympParityCheckMatrix_def] at hH; rw [← hH]; exact ⟨y, hy_mem, rfl⟩
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hy_gen
  have hrow2 : (constIIBinMatH H y).row 2 =
      ∑ j : Fin (2 * n - k), a j • (constIIBinMatH H y).row j.succ.succ.succ := by
    ext c; rcases c with c | c
    · refine Fin.cases ?_ (fun c ↦ Fin.cases ?_ (fun i ↦ ?_) c) c <;>
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          constIIBinMatH_row2_inl, constIIBinMatH_tail_inl, Fin.cases_zero, Fin.cases_succ,
          mul_zero, Finset.sum_const_zero]
      have hi := congrFun ha (.inl i)
      rw [CodingTheory.sumProdEquiv_apply, Sum.elim_inl, Matrix.vecMul_eq_sum] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
    · refine Fin.cases ?_ (fun c ↦ Fin.cases ?_ (fun i ↦ ?_) c) c <;>
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          constIIBinMatH_row2_inr, constIIBinMatH_tail_inr, Fin.cases_zero, Fin.cases_succ,
          mul_zero, Finset.sum_const_zero]
      have hi := congrFun ha (.inr i)
      rw [CodingTheory.sumProdEquiv_apply, Sum.elim_inr, Matrix.vecMul_eq_sum] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
  have hspan_le : Submodule.span (ZMod 2) (Set.range (constIIBinMatH H y).row) ≤
      Submodule.span (ZMod 2)
        (Set.range fun r : {r : Fin (2 * n - k + 3) // r ≠ 2} ↦
          (constIIBinMatH H y).row r.1) := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    by_cases hr : r = 2
    · rw [hr, hrow2]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j.succ.succ.succ, ?_⟩, rfl⟩)
      intro h
      rw [← Fin.succ_one_eq_two, ← Fin.succ_zero_eq_one] at h
      exact Fin.succ_ne_zero j (Fin.succ_inj.mp (Fin.succ_inj.mp h))
    · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
  have hrank_le : (constIIBinMatH H y).rank ≤
      Fintype.card {r : Fin (2 * n - k + 3) // r ≠ 2} := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono hspan_le).trans (finrank_range_le_card _)
  have hcard :
      Fintype.card {r : Fin (2 * n - k + 3) // r ≠ 2} = 2 * n - k + 2 := by
    classical
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]; omega
  omega

private def witnessG_II : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2) :=
  (!![1, 0] : Matrix (Fin 1) (Fin 2) (ZMod 2)).submatrix id finSumFinEquiv

private lemma witnessII_setup :
    let C := generatedBy (kappaLiftMatrix witnessG_II)
    let x : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) := (![1], ![0])
    C.IsFree ∧ C.eRank = 1 ∧ C.sympHull.eRank = 1 ∧
      C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).toLinearMap =
        witnessG_II.generatedBy ∧
      (∀ i, TauCeti.symplecticForm x
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).symm (witnessG_II.row i)) = 0) ∧
      IsBinSympParityCheckMatrix C.resCode witnessG_II ∧
      x ∈ TauCeti.symplecticDual C.resCode ∧ x ≠ 0 ∧ TauCeti.symplecticForm x x = 0 := by
  intro C x
  have h0 : finSumFinEquiv (m := 1) (n := 1) (.inl 0) = 0 := by decide
  have h1 : finSumFinEquiv (m := 1) (n := 1) (.inr 0) = 1 := by decide
  have hfree : C.IsFree := isFree_generatedBy_kappaLiftMatrix witnessG_II
  have hli : LinearIndependent (ZMod 2) witnessG_II.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha r; fin_cases r
    simpa [witnessG_II, h0] using congrFun ha (.inl 0)
  have hk : C.eRank = 1 := by
    rw [eRank_generatedBy_kappaLiftMatrix, hli.rank_matrix, Fintype.card_fin]
  have hCres : C.resCode = witnessG_II.generatedBy.comap
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).toLinearMap :=
    generatedBy_kappaLiftMatrix_resCode witnessG_II
  have hG : C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).toLinearMap =
      witnessG_II.generatedBy := by
    rw [hCres]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).surjective _
  have hx : ∀ i, TauCeti.symplecticForm x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).symm (witnessG_II.row i)) = 0 := by
    intro i; fin_cases i; simp [x, witnessG_II, TauCeti.symplecticForm_apply, dotProduct, h1]
  have hG_vecMul : ∀ a : Fin 1 → ZMod 2, a ᵥ* witnessG_II = Sum.elim ![a 0] ![0] := fun a ↦ by
    ext (c | c) <;> fin_cases c <;> simp [Matrix.vecMul_eq_sum, witnessG_II, h0, h1]
  have hdual_mem : ∀ u : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2),
      u ∈ TauCeti.symplecticDual C.resCode ↔ u.2 0 = 0 := by
    intro u; rw [TauCeti.mem_symplecticDual]; constructor
    · intro h
      have hm : (![1], ![0]) ∈ C.resCode := by
        rw [hCres, Submodule.mem_comap, LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff]
        refine ⟨![1], ?_⟩
        rw [hG_vecMul, CodingTheory.sumProdEquiv_apply]; ext (c | c) <;> fin_cases c <;> decide
      simpa [TauCeti.symplecticForm_apply, dotProduct] using h _ hm
    · intro hu2 v hv
      rw [hCres, Submodule.mem_comap, LinearEquiv.coe_coe, Matrix.mem_generatedBy_iff] at hv
      obtain ⟨a, ha⟩ := hv; rw [hG_vecMul] at ha
      have hv2 : v.2 0 = 0 := by simpa using (congrFun ha (.inr 0)).symm
      simp [TauCeti.symplecticForm_apply, dotProduct, hu2, hv2]
  have hH : IsBinSympParityCheckMatrix C.resCode witnessG_II := by
    rw [isBinSympParityCheckMatrix_def]; refine le_antisymm ?_ ?_
    · rintro w ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, hdual_mem] at hu
      rw [LinearEquiv.coe_toLinearMap, Matrix.mem_generatedBy_iff]
      refine ⟨![u.1 0], ?_⟩
      rw [hG_vecMul, CodingTheory.sumProdEquiv_apply]; ext (c | c) <;> fin_cases c <;> simp [hu]
    · rw [Matrix.generatedBy_le_iff]; intro j
      refine ⟨(CodingTheory.sumProdEquiv (ZMod 2) (Fin 1)).symm (witnessG_II.row j), ?_,
        LinearEquiv.apply_symm_apply _ _⟩
      rw [SetLike.mem_coe, hdual_mem]; fin_cases j; simp [witnessG_II, h1]
  have hl : C.sympHull.eRank = 1 := by
    rw [hfree.eRank_sympHull_eq_finrank_symplecticHull,
      finrank_symplecticHull_eq_card_sub_rank_of_charTwo hG hli, Fintype.card_fin]
    have hgram : witnessG_II * (Matrix.fromBlocks 0 1 1 0 :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2)) * witnessG_IIᵀ = 0 := by
      ext i j; fin_cases i; fin_cases j
      rw [charTwo_sympGram_apply]; exact TauCeti.isAlt_symplecticForm _
    rw [hgram, Matrix.rank_zero, Nat.sub_zero]
  exact ⟨hfree, hk, hl, hG, hx, hH, (hdual_mem x).mpr rfl,
    fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0), TauCeti.isAlt_symplecticForm x⟩

/-- Negation of the universally quantified Construction II(b) claim. -/
theorem not_constructionII_b :
    ¬ (∀ (n k l : ℕ) (C : ECode (Fin n)), C.IsFree → C.eRank = k → C.sympHull.eRank = l →
      ∀ (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)),
        C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy →
      ∀ (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
        (∀ i, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) →
      ∀ (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2)),
        IsBinSympParityCheckMatrix C.resCode H →
      ∀ (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
        y ∈ TauCeti.symplecticDual C.resCode → y ≠ 0 → TauCeti.symplecticForm x y = 0 →
        (∀ j, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)) = 0) →
        (generatedBy (constIIMatG G x)).IsSympParityCheckMatrix (constIIMatH H y)) := by
  intro hall
  obtain ⟨hfree, hk, hl, hG, hx, hH, hy_mem, hy_ne, hxy⟩ := witnessII_setup
  exact constructionII_b_not_isSympParityCheckMatrix 1 1 1 _ hfree hk hl witnessG_II hG
    (![1], ![0]) hx witnessG_II hH (![1], ![0]) hy_mem hy_ne hxy hx
    (hall 1 1 1 _ hfree hk hl witnessG_II hG (![1], ![0]) hx witnessG_II hH (![1], ![0])
      hy_mem hy_ne hxy hx)

/-- Non-vacuity witness showing all hypotheses of Construction II(a) and (b) are jointly
satisfiable (at `n = 1, k = 1, l = 1`). -/
theorem constructionII_b_hypotheses_nonvacuous :
    ∃ (n k l : ℕ) (C : ECode (Fin n)) (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
      (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
      (H : Matrix (Fin (2 * n - k)) (Fin n ⊕ Fin n) (ZMod 2))
      (y : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
      0 < n ∧ C.IsFree ∧ C.eRank = k ∧ C.sympHull.eRank = l ∧
        C.resCode.map (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy ∧
        (∀ i, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (G.row i)) = 0) ∧
        IsBinSympParityCheckMatrix C.resCode H ∧ y ∈ TauCeti.symplecticDual C.resCode ∧
        y ≠ 0 ∧ TauCeti.symplecticForm x y = 0 ∧
        (∀ j, TauCeti.symplecticForm x
          ((CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm (H.row j)) = 0) := by
  obtain ⟨hfree, hk, hl, hG, hx, hH, hy_mem, hy_ne, hxy⟩ := witnessII_setup
  exact ⟨1, 1, 1, _, witnessG_II, (![1], ![0]), witnessG_II, (![1], ![0]), by decide,
    hfree, hk, hl, hG, hx, hH, hy_mem, hy_ne, hxy, hx⟩

end ConstructionII

/-! ### 5. Worked examples (lines 893–958) -/

section Examples

open ERing (kappa)

private lemma linearIndependent_of_prefix_id {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (hid : ∀ i j : Fin k, G i (.inl ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h := congrFun ha (.inl ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, hid, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h
  exact h

private lemma sympHull_eRank_of_kappaLift {n k : ℕ}
    (G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row)
    (hgram : G * (Matrix.fromBlocks 0 1 1 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) * Gᵀ = 0) :
    (generatedBy (kappaLiftMatrix G)).IsFree ∧
      (generatedBy (kappaLiftMatrix G)).eRank = k ∧
      (generatedBy (kappaLiftMatrix G)).sympHull.eRank = k ∧
      (generatedBy (kappaLiftMatrix G)).resCode.map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy := by
  have hfree := isFree_generatedBy_kappaLiftMatrix G
  have hrk : (generatedBy (kappaLiftMatrix G)).eRank = k := by
    rw [eRank_generatedBy_kappaLiftMatrix, hli.rank_matrix, Fintype.card_fin]
  have hres : (generatedBy (kappaLiftMatrix G)).resCode.map
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).toLinearMap = G.generatedBy := by
    rw [generatedBy_kappaLiftMatrix_resCode]
    exact Submodule.map_comap_eq_of_surjective
      (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).surjective _
  have hhull : (generatedBy (kappaLiftMatrix G)).sympHull.eRank = k := by
    rw [hfree.eRank_sympHull_eq_finrank_symplecticHull,
      finrank_symplecticHull_eq_card_sub_rank_of_charTwo hres hli, Fintype.card_fin, hgram,
      Matrix.rank_zero, Nat.sub_zero]
  exact ⟨hfree, hrk, hhull, hres⟩

open ERing (kappa_res zero_res kappa_tor zero_tor)

private lemma smx_of {α ρ ι₁ ι₂ : Type*} (f : ρ → ι₂ → α) (e : ι₁ → ι₂) (r : ρ) (c : ι₁) :
    ((Matrix.of f).submatrix id e) r c = f r (e c) := rfl
private lemma vc {α β : Type*} {m : ℕ} (r₀ : α → β) (rs : Fin m → α → β)
    (r : Fin (m + 1)) (c : α) :
    Matrix.vecCons r₀ rs r c = Matrix.vecCons (r₀ c) (fun r' ↦ rs r' c) r := by
  refine Fin.cases rfl (fun _ ↦ rfl) r
private lemma ve0 {α β : Type*} (r : Fin 0) (c : α) :
    (Matrix.vecEmpty : Fin 0 → α → β) r c = (Matrix.vecEmpty : Fin 0 → β) r := Fin.elim0 r
private lemma rvc {n : ℕ} (a : ERing) (f : Fin n → ERing) (i : Fin (n + 1)) :
    (Matrix.vecCons a f i).res = Matrix.vecCons a.res (fun j ↦ (f j).res) i := by
  refine Fin.cases rfl (fun _ ↦ rfl) i
private lemma tvc {n : ℕ} (a : ERing) (f : Fin n → ERing) (i : Fin (n + 1)) :
    (Matrix.vecCons a f i).tor = Matrix.vecCons a.tor (fun j ↦ (f j).tor) i := by
  refine Fin.cases rfl (fun _ ↦ rfl) i
private lemma rve0 (i : Fin 0) :
    (Matrix.vecEmpty (α := ERing) i).res = Matrix.vecEmpty i := Fin.elim0 i
private lemma tve0 (i : Fin 0) :
    (Matrix.vecEmpty (α := ERing) i).tor = Matrix.vecEmpty i := Fin.elim0 i

private lemma eq_kappaLift_of_res_tor {ρ ι : Type*} {A : Matrix ρ (ι ⊕ ι) ERing}
    {B : Matrix ρ (ι ⊕ ι) (ZMod 2)} (hres : ∀ r c, (A r c).res = B r c)
    (htor : ∀ r c, (A r c).tor = 0) : A = kappaLiftMatrix B := by
  ext r c <;> simp [hres r c, htor r c]

private lemma constI_eq_of_res_tor {n k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ERing}
    {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hres : ∀ r c, (A r c).res = constIBinMatG G x r c) (htor : ∀ r c, (A r c).tor = 0) :
    A = constIMatG G x := by
  rw [← kappaLiftMatrix_constIBinMatG]; exact eq_kappaLift_of_res_tor hres htor

private lemma constII_eq_of_res_tor {n k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (n + 2) ⊕ Fin (n + 2)) ERing}
    {G : Matrix (Fin k) (Fin n ⊕ Fin n) (ZMod 2)} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hres : ∀ r c, (A r c).res = constIIBinMatG G x r c) (htor : ∀ r c, (A r c).tor = 0) :
    A = constIIMatG G x := by
  rw [← kappaLiftMatrix_constIIBinMatG]; exact eq_kappaLift_of_res_tor hres htor

/-- Generator matrix `M` over `ERing` of the `[6, 2]` base code in Example L893. -/
def ex893M : Matrix (Fin 2) (Fin 3 ⊕ Fin 3) ERing :=
  (!![kappa, 0, 0, 0, 0, kappa; 0, kappa, 0, 0, 0, kappa] :
    Matrix (Fin 2) (Fin 6) ERing).submatrix id finSumFinEquiv

/-- Binary generator matrix `G` of the residue code in Example L893. -/
def ex893G : Matrix (Fin 2) (Fin 3 ⊕ Fin 3) (ZMod 2) :=
  (!![1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 1] :
    Matrix (Fin 2) (Fin 6) (ZMod 2)).submatrix id finSumFinEquiv

/-- Orthogonal extending vector `x = (1, 1, 0 | 0, 0, 1)` in Example L893. -/
def ex893x : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) := (![1, 1, 0], ![0, 0, 1])

/-- Generator matrix `G₁` of the `[8, 3]` code constructed via Construction I in Example L893. -/
def ex893G1 : Matrix (Fin 3) (Fin 4 ⊕ Fin 4) ERing :=
  (!![kappa, kappa, kappa, 0, kappa, 0, 0, kappa;
      0, kappa, 0, 0, 0, 0, 0, kappa;
      0, 0, kappa, 0, 0, 0, 0, kappa] :
    Matrix (Fin 3) (Fin 8) ERing).submatrix id finSumFinEquiv

/-- Generator matrix `G₂` of the `[10, 3]` code constructed via Construction II in Example
L893. -/
def ex893G2 : Matrix (Fin 3) (Fin 5 ⊕ Fin 5) ERing :=
  (!![kappa, kappa, kappa, kappa, 0, kappa, kappa, 0, 0, kappa;
      0, 0, kappa, 0, 0, 0, 0, 0, 0, kappa;
      0, 0, 0, kappa, 0, 0, 0, 0, 0, kappa] :
    Matrix (Fin 3) (Fin 10) ERing).submatrix id finSumFinEquiv

theorem ex893M_def : ex893M =
    (!![kappa, 0, 0, 0, 0, kappa; 0, kappa, 0, 0, 0, kappa] :
      Matrix (Fin 2) (Fin 6) ERing).submatrix id finSumFinEquiv := by rfl
theorem ex893G_def : ex893G =
    (!![1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 1] :
      Matrix (Fin 2) (Fin 6) (ZMod 2)).submatrix id finSumFinEquiv := by rfl
theorem ex893x_def : ex893x = (![1, 1, 0], ![0, 0, 1]) := by rfl
theorem ex893G1_def : ex893G1 =
    (!![kappa, kappa, kappa, 0, kappa, 0, 0, kappa;
        0, kappa, 0, 0, 0, 0, 0, kappa;
        0, 0, kappa, 0, 0, 0, 0, kappa] :
      Matrix (Fin 3) (Fin 8) ERing).submatrix id finSumFinEquiv := by rfl
theorem ex893G2_def : ex893G2 =
    (!![kappa, kappa, kappa, kappa, 0, kappa, kappa, 0, 0, kappa;
        0, 0, kappa, 0, 0, 0, 0, 0, 0, kappa;
        0, 0, 0, kappa, 0, 0, 0, 0, 0, kappa] :
      Matrix (Fin 3) (Fin 10) ERing).submatrix id finSumFinEquiv := by rfl

/-- Verification of the base `[6, 2]` code and orthogonality of `x` in Example L893. -/
theorem example893_base :
    ex893M = kappaLiftMatrix ex893G ∧ (generatedBy ex893M).IsFree ∧
      (generatedBy ex893M).eRank = 2 ∧ (generatedBy ex893M).sympHull.eRank = 2 ∧
      (generatedBy ex893M).resCode.map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin 3)).toLinearMap = ex893G.generatedBy ∧
      ∀ i, TauCeti.symplecticForm ex893x
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 3)).symm (ex893G.row i)) = 0 := by
  have hM : ex893M = kappaLiftMatrix ex893G := by
    refine eq_kappaLift_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex893M_def, ex893G_def]
      simp only [smx_of, vc, ve0, rvc, rve0, kappa_res, zero_res]
    · rw [ex893M_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  have hli : LinearIndependent (ZMod 2) ex893G.row :=
    linearIndependent_of_prefix_id (by decide) ex893G fun i j ↦ by
      rw [ex893G_def]; fin_cases i <;> fin_cases j <;> decide
  have hgram : ex893G * (Matrix.fromBlocks 0 1 1 0 :
      Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)) * ex893Gᵀ = 0 := by
    ext i j
    rw [charTwo_sympGram_apply, TauCeti.symplecticForm_apply, dotProduct, dotProduct,
      CodingTheory.sumProdEquiv_symm_apply, CodingTheory.sumProdEquiv_symm_apply, ex893G_def]
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨hfree, hrk, hhull, hres⟩ := sympHull_eRank_of_kappaLift ex893G hli hgram
  have hx : ∀ i, TauCeti.symplecticForm ex893x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 3)).symm (ex893G.row i)) = 0 := fun i ↦ by
    rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct,
      CodingTheory.sumProdEquiv_symm_apply, ex893x_def, ex893G_def]
    fin_cases i <;> decide
  rw [← hM] at hfree hrk hhull hres
  exact ⟨hM, hfree, hrk, hhull, hres, hx⟩

/-- Verification of the Construction I `[8, 3]` code with hull rank `3` in Example L893. -/
theorem example893_constI :
    ex893G1 = constIMatG ex893G ex893x ∧ (generatedBy ex893G1).IsFree ∧
      (generatedBy ex893G1).eRank = 3 ∧ (generatedBy ex893G1).sympHull.eRank = 3 := by
  have hG1 : ex893G1 = constIMatG ex893G ex893x := by
    refine constI_eq_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex893G1_def, constIBinMatG_def, ex893G_def, ex893x_def]
      simp only [smx_of, of_apply, vc, ve0, rvc, rve0, kappa_res, zero_res]; revert r c; decide
    · rw [ex893G1_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  obtain ⟨_, hfree, hrk, hhull, hres, hx⟩ := example893_base
  refine ⟨hG1, ?_⟩; rw [hG1]; exact constructionI_a hfree hrk hhull hres hx

/-- Verification of the Construction II `[10, 3]` code with hull rank `3` in Example L893. -/
theorem example893_constII :
    ex893G2 = constIIMatG ex893G ex893x ∧ (generatedBy ex893G2).IsFree ∧
      (generatedBy ex893G2).eRank = 3 ∧ (generatedBy ex893G2).sympHull.eRank = 3 := by
  have hG2 : ex893G2 = constIIMatG ex893G ex893x := by
    refine constII_eq_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex893G2_def, constIIBinMatG_def, ex893G_def, ex893x_def]
      simp only [smx_of, of_apply, vc, ve0, rvc, rve0, kappa_res, zero_res]; revert r c; decide
    · rw [ex893G2_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  obtain ⟨_, hfree, hrk, hhull, hres, hx⟩ := example893_base
  refine ⟨hG2, ?_⟩; rw [hG2]; exact constructionII_a hfree hrk hhull hres hx

/-- Generator matrix `M` over `ERing` of the `[8, 3]` base code in Example L933. -/
def ex933M : Matrix (Fin 3) (Fin 4 ⊕ Fin 4) ERing :=
  (!![kappa, 0, 0, kappa, 0, kappa, kappa, 0;
      0, kappa, 0, kappa, kappa, kappa, 0, 0;
      0, 0, kappa, kappa, 0, kappa, 0, kappa] :
    Matrix (Fin 3) (Fin 8) ERing).submatrix id finSumFinEquiv

/-- Binary generator matrix `G` of the residue code in Example L933. -/
def ex933G : Matrix (Fin 3) (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  (!![1, 0, 0, 1, 0, 1, 1, 0;
      0, 1, 0, 1, 1, 1, 0, 0;
      0, 0, 1, 1, 0, 1, 0, 1] :
    Matrix (Fin 3) (Fin 8) (ZMod 2)).submatrix id finSumFinEquiv

/-- Orthogonal extending vector `x = (0, 0, 1, 0 | 0, 1, 1, 1)` in Example L933. -/
def ex933x : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) := (![0, 0, 1, 0], ![0, 1, 1, 1])

/-- Generator matrix `G₁` of the `[10, 4]` code constructed via Construction I in Example L933. -/
def ex933G1 : Matrix (Fin 4) (Fin 5 ⊕ Fin 5) ERing :=
  (!![kappa, 0, 0, kappa, 0, kappa, 0, kappa, kappa, kappa;
      0, kappa, 0, 0, kappa, 0, 0, kappa, kappa, 0;
      0, 0, kappa, 0, kappa, 0, kappa, kappa, 0, 0;
      0, 0, 0, kappa, kappa, 0, 0, kappa, 0, kappa] :
    Matrix (Fin 4) (Fin 10) ERing).submatrix id finSumFinEquiv

/-- Generator matrix `G₂` of the `[12, 4]` code constructed via Construction II in Example
L933. -/
def ex933G2 : Matrix (Fin 4) (Fin 6 ⊕ Fin 6) ERing :=
  (!![kappa, kappa, 0, 0, kappa, 0, kappa, kappa, 0, kappa, kappa, kappa;
      0, 0, kappa, 0, 0, kappa, 0, 0, 0, kappa, kappa, 0;
      0, 0, 0, kappa, 0, kappa, 0, 0, kappa, kappa, 0, 0;
      0, 0, 0, 0, kappa, kappa, 0, 0, 0, kappa, 0, kappa] :
    Matrix (Fin 4) (Fin 12) ERing).submatrix id finSumFinEquiv

theorem ex933M_def : ex933M =
    (!![kappa, 0, 0, kappa, 0, kappa, kappa, 0;
        0, kappa, 0, kappa, kappa, kappa, 0, 0;
        0, 0, kappa, kappa, 0, kappa, 0, kappa] :
      Matrix (Fin 3) (Fin 8) ERing).submatrix id finSumFinEquiv := by rfl
theorem ex933G_def : ex933G =
    (!![1, 0, 0, 1, 0, 1, 1, 0;
        0, 1, 0, 1, 1, 1, 0, 0;
        0, 0, 1, 1, 0, 1, 0, 1] :
      Matrix (Fin 3) (Fin 8) (ZMod 2)).submatrix id finSumFinEquiv := by rfl
theorem ex933x_def : ex933x = (![0, 0, 1, 0], ![0, 1, 1, 1]) := by rfl
theorem ex933G1_def : ex933G1 =
    (!![kappa, 0, 0, kappa, 0, kappa, 0, kappa, kappa, kappa;
        0, kappa, 0, 0, kappa, 0, 0, kappa, kappa, 0;
        0, 0, kappa, 0, kappa, 0, kappa, kappa, 0, 0;
        0, 0, 0, kappa, kappa, 0, 0, kappa, 0, kappa] :
      Matrix (Fin 4) (Fin 10) ERing).submatrix id finSumFinEquiv := by rfl
theorem ex933G2_def : ex933G2 =
    (!![kappa, kappa, 0, 0, kappa, 0, kappa, kappa, 0, kappa, kappa, kappa;
        0, 0, kappa, 0, 0, kappa, 0, 0, 0, kappa, kappa, 0;
        0, 0, 0, kappa, 0, kappa, 0, 0, kappa, kappa, 0, 0;
        0, 0, 0, 0, kappa, kappa, 0, 0, 0, kappa, 0, kappa] :
      Matrix (Fin 4) (Fin 12) ERing).submatrix id finSumFinEquiv := by rfl

/-- Verification of the base `[8, 3]` code and orthogonality of `x` in Example L933. -/
theorem example933_base :
    ex933M = kappaLiftMatrix ex933G ∧ (generatedBy ex933M).IsFree ∧
      (generatedBy ex933M).eRank = 3 ∧ (generatedBy ex933M).sympHull.eRank = 3 ∧
      (generatedBy ex933M).resCode.map
        (CodingTheory.sumProdEquiv (ZMod 2) (Fin 4)).toLinearMap = ex933G.generatedBy ∧
      ∀ i, TauCeti.symplecticForm ex933x
        ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 4)).symm (ex933G.row i)) = 0 := by
  have hM : ex933M = kappaLiftMatrix ex933G := by
    refine eq_kappaLift_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex933M_def, ex933G_def]
      simp only [smx_of, vc, ve0, rvc, rve0, kappa_res, zero_res]
    · rw [ex933M_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  have hli : LinearIndependent (ZMod 2) ex933G.row :=
    linearIndependent_of_prefix_id (by decide) ex933G fun i j ↦ by
      rw [ex933G_def]; fin_cases i <;> fin_cases j <;> decide
  have hgram : ex933G * (Matrix.fromBlocks 0 1 1 0 :
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) * ex933Gᵀ = 0 := by
    ext i j
    rw [charTwo_sympGram_apply, TauCeti.symplecticForm_apply, dotProduct, dotProduct,
      CodingTheory.sumProdEquiv_symm_apply, CodingTheory.sumProdEquiv_symm_apply, ex933G_def]
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨hfree, hrk, hhull, hres⟩ := sympHull_eRank_of_kappaLift ex933G hli hgram
  have hx : ∀ i, TauCeti.symplecticForm ex933x
      ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 4)).symm (ex933G.row i)) = 0 := fun i ↦ by
    rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct,
      CodingTheory.sumProdEquiv_symm_apply, ex933x_def, ex933G_def]
    fin_cases i <;> decide
  rw [← hM] at hfree hrk hhull hres
  exact ⟨hM, hfree, hrk, hhull, hres, hx⟩

/-- Verification of the Construction I `[10, 4]` code with hull rank `4` in Example L933. -/
theorem example933_constI :
    ex933G1 = constIMatG ex933G ex933x ∧ (generatedBy ex933G1).IsFree ∧
      (generatedBy ex933G1).eRank = 4 ∧ (generatedBy ex933G1).sympHull.eRank = 4 := by
  have hG1 : ex933G1 = constIMatG ex933G ex933x := by
    refine constI_eq_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex933G1_def, constIBinMatG_def, ex933G_def, ex933x_def]
      simp only [smx_of, of_apply, vc, ve0, rvc, rve0, kappa_res, zero_res]; revert r c; decide
    · rw [ex933G1_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  obtain ⟨_, hfree, hrk, hhull, hres, hx⟩ := example933_base
  refine ⟨hG1, ?_⟩; rw [hG1]; exact constructionI_a hfree hrk hhull hres hx

/-- Verification of the Construction II `[12, 4]` code with hull rank `4` in Example L933. -/
theorem example933_constII :
    ex933G2 = constIIMatG ex933G ex933x ∧ (generatedBy ex933G2).IsFree ∧
      (generatedBy ex933G2).eRank = 4 ∧ (generatedBy ex933G2).sympHull.eRank = 4 := by
  have hG2 : ex933G2 = constIIMatG ex933G ex933x := by
    refine constII_eq_of_res_tor (fun r c ↦ ?_) (fun r c ↦ ?_)
    · rw [ex933G2_def, constIIBinMatG_def, ex933G_def, ex933x_def]
      simp only [smx_of, of_apply, vc, ve0, rvc, rve0, kappa_res, zero_res]; revert r c; decide
    · rw [ex933G2_def]
      simp only [smx_of, vc, ve0, tvc, tve0, kappa_tor, zero_tor]; revert r c; decide
  obtain ⟨_, hfree, hrk, hhull, hres, hx⟩ := example933_base
  refine ⟨hG2, ?_⟩; rw [hG2]; exact constructionII_a hfree hrk hhull hres hx

end Examples

end Papers.arxiv_2601_06609
