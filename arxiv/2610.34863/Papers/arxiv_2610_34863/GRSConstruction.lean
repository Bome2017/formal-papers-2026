module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manasa Suresh B P, Vinayak Ramkumar, Myna
   Vajha, "Constructions of Secure Convertible Codes", arXiv:2610.34863 (v1),
   https://arxiv.org/abs/2610.34863v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34863.Framework

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Secure Convertible Codes from GRS Codes (Section 5 and Appendix)

This module formalizes Section 5 and the Appendix of *Constructions of Secure Convertible Codes*
(`arXiv:2610.34863v1`), including the sharp repair of the nonzero-evaluation-point and unpunctured
GRS hypotheses (see `## Formalization Notes` in `README.md` and `GRSWitnesses.lean` for the
corresponding counterexamples):

* `pbr_col_index_injective`: super-regularity implies the PBR column-correspondence map is
  injective (a permutation of `Fin r`) whenever `k^I ≥ 2`.
* `grsPrecoderSecret`, `grsPrecoderKey`, `hasTwoSidedInverse_grsPrecoder`: the GRS precoder
  `P = V_{k^I}(X) diag(u_1, ..., u_{k^I})` (`eq:grs_precoder`, `ITW_full_version.tex:1062`).
* `pbrInitialGen`, `pbrFinalGen`, `pbrUnpuncturedInitialGen`: systematic generator matrices
  `Ĝ^I = [I | M([k^I], [r^I])]` and `Ĝ^F = [I | M(:, [r^F])]` (`eq:genGRS`,
  `ITW_full_version.tex:1037`) and their MDS property from `Matrix.IsSuperregular`.
* **Lemma 4** (`lem_nestedpropertygrs`, `ITW_full_version.tex:1088-1102`, sharp repair):
  requiring nonzero evaluation points `α j ≠ 0`, `P_κ Ĝ^I` generates an `[n^I, ℓ]` MDS code and
  `G^I = P Ĝ^I` is `[n^I, k^I]` `ℓ`-nested.
* **Theorem 2** (`thm_GRSsecureconv`, `ITW_full_version.tex:1070-1076, 1128-1238`, sharp repair):
  in the merge regime (`k^F = λ^I k^I`), given a PBR super-regular matrix `M` whose unpunctured
  initial matrix `[I | M([k^I], [max r^I r^F])]` generates a GRS code with nonzero evaluation
  points, the precoded code is an `(ℓ, λ^I(k^I - ℓ))`-secure convertible code.
* **Remark 3** (`thm_GRSsecureconv_split`, `ITW_full_version.tex:1077-1079`): dual split-regime
  construction obtained by interchanging initial and final codes.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_34863

/-! ### 1. Parallel-Block-Reconstructible Matrices and Systematic Generators -/

section PBRAndGRSPrecoder

variable {F : Type*} [Field F]

/-- Super-regularity forces the PBR column-correspondence map `i ↦ i_j` to be injective (hence
a permutation of `Fin r`) whenever `k^I ≥ 2`. -/
theorem pbr_col_index_injective {lI kI r : ℕ} (hk2 : 2 ≤ kI) (h0 : 0 < lI)
    {M : Matrix (Fin lI × Fin kI) (Fin r) F} (hM : M.IsSuperregular)
    (j : Fin lI) {σ : Fin r → Fin r} {c : Fin r → F}
    (hc : ∀ i : Fin r, c i ≠ 0)
    (heq : ∀ (i : Fin r) (u : Fin kI), M (j, u) i = c i * M (⟨0, h0⟩, u) (σ i)) :
    Function.Injective σ := by
  intro i₁ i₂ hσ
  by_contra hne
  let Mj : Matrix (Fin kI) (Fin r) F := M.submatrix (fun u ↦ (j, u)) id
  have hMj_sr : Mj.IsSuperregular :=
    hM.submatrix (fun u₁ u₂ h ↦ by cases h; rfl) Function.injective_id
  have hnot := hMj_sr.not_smul_col_eq (by simpa [Fintype.card_fin] using hk2) hne (c i₂ * (c i₁)⁻¹)
  apply hnot
  ext u
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Mj, Matrix.submatrix_apply, id_eq]
  rw [heq i₁ u, heq i₂ u, hσ]
  have hc1 : c i₁ ≠ 0 := hc i₁
  field_simp

/-- Top `(k - ℓ) × k` block of the GRS precoder `P = V_k(X) diag(u_1, ..., u_k)`. -/
def grsPrecoderSecret {k : ℕ} (αX : Fin k → F) (uX : Fin k → Fˣ) (ℓ : ℕ) :
    Matrix (Fin (k - ℓ)) (Fin k) F :=
  Matrix.of fun i j ↦ (uX j : F) * αX j ^ (i : ℕ)

/-- Bottom `ℓ × k` block of the GRS precoder `P = V_k(X) diag(u_1, ..., u_k)`. -/
def grsPrecoderKey {k : ℕ} (αX : Fin k → F) (uX : Fin k → Fˣ) (ℓ : ℕ) :
    Matrix (Fin ℓ) (Fin k) F :=
  Matrix.of fun i j ↦ (uX j : F) * αX j ^ (k - ℓ + (i : ℕ))

/-- Entry evaluation of `grsPrecoderSecret`. -/
@[simp]
lemma grsPrecoderSecret_apply {k : ℕ} (αX : Fin k → F) (uX : Fin k → Fˣ) (ℓ : ℕ)
    (i : Fin (k - ℓ)) (j : Fin k) :
    grsPrecoderSecret αX uX ℓ i j = (uX j : F) * αX j ^ (i : ℕ) := by
  rfl

/-- Entry evaluation of `grsPrecoderKey`. -/
@[simp]
lemma grsPrecoderKey_apply {k : ℕ} (αX : Fin k → F) (uX : Fin k → Fˣ) (ℓ : ℕ)
    (i : Fin ℓ) (j : Fin k) :
    grsPrecoderKey αX uX ℓ i j = (uX j : F) * αX j ^ (k - ℓ + (i : ℕ)) := by
  rfl

/-- The GRS precoder `P = V_k(X) diag(u_1, ..., u_k)` is invertible whenever `αX` is injective. -/
theorem hasTwoSidedInverse_grsPrecoder {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {αX : Fin k → F} (hα : Function.Injective αX) (uX : Fin k → Fˣ) :
    HasTwoSidedInverse (Matrix.fromRows (grsPrecoderSecret αX uX ℓ) (grsPrecoderKey αX uX ℓ)) := by
  classical
  let e : Fin (k - ℓ) ⊕ Fin ℓ ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
  let V : Matrix (Fin k) (Fin k) F := TauCeti.grsVandermonde αX uX k
  have hli : LinearIndependent F V.row :=
    TauCeti.linearIndependent_row_grsVandermonde hα uX (by simp)
  have hV_inv : HasTwoSidedInverse V := hasTwoSidedInverse_of_linearIndependent_row hli
  rcases (hasTwoSidedInverse_def V).mp hV_inv with ⟨Vinv, hVVinv, hVinvV⟩
  have hP_eq : Matrix.fromRows (grsPrecoderSecret αX uX ℓ) (grsPrecoderKey αX uX ℓ) =
      V.submatrix e id := by
    ext (a | b) j
    · simp [V, e, TauCeti.grsVandermonde_apply, finSumFinEquiv]
    · simp [V, e, TauCeti.grsVandermonde_apply, finSumFinEquiv]
  rw [hasTwoSidedInverse_def]
  refine ⟨Vinv.submatrix id e, ?_, ?_⟩
  · ext r₁ r₂
    rw [hP_eq]
    have hmul := congrFun (congrFun hVVinv (e r₁)) (e r₂)
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id_eq] at hmul ⊢
    rw [hmul]
    simp [e.injective.eq_iff]
  · ext c₁ c₂
    rw [hP_eq]
    have hmul := congrFun (congrFun hVinvV c₁) c₂
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id_eq] at hmul ⊢
    rw [← e.sum_comp] at hmul
    exact hmul

/-- Systematic initial generator matrix `Ĝ^I = [I_{k^I} | M([k^I], [r^I])]`
(`eq:genGRS`, `ITW_full_version.tex:1037`). -/
def pbrInitialGen {lI kI rI rF : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) :
    Matrix (Fin kI) (Fin (kI + rI)) F :=
  Matrix.of fun u c ↦
    if h : c.1 < kI then (if u.1 = c.1 then 1 else 0)
    else M (⟨0, h0⟩, u) ⟨c.1 - kI, by omega⟩

/-- Systematic final generator matrix `Ĝ^F = [I_{λ^I k^I} | M(:, [r^F])]`
(`eq:genGRS`, `ITW_full_version.tex:1037`). -/
def pbrFinalGen {lI kI rI rF : ℕ}
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) :
    Matrix (Fin (lI * kI)) (Fin (lI * kI + rF)) F :=
  Matrix.of fun p c ↦
    if h : c.1 < lI * kI then (if p.1 = c.1 then 1 else 0)
    else M (finProdFinEquiv.symm p) ⟨c.1 - lI * kI, by omega⟩

/-- Unpunctured systematic initial generator matrix `G̃^I = [I_{k^I} | M([k^I], [r])]`
(`ITW_full_version.tex:1128`). -/
def pbrUnpuncturedInitialGen {lI kI r : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin r) F) :
    Matrix (Fin kI) (Fin (kI + r)) F :=
  Matrix.of fun u c ↦
    if h : c.1 < kI then (if u.1 = c.1 then 1 else 0)
    else M (⟨0, h0⟩, u) ⟨c.1 - kI, by omega⟩

/-- Entry evaluation of `pbrInitialGen` on systematic columns. -/
@[simp]
lemma pbrInitialGen_castAdd {lI kI rI rF : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) (u c : Fin kI) :
    pbrInitialGen (rI := rI) (rF := rF) h0 M u (Fin.castAdd rI c) =
      if u = c then 1 else 0 := by
  simp [pbrInitialGen, Fin.ext_iff]

/-- Entry evaluation of `pbrInitialGen` on parity columns. -/
@[simp]
lemma pbrInitialGen_natAdd {lI kI rI rF : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) (u : Fin kI) (t : Fin rI) :
    pbrInitialGen (rI := rI) (rF := rF) h0 M u (Fin.natAdd kI t) =
      M (⟨0, h0⟩, u) (Fin.castLE (le_max_left rI rF) t) := by
  have hnot : ¬ (kI + t.1 < kI) := by omega
  simp only [pbrInitialGen, Matrix.of_apply, Fin.val_natAdd, hnot, dite_false]
  congr 1; exact Fin.ext (by simp)

/-- Entry evaluation of `pbrFinalGen` on systematic columns. -/
@[simp]
lemma pbrFinalGen_castAdd {lI kI rI rF : ℕ}
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) (p c : Fin (lI * kI)) :
    pbrFinalGen (rI := rI) (rF := rF) M p (Fin.castAdd rF c) = if p = c then 1 else 0 := by
  simp [pbrFinalGen, Fin.ext_iff]

/-- Entry evaluation of `pbrFinalGen` on parity columns. -/
@[simp]
lemma pbrFinalGen_natAdd {lI kI rI rF : ℕ}
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) (p : Fin (lI * kI)) (t : Fin rF) :
    pbrFinalGen (rI := rI) (rF := rF) M p (Fin.natAdd (lI * kI) t) =
      M (finProdFinEquiv.symm p) (Fin.castLE (le_max_right rI rF) t) := by
  have hnot : ¬ (lI * kI + t.1 < lI * kI) := by omega
  simp only [pbrFinalGen, Matrix.of_apply, Fin.val_natAdd, hnot, dite_false]
  congr 1; exact Fin.ext (by simp)

/-- Entry evaluation of `pbrUnpuncturedInitialGen` on systematic columns. -/
@[simp]
lemma pbrUnpuncturedInitialGen_castAdd {lI kI r : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin r) F) (u c : Fin kI) :
    pbrUnpuncturedInitialGen h0 M u (Fin.castAdd r c) = if u = c then 1 else 0 := by
  simp [pbrUnpuncturedInitialGen, Fin.ext_iff]

/-- Entry evaluation of `pbrUnpuncturedInitialGen` on parity columns. -/
@[simp]
lemma pbrUnpuncturedInitialGen_natAdd {lI kI r : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin r) F) (u : Fin kI) (t : Fin r) :
    pbrUnpuncturedInitialGen h0 M u (Fin.natAdd kI t) = M (⟨0, h0⟩, u) t := by
  have hnot : ¬ (kI + t.1 < kI) := by omega
  simp only [pbrUnpuncturedInitialGen, Matrix.of_apply, Fin.val_natAdd, hnot, dite_false]
  congr 1; exact Fin.ext (by simp)

/-- `pbrInitialGen` is the restriction of `pbrUnpuncturedInitialGen` to the first `k^I + r^I`
columns. -/
theorem pbrInitialGen_eq_unpunctured_castLE {lI kI rI rF : ℕ} (h0 : 0 < lI)
    (M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F) (u : Fin kI) (c : Fin (kI + rI)) :
    pbrInitialGen (rI := rI) (rF := rF) h0 M u c =
      pbrUnpuncturedInitialGen h0 M u (Fin.castLE (by omega) c) := by
  simp only [pbrInitialGen, pbrUnpuncturedInitialGen, Matrix.of_apply, Fin.val_castLE]

private lemma isMDS_systematic_of_isSuperregular [DecidableEq F] {k r : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin r) F} (hP : P.IsSuperregular) :
    let G : Matrix (Fin k) (Fin (k + r)) F :=
      Matrix.of fun u c ↦
        if h : c.1 < k then (if u.1 = c.1 then 1 else 0) else P u ⟨c.1 - k, by omega⟩
    TauCeti.IsMDS G.generatedBy ∧ LinearIndependent F G.row := by
  classical
  intro G
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Gsum : Matrix (Fin k) (Fin k ⊕ Fin r) F := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P
  have hMDS_sum : TauCeti.IsMDS Gsum.generatedBy :=
    (Coding.isMDS_generatedBy_one_fromCols_iff_isSuperregular P).mpr hP
  have hG_eq : G = Gsum.submatrix id finSumFinEquiv.symm := by
    ext u c
    by_cases hc : c.1 < k
    · have hs : finSumFinEquiv.symm c = Sum.inl ⟨c.1, hc⟩ :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finSumFinEquiv]))
      simp [G, Gsum, hc, hs, Matrix.one_apply, Fin.ext_iff]
    · have hs : finSumFinEquiv.symm c = Sum.inr ⟨c.1 - k, by omega⟩ :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finSumFinEquiv]; omega))
      simp [G, Gsum, hc, hs]
  have hli : LinearIndependent F G.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg (Fin.castAdd r i)
    have hsum : (∑ x : Fin k, g x * G x (Fin.castAdd r i)) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [G]
      · intro x _ hx
        have hne' : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
        simp [G, hne']
      · simp
    simpa [Finset.sum_apply, mul_comm, hsum] using hi
  have hli_sum : LinearIndependent F Gsum.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg (Sum.inl i)
    have hsum : (∑ x : Fin k, g x * Gsum x (Sum.inl i)) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [Gsum]
      · intro x _ hx; simp [Gsum, hx]
      · simp
    simpa [Finset.sum_apply, mul_comm, hsum] using hi
  have hdim_G : Module.finrank F G.generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    simpa [Fintype.card_fin] using this.symm
  have hdim_sum : Module.finrank F Gsum.generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy Gsum) hli_sum
    simpa [Fintype.card_fin] using this.symm
  have hne_G : G.generatedBy ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim_G; omega
  have hne_sum : Gsum.generatedBy ≠ ⊥ := ((TauCeti.isMDS_def _).mp hMDS_sum).1
  have hMDS : TauCeti.IsMDS G.generatedBy := by
    rw [TauCeti.isMDS_iff_forall_ncard_support_gt hne_G]
    intro x hx hxne
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    let y : Fin k ⊕ Fin r → F := a ᵥ* Gsum
    have hy_mem : y ∈ Gsum.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hxy : ∀ c : Fin (k + r), (a ᵥ* G) c = y (finSumFinEquiv.symm c) := fun c ↦ by
      simp [y, hG_eq, Matrix.vecMul, dotProduct]
    have hy_ne : y ≠ 0 := by
      intro hy0; apply hxne; ext c; rw [hxy c, hy0]; rfl
    have hgt := (TauCeti.isMDS_iff_forall_ncard_support_gt hne_sum).mp hMDS_sum y hy_mem hy_ne
    have hsupp_eq : (Function.support (a ᵥ* G)).ncard = (Function.support y).ncard := by
      refine Set.ncard_congr (fun c _ ↦ finSumFinEquiv.symm c)
        (fun c hc ↦ by simpa [Function.mem_support, hxy c] using hc)
        (fun _ _ _ _ h ↦ finSumFinEquiv.symm.injective h)
        (fun s hs ↦ ⟨finSumFinEquiv s, by
          simpa [Function.mem_support, hxy (finSumFinEquiv s)] using hs, by simp⟩)
    rw [hsupp_eq, hdim_G, Fintype.card_fin]
    simpa [hdim_sum, Fintype.card_sum, Fintype.card_fin] using hgt
  exact ⟨hMDS, hli⟩

/-- `pbrInitialGen h0 M` is a full-row-rank MDS generator matrix when `M` is super-regular. -/
theorem isMDS_pbrInitialGen [DecidableEq F] {lI kI rI rF : ℕ} (h0 : 0 < lI) (hk : 1 ≤ kI)
    {M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F} (hM : M.IsSuperregular) :
    TauCeti.IsMDS (pbrInitialGen (rI := rI) (rF := rF) h0 M).generatedBy ∧
    LinearIndependent F (pbrInitialGen (rI := rI) (rF := rF) h0 M).row := by
  let P : Matrix (Fin kI) (Fin rI) F :=
    M.submatrix (fun u ↦ (⟨0, h0⟩, u)) (Fin.castLE (le_max_left rI rF))
  have hP : P.IsSuperregular :=
    hM.submatrix (fun _ _ h ↦ by cases h; rfl) (Fin.castLE_injective _)
  simpa [pbrInitialGen, P] using isMDS_systematic_of_isSuperregular hk hP

/-- `pbrFinalGen M` is a full-row-rank MDS generator matrix when `M` is super-regular. -/
theorem isMDS_pbrFinalGen [DecidableEq F] {lI kI rI rF : ℕ} (h0 : 0 < lI) (hk : 1 ≤ kI)
    {M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F} (hM : M.IsSuperregular) :
    TauCeti.IsMDS (pbrFinalGen (rI := rI) (rF := rF) M).generatedBy ∧
    LinearIndependent F (pbrFinalGen (rI := rI) (rF := rF) M).row := by
  let P : Matrix (Fin (lI * kI)) (Fin rF) F :=
    M.submatrix finProdFinEquiv.symm (Fin.castLE (le_max_right rI rF))
  have hP : P.IsSuperregular :=
    hM.submatrix finProdFinEquiv.symm.injective (Fin.castLE_injective _)
  have hpos : 1 ≤ lI * kI := Nat.mul_pos h0 hk
  simpa [pbrFinalGen, P] using isMDS_systematic_of_isSuperregular hpos hP

end PBRAndGRSPrecoder

/-! ### 2. Repaired Lemma 4 (`lem:nestedpropertygrs`) -/

section Lemma4

variable {F : Type*} [Field F]

/-- If `G : Matrix (Fin k) (Fin (k + r)) F` has `I_k` in its first `k` columns and generates
`grsCode α u k`, then multiplying `G` on the left by `V_k(α_X) diag(u_X)` yields
`grsVandermonde α u k`. -/
theorem grsPrecoder_mul_systematic_eq_grsVandermonde {k r ℓ : ℕ} (hℓk : ℓ ≤ k)
    {α : Fin (k + r) → F} (u : Fin (k + r) → Fˣ)
    {G : Matrix (Fin k) (Fin (k + r)) F}
    (hsys : ∀ i j : Fin k, G i (Fin.castAdd r j) = if i = j then 1 else 0)
    (hGRS : (TauCeti.grsCode α u k).IsGeneratorMatrix G) :
    (∀ (i : Fin (k - ℓ)) (c : Fin (k + r)),
      (grsPrecoderSecret (α ∘ Fin.castAdd r) (u ∘ Fin.castAdd r) ℓ * G) i c =
        (u c : F) * α c ^ (i : ℕ)) ∧
    (∀ (i : Fin ℓ) (c : Fin (k + r)),
      (grsPrecoderKey (α ∘ Fin.castAdd r) (u ∘ Fin.castAdd r) ℓ * G) i c =
        (u c : F) * α c ^ (k - ℓ + (i : ℕ))) := by
  have hrow : ∀ d : Fin k,
      (fun j : Fin k ↦ (u (Fin.castAdd r j) : F) * α (Fin.castAdd r j) ^ (d : ℕ)) ᵥ* G =
        (TauCeti.grsVandermonde α u k).row d := by
    intro d
    have hmem : (TauCeti.grsVandermonde α u k).row d ∈ G.generatedBy := by
      rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ G).mp hGRS,
        ← TauCeti.generatedBy_grsVandermonde α u k]
      exact Matrix.row_mem_generatedBy _ d
    rcases Matrix.mem_generatedBy_iff.mp hmem with ⟨a, ha⟩
    have ha_eq : a = fun j : Fin k ↦ (u (Fin.castAdd r j) : F) * α (Fin.castAdd r j) ^ (d : ℕ) := by
      ext j
      have hj := congrFun ha (Fin.castAdd r j)
      have hvec : (a ᵥ* G) (Fin.castAdd r j) = a j := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [hsys j j]
        · intro x _ hx; simp [hsys x j, hx]
        · simp
      rw [hvec] at hj
      simpa [TauCeti.grsVandermonde_apply] using hj
    rwa [← ha_eq]
  constructor
  · intro i c
    have hd := congrFun (hrow ⟨i.1, by omega⟩) c
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, grsPrecoderSecret_apply,
      TauCeti.grsVandermonde_apply] using hd
  · intro i c
    have hd := congrFun (hrow ⟨k - ℓ + i.1, by omega⟩) c
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, grsPrecoderKey_apply,
      TauCeti.grsVandermonde_apply] using hd

/-- **Lemma 4 (Repaired)** (`lem:nestedpropertygrs`, `ITW_full_version.tex:1088-1102`):
for `1 ≤ ℓ ≤ k`, injective **nonzero** evaluation points `α : Fin (k + r) → F`, nonzero weights
`u : Fin (k + r) → Fˣ`, and systematic GRS generator matrix `G`, the key block `P_κ G` is a
full-row-rank generator matrix of a `[k + r, ℓ]` GRS (hence MDS) code, and `[P_s G; P_κ G]` is a
`[k + r, k]` `ℓ`-nested matrix. -/
theorem lem_nestedpropertygrs [DecidableEq F] {k r ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {α : Fin (k + r) → F} (hα : Function.Injective α) (hα0 : ∀ c : Fin (k + r), α c ≠ 0)
    (u : Fin (k + r) → Fˣ) {G : Matrix (Fin k) (Fin (k + r)) F}
    (hsys : ∀ i j : Fin k, G i (Fin.castAdd r j) = if i = j then 1 else 0)
    (hGRS : (TauCeti.grsCode α u k).IsGeneratorMatrix G) :
    let P_s := grsPrecoderSecret (α ∘ Fin.castAdd r) (u ∘ Fin.castAdd r) ℓ
    let P_κ := grsPrecoderKey (α ∘ Fin.castAdd r) (u ∘ Fin.castAdd r) ℓ
    let v : Fin (k + r) → Fˣ := fun c ↦ u c * (Units.mk0 (α c) (hα0 c)) ^ (k - ℓ)
    P_κ * G = TauCeti.grsVandermonde α v ℓ ∧
    TauCeti.IsMDS (P_κ * G).generatedBy ∧
    LinearIndependent F (P_κ * G).row ∧
    IsNestedMatrix (P_s * G) (P_κ * G) := by
  intro P_s P_κ v
  have hmul := grsPrecoder_mul_systematic_eq_grsVandermonde hℓk u hsys hGRS
  have hPκ_eq : P_κ * G = TauCeti.grsVandermonde α v ℓ := by
    ext i c
    rw [hmul.2 i c, TauCeti.grsVandermonde_apply]
    simp only [v, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [pow_add]
    ring
  have hκ_mds : TauCeti.IsMDS (P_κ * G).generatedBy := by
    rw [hPκ_eq, TauCeti.generatedBy_grsVandermonde]
    exact TauCeti.isMDS_grsCode hα v hℓ1 (by simp; omega)
  have hκ_li : LinearIndependent F (P_κ * G).row := by
    rw [hPκ_eq]
    exact TauCeti.linearIndependent_row_grsVandermonde hα v (by simp; omega)
  let e : Fin (k - ℓ) ⊕ Fin ℓ ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
  have hfull_eq : Matrix.fromRows (P_s * G) (P_κ * G) =
      (TauCeti.grsVandermonde α u k).submatrix e id := by
    ext (a | b) c
    · simp only [Matrix.fromRows_apply_inl, Matrix.submatrix_apply, id_eq, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, TauCeti.grsVandermonde_apply, Fin.val_cast,
        Fin.val_castAdd]
      exact hmul.1 a c
    · simp only [Matrix.fromRows_apply_inr, Matrix.submatrix_apply, id_eq, e, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, TauCeti.grsVandermonde_apply, Fin.val_cast,
        Fin.val_natAdd]
      exact hmul.2 b c
  have hfull_gen : (Matrix.fromRows (P_s * G) (P_κ * G)).generatedBy = TauCeti.grsCode α u k := by
    rw [hfull_eq, ← TauCeti.generatedBy_grsVandermonde α u k]
    apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
    · intro r; exact Matrix.row_mem_generatedBy _ (e r)
    · intro r
      have hr : (TauCeti.grsVandermonde α u k).row r =
          ((TauCeti.grsVandermonde α u k).submatrix e id).row (e.symm r) := by ext c; simp
      rw [hr]
      exact Matrix.row_mem_generatedBy _ (e.symm r)
  have hfull_mds : TauCeti.IsMDS (Matrix.fromRows (P_s * G) (P_κ * G)).generatedBy := by
    rw [hfull_gen]
    exact TauCeti.isMDS_grsCode hα u (by omega) (by simp)
  have hfull_li : LinearIndependent F (Matrix.fromRows (P_s * G) (P_κ * G)).row := by
    rw [hfull_eq]
    exact (TauCeti.linearIndependent_row_grsVandermonde hα u (by simp)).comp e e.injective
  exact ⟨hPκ_eq, hκ_mds, hκ_li, (isNestedMatrix_iff _ _).mpr ⟨hfull_mds, hfull_li, hκ_mds, hκ_li⟩⟩

end Lemma4

/-! ### 3. Repaired Theorem 2 (`thm:GRSsecureconv`) and Remark 3 (Split Regime) -/

section Theorem2

variable {F : Type*} [Field F]

/-- Core full-column-rank theorem for the GRS PBR construction (`ITW_full_version.tex:1128-1238`):
for any subset `B` of size `|B| ≤ ℓ` with `Ĝ_joint(:, B)` full column rank,
`P_{κ,D} Ĝ_joint(:, B)` has full column rank. -/
theorem rank_blockDiag_grs_mul_jointGenGe_eq
    {lI kI rI rF ℓ : ℕ} (h0 : 0 < lI) (hℓk : ℓ ≤ kI)
    {M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F}
    (hPBR : IsParallelBlockReconstructible M)
    {α : Fin (kI + max rI rF) → F}
    (hα : Function.Injective α) (hα0 : ∀ c : Fin (kI + max rI rF), α c ≠ 0)
    (u : Fin (kI + max rI rF) → Fˣ)
    (hGRS : (TauCeti.grsCode α u kI).IsGeneratorMatrix (pbrUnpuncturedInitialGen h0 M))
    {B : Finset ((Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF)))}
    (hB : B.card ≤ ℓ)
    (hfull : ((jointGenGe (mergePartitionEquiv lI kI)
      (pbrInitialGen (rI := rI) (rF := rF) h0 M)
      (pbrFinalGen (rI := rI) (rF := rF) M)).submatrix id (Subtype.val : B → _)).rank = B.card) :
    ((blockDiagMat (l := lI)
        (grsPrecoderKey (α ∘ Fin.castAdd (max rI rF)) (u ∘ Fin.castAdd (max rI rF)) ℓ) *
      jointGenGe (mergePartitionEquiv lI kI)
        (pbrInitialGen (rI := rI) (rF := rF) h0 M)
        (pbrFinalGen (rI := rI) (rF := rF) M)).submatrix id
      (Subtype.val : B → _)).rank = B.card := by
  classical
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hB0 : B.card = 0 := Nat.le_zero.mp hB
    have hBemp : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBemp
    rw [rank_submatrix_eq_card_iff_mulVec_eq_zero]
    intro v _
    ext ⟨_, hx⟩
    exact False.elim (Finset.notMem_empty _ hx)
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
  let r := max rI rF
  let GhatI := pbrInitialGen (rI := rI) (rF := rF) h0 M
  let GhatF := pbrFinalGen (rI := rI) (rF := rF) M
  let GtildeI := pbrUnpuncturedInitialGen h0 M
  let Gjoint := jointGenGe (mergePartitionEquiv lI kI) GhatI GhatF
  let P_κ := grsPrecoderKey (α ∘ Fin.castAdd r) (u ∘ Fin.castAdd r) ℓ
  -- Map any systematic final column to its identical initial systematic column
  let normalize : (Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF)) →
      (Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF)) := fun z ↦
    match z with
    | Sum.inl q => Sum.inl q
    | Sum.inr (_, c) =>
      if hc : c.1 < lI * kI then
        let p := finProdFinEquiv.symm ⟨c.1, hc⟩
        Sum.inl (p.1, Fin.castAdd rI p.2)
      else Sum.inr (0, c)
  have hcol_norm : ∀ z, Gjoint.col (normalize z) = Gjoint.col z := by
    intro z
    rcases z with q | ⟨j, c⟩
    · rfl
    · have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      by_cases hc : c.1 < lI * kI
      · ext p
        simp only [normalize, hc, dite_true, Matrix.col_apply, Gjoint, jointGenGe_apply_inl,
          jointGenGe_apply_inr, extFinalGen_merge, GhatI, GhatF, pbrInitialGen_castAdd]
        have hc_eq : c = Fin.castAdd rF ⟨c.1, hc⟩ := by ext; rfl
        conv_rhs => rw [hc_eq, pbrFinalGen_castAdd]
        set q := finProdFinEquiv.symm ⟨c.1, hc⟩
        have hq : finProdFinEquiv p = ⟨c.1, hc⟩ ↔ p = q :=
          finProdFinEquiv.eq_symm_apply.symm
        simp only [hq, Prod.ext_iff]
        by_cases h1 : p.1 = q.1 <;> simp [h1]
      · simp [normalize, hc]
  have hnorm_inj : Set.InjOn normalize (B : Set _) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hli : LinearIndependent F (fun x : B ↦ Gjoint.col x.1) := by
      rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe, eq_comm] at hfull
      exact linearIndependent_iff_card_eq_finrank_span.mpr hfull
    have hcol_eq : Gjoint.col z₁ = Gjoint.col z₂ := by
      rw [← hcol_norm z₁, ← hcol_norm z₂, heq]
    have hsub_eq : (⟨z₁, hz₁⟩ : B) = ⟨z₂, hz₂⟩ := hli.injective hcol_eq
    exact hne (congrArg Subtype.val hsub_eq)
  -- Check trivial nullspace on `B`
  rw [rank_submatrix_eq_card_iff_mulVec_eq_zero] at hfull ⊢
  intro x hx
  -- Extract PBR column map `σ_i` and nonzero scalars `d_i`
  have hpbr_ex : ∀ (i : Fin lI) (t : Fin rF),
      ∃ (s : Fin r) (d : F), d ≠ 0 ∧
        ∀ u : Fin kI, M (i, u) (Fin.castLE (le_max_right rI rF) t) = d * M (⟨0, h0⟩, u) s :=
    fun i t ↦
      ((isParallelBlockReconstructible_iff M).mp hPBR).2 i (Fin.castLE (le_max_right rI rF) t) h0
  choose σ d hd_ne hd_eq using hpbr_ex
  -- Lemma 4 gives MDS property of `P_κ * GtildeI`
  have hlem4 := lem_nestedpropertygrs hℓ1 hℓk hα hα0 u
    (fun i j ↦ pbrUnpuncturedInitialGen_castAdd h0 M i j) hGRS
  have hPκG_mds : TauCeti.IsMDS (P_κ * GtildeI).generatedBy := hlem4.2.1
  have hPκG_li : LinearIndependent F (P_κ * GtildeI).row := hlem4.2.2.1
  have hPκG_cols : ∀ S : Finset (Fin (kI + r)), S.card ≤ ℓ →
      ∀ w : S → F, ((P_κ * GtildeI).submatrix id (Subtype.val : S → _)) *ᵥ w = 0 → w = 0 := by
    intro S hS
    rw [← rank_submatrix_eq_card_iff_mulVec_eq_zero]
    have hdim : Module.finrank F (P_κ * GtildeI).generatedBy = ℓ := by
      have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy (P_κ * GtildeI)) hPκG_li
      simpa [Fintype.card_fin] using this.symm
    have hcols := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      ((TauCeti.isMDS_def _).mp hPκG_mds).1
      (Matrix.isGeneratorMatrix_generatedBy (P_κ * GtildeI)) hPκG_li).mp hPκG_mds
    have hle_card : ℓ ≤ Fintype.card (Fin (kI + r)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨S', hSS', hS'_card⟩ := Finset.exists_superset_card_eq hS hle_card
    have hliS' : LinearIndepOn F (P_κ * GtildeI).col (S' : Set (Fin (kI + r))) :=
      hcols (S' : Set (Fin (kI + r))) (by rw [Set.ncard_coe_finset, hS'_card, hdim])
    have hliS : LinearIndepOn F (P_κ * GtildeI).col (S : Set (Fin (kI + r))) :=
      hliS'.mono (Finset.coe_subset.mpr hSS')
    rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe, eq_comm]
    exact linearIndependent_iff_card_eq_finrank_span.mp hliS
  -- Show `Gjoint(:, B) *ᵥ x = 0` block-by-block for every `i : Fin lI`
  suffices hGx : (Gjoint.submatrix id (Subtype.val : B → _)) *ᵥ x = 0 from hfull x hGx
  ext ⟨i, u₀⟩
  -- Build the normalized sets `B_i ⊆ Fin (kI + r)` and `B_0 ⊆ Fin rF`
  let Bnorm : Finset _ := B.image normalize
  let Bi : Finset (Fin (kI + r)) :=
    (Finset.univ : Finset (Fin (kI + rI))).filter (fun c ↦ Sum.inl (i, c) ∈ Bnorm) |>.map
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let B0 : Finset (Fin rF) :=
    (Finset.univ : Finset (Fin rF)).filter (fun t ↦ Sum.inr (0, Fin.natAdd (lI * kI) t) ∈ Bnorm)
  let Pi_set : Finset (Fin (kI + r)) := B0.image (fun t ↦ Fin.natAdd kI (σ i t))
  let Si : Finset (Fin (kI + r)) := Bi ∪ Pi_set
  have hBnorm_card : Bnorm.card = B.card := Finset.card_image_of_injOn hnorm_inj
  have hBi_B0_le : Bi.card + B0.card ≤ Bnorm.card := by
    let f₁ : Fin (kI + rI) ↪ (Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF)) :=
      ⟨fun c ↦ Sum.inl (i, c), fun _ _ h ↦ by cases h; rfl⟩
    let f₂ : Fin rF ↪ (Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF)) :=
      ⟨fun t ↦ Sum.inr (0, Fin.natAdd (lI * kI) t), fun a b h ↦ by
        have h1 : Fin.natAdd (lI * kI) a = Fin.natAdd (lI * kI) b := (Prod.mk.inj (Sum.inr.inj h)).2
        exact Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_natAdd] at this; omega)⟩
    let S₁ :=
      ((Finset.univ : Finset (Fin (kI + rI))).filter (fun c ↦ Sum.inl (i, c) ∈ Bnorm)).map f₁
    let S₂ := B0.map f₂
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨_, -, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨_, -, h⟩
      cases h
    have hsub : S₁ ∪ S₂ ⊆ Bnorm := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp hc).2
      · rcases Finset.mem_map.mp h2 with ⟨t, ht, rfl⟩
        exact (Finset.mem_filter.mp ht).2
    have h1 : Bi.card = S₁.card := by simp [Bi, S₁]
    have h2 : B0.card = S₂.card := by simp [S₂]
    rw [h1, h2, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hSi_le : Si.card ≤ ℓ := by
    calc Si.card ≤ Bi.card + Pi_set.card := Finset.card_union_le Bi Pi_set
      _ ≤ Bi.card + B0.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ Bnorm.card := hBi_B0_le
      _ = B.card := hBnorm_card
      _ ≤ ℓ := hB
  -- Define the combined vector `w_i : Si → F` (`E_i x_i + F_i x_0` of eq. L1190)
  let xNorm : _ → F := fun z ↦
    if hz : z ∈ Bnorm then
      ∑ b : B, if normalize b.1 = z then x b else 0
    else 0
  let wi : Si → F := fun m ↦
    (if hm : m.1.1 < kI + rI then xNorm (Sum.inl (i, ⟨m.1.1, hm⟩)) else 0) +
    ∑ t ∈ B0, if Fin.natAdd kI (σ i t) = m.1 then
      d i t * xNorm (Sum.inr (0, Fin.natAdd (lI * kI) t)) else 0
  -- Key identity: `GtildeI(:, Si) *ᵥ wi` equals the `i`-th block of `Gjoint(:, B) *ᵥ x`
  have hblock_eq : ∀ u : Fin kI,
      ((GtildeI.submatrix id (Subtype.val : Si → _)) *ᵥ wi) u =
        ((Gjoint.submatrix id (Subtype.val : B → _)) *ᵥ x) (i, u) := by
    intro u
    -- Rewrite RHS using `normalize`
    have hrhs : ((Gjoint.submatrix id (Subtype.val : B → _)) *ᵥ x) (i, u) =
        ∑ z ∈ Bnorm, Gjoint (i, u) z * xNorm z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      have h1 : (∑ b : B, Gjoint (i, u) b.1 * x b) =
          ∑ b : B, Gjoint (i, u) (normalize b.1) * x b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show Gjoint (i, u) (normalize b.1) = Gjoint (i, u) b.1 from
          congrFun (hcol_norm b.1) (i, u)]
      rw [h1]
      have h2 : (∑ z ∈ Bnorm, Gjoint (i, u) z * xNorm z) =
          ∑ z ∈ Bnorm, ∑ b : B, if normalize b.1 = z then Gjoint (i, u) z * x b else 0 := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp only [xNorm, hz, dite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (normalize b.1)]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro hnot; exact absurd (Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩) hnot
    rw [hrhs]
    -- Split `∑ z ∈ Bnorm` into `Sum.inl (i, c)` and `Sum.inr (0, natAdd (lI*kI) t)`
    have hsplit_Bnorm : (∑ z ∈ Bnorm, Gjoint (i, u) z * xNorm z) =
        (∑ c ∈ (Finset.univ : Finset (Fin (kI + rI))).filter (fun c ↦ Sum.inl (i, c) ∈ Bnorm),
          GhatI u c * xNorm (Sum.inl (i, c))) +
        (∑ t ∈ B0, M (i, u) (Fin.castLE (le_max_right rI rF) t) *
          xNorm (Sum.inr (0, Fin.natAdd (lI * kI) t))) := by
      let S₁ : Finset ((Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF))) :=
        ((Finset.univ : Finset (Fin (kI + rI))).filter (fun c ↦ Sum.inl (i, c) ∈ Bnorm)).map
          ⟨fun c ↦ Sum.inl (i, c), fun _ _ h ↦ by cases h; rfl⟩
      let S₂ : Finset ((Fin lI × Fin (kI + rI)) ⊕ (Fin 1 × Fin (lI * kI + rF))) :=
        B0.map ⟨fun t ↦ Sum.inr (0, Fin.natAdd (lI * kI) t), fun _ _ h ↦ by
          have h1 := (Prod.mk.inj (Sum.inr.inj h)).2
          exact Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_natAdd] at this; omega)⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, -, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, -, h⟩
        cases h
      have hsub : S₁ ∪ S₂ ⊆ Bnorm := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨c, hc, rfl⟩
          exact (Finset.mem_filter.mp hc).2
        · rcases Finset.mem_map.mp h2 with ⟨t, ht, rfl⟩
          exact (Finset.mem_filter.mp ht).2
      have hzero_out : ∀ z ∈ Bnorm, z ∉ S₁ ∪ S₂ → Gjoint (i, u) z * xNorm z = 0 := by
        intro z hz hnot
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        rcases b with ⟨i', c⟩ | ⟨j, c⟩
        · by_cases hii : i' = i
          · subst hii
            exfalso; apply hnot
            exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
          · simp [normalize, Gjoint, jointGenGe_apply_inl, Ne.symm hii]
        · by_cases hc : c.1 < lI * kI
          · set p := finProdFinEquiv.symm ⟨c.1, hc⟩
            have hnorm : normalize (Sum.inr (j, c)) = Sum.inl (p.1, Fin.castAdd rI p.2) := by
              simp [normalize, hc, p]
            by_cases hpi : p.1 = i
            · exfalso; apply hnot
              refine Finset.mem_union_left _ (Finset.mem_map.mpr
                ⟨Fin.castAdd rI p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
              · simpa [hnorm, hpi] using hz
              · rw [hnorm, hpi]; rfl
            · rw [hnorm]
              simp [Gjoint, jointGenGe_apply_inl, Ne.symm hpi]
          · exfalso; apply hnot
            let t : Fin rF := ⟨c.1 - lI * kI, by omega⟩
            have hc_eq : c = Fin.natAdd (lI * kI) t := by ext; simp [t]; omega
            have hnorm : normalize (Sum.inr (j, c)) = Sum.inr (0, Fin.natAdd (lI * kI) t) := by
              simp [normalize, hc_eq]
            refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, ?_, ?_⟩)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simpa [hnorm] using hz
            · rw [hnorm]; rfl
      rw [← Finset.sum_subset hsub hzero_out, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        change Gjoint (i, u) (Sum.inl (i, c)) * xNorm (Sum.inl (i, c)) = _
        simp [Gjoint, jointGenGe_apply_inl]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change Gjoint (i, u) (Sum.inr (0, Fin.natAdd (lI * kI) t)) *
          xNorm (Sum.inr (0, Fin.natAdd (lI * kI) t)) = _
        simp [Gjoint, jointGenGe_apply_inr, GhatF, pbrFinalGen_natAdd]
    rw [hsplit_Bnorm]
    -- Expand LHS `∑ m : Si, GtildeI u m.1 * wi m`
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, wi, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_coe_sort Si (fun m : Fin (kI + r) ↦ GtildeI u m *
          (if hm : m.1 < kI + rI then xNorm (Sum.inl (i, ⟨m.1, hm⟩)) else 0))]
      have hterm1 : (∑ m ∈ Si, GtildeI u m *
          (if hm : m.1 < kI + rI then xNorm (Sum.inl (i, ⟨m.1, hm⟩)) else 0)) =
          ∑ m ∈ Bi, GtildeI u m *
          (if hm : m.1 < kI + rI then xNorm (Sum.inl (i, ⟨m.1, hm⟩)) else 0) := by
        symm
        refine Finset.sum_subset Finset.subset_union_left fun m _ hnot ↦ ?_
        split_ifs with hm
        · have hnot_mem : Sum.inl (i, ⟨m.1, hm⟩) ∉ Bnorm := by
            intro hmem
            apply hnot
            exact Finset.mem_map.mpr ⟨⟨m.1, hm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Fin.ext rfl⟩
          simp [xNorm, hnot_mem]
        · simp
      rw [hterm1, Finset.sum_map]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc_lt : (Fin.castLE (show kI + rI ≤ kI + r by omega) c).1 < kI + rI := c.isLt
      simp only [Function.Embedding.coeFn_mk, hc_lt, dite_true]
      have hceq : (⟨(Fin.castLE (show kI + rI ≤ kI + r by omega) c).1, hc_lt⟩ : Fin (kI + rI)) =
          c := Fin.ext rfl
      rw [hceq]
      exact congrArg (· * xNorm (Sum.inl (i, c)))
        (pbrInitialGen_eq_unpunctured_castLE h0 M u c).symm
    · rw [Finset.sum_coe_sort Si (fun m : Fin (kI + r) ↦ GtildeI u m *
          ∑ t ∈ B0, if Fin.natAdd kI (σ i t) = m then
            d i t * xNorm (Sum.inr (0, Fin.natAdd (lI * kI) t)) else 0)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hmem : Fin.natAdd kI (σ i t) ∈ Si :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      rw [Finset.sum_eq_single (Fin.natAdd kI (σ i t))]
      · simp only [ite_true, GtildeI, pbrUnpuncturedInitialGen_natAdd, hd_eq i t u]
        ring
      · intro m _ hm; simp [Ne.symm hm]
      · intro hnot; exact absurd hmem hnot
  -- Apply `P_κ` to `hblock_eq` to deduce `(P_κ * GtildeI)(:, Si) *ᵥ wi = 0`
  have hPκ_wi : ((P_κ * GtildeI).submatrix id (Subtype.val : Si → _)) *ᵥ wi = 0 := by
    ext a
    have hmul_sub : ((P_κ * GtildeI).submatrix id (Subtype.val : Si → _)) =
        P_κ * (GtildeI.submatrix id (Subtype.val : Si → _)) := by
      ext r' c'; simp [Matrix.mul_apply]
    rw [hmul_sub, ← Matrix.mulVec_mulVec]
    have h0 := congrFun hx (i, a)
    have hmul_D : ((blockDiagMat (l := lI) P_κ * Gjoint).submatrix id (Subtype.val : B → _)) =
        blockDiagMat (l := lI) P_κ * (Gjoint.submatrix id (Subtype.val : B → _)) := by
      ext r' c'; simp [Matrix.mul_apply]
    rw [hmul_D, ← Matrix.mulVec_mulVec] at h0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMat_apply,
      Pi.zero_apply] at h0 ⊢
    rw [Finset.sum_eq_single i] at h0
    · simp only [ite_true] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun u _ ↦ congrArg (P_κ a u * ·) (hblock_eq u)
    · intro j _ hj; exact Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hj]
    · simp
  have hwi_zero : wi = 0 := hPκG_cols Si hSi_le wi hPκ_wi
  rw [← hblock_eq u₀, hwi_zero, Matrix.mulVec_zero]
  rfl

/-- **Theorem 2 (Repaired)** (`thm:GRSsecureconv`, `ITW_full_version.tex:1070-1076, 1128-1238`):
in the merge regime (`n^I = k^I + r^I`, `n^F = λ^I k^I + r^F`), given a
parallel-block-reconstructible super-regular matrix `M ∈ F^{(λ^I k^I) × max(r^I, r^F)}` whose
unpunctured initial matrix `[I_{k^I} | M([k^I], [max(r^I, r^F)])]` generates a GRS code with
**nonzero** evaluation points `α : Fin (k^I + max(r^I, r^F)) → F` and multipliers `u`, the
precoded convertible code with `P = V_{k^I}(X) diag(u_1, ..., u_{k^I})`,
`Ĝ^I = [I | M([k^I], [r^I])]`, `Ĝ^F = [I | M(:, [r^F])]` is an `(ℓ, λ^I(k^I - ℓ))`-secure
convertible code. -/
theorem thm_GRSsecureconv [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lI kI rI rF ℓ : ℕ} (h0 : 0 < lI) (hℓk : ℓ ≤ kI)
    {M : Matrix (Fin lI × Fin kI) (Fin (max rI rF)) F}
    (hPBR : IsParallelBlockReconstructible M)
    {α : Fin (kI + max rI rF) → F}
    (hα : Function.Injective α) (hα0 : ∀ c : Fin (kI + max rI rF), α c ≠ 0)
    (u : Fin (kI + max rI rF) → Fˣ)
    (hGRS : (TauCeti.grsCode α u kI).IsGeneratorMatrix (pbrUnpuncturedInitialGen h0 M)) :
    let P_s := grsPrecoderSecret (α ∘ Fin.castAdd (max rI rF)) (u ∘ Fin.castAdd (max rI rF)) ℓ
    let P_κ := grsPrecoderKey (α ∘ Fin.castAdd (max rI rF)) (u ∘ Fin.castAdd (max rI rF)) ℓ
    let GhatI := pbrInitialGen (rI := rI) (rF := rF) h0 M
    let GhatF := pbrFinalGen (rI := rI) (rF := rF) M
    IsSecureConvertibleEncoding kI (lI * kI) ℓ
      Prod.fst
      (fun (i : Fin lI) (ω : (Fin (lI * (kI - ℓ)) → F) × (Fin (lI * ℓ) → F)) (a : Fin (kI - ℓ)) ↦
        ω.1 (finProdFinEquiv (i, a)))
      (fun (_ : Fin 1) (ω : (Fin (lI * (kI - ℓ)) → F) × (Fin (lI * ℓ) → F)) ↦ ω.1)
      (initialCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF)
      (finalCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lI * (kI - ℓ)) (lI * ℓ)) := by
  classical
  intro P_s P_κ GhatI GhatF
  have hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ) :=
    hasTwoSidedInverse_grsPrecoder hℓk (hα.comp (Fin.castAdd_injective _ _)) _
  rw [isSecureConvertibleEncoding_iff]
  refine ⟨?_, ?_⟩
  · by_cases hkI : 1 ≤ kI
    · have hI := isMDS_pbrInitialGen (rI := rI) (rF := rF) h0 hkI
        ((isParallelBlockReconstructible_iff M).mp hPBR).1
      have hF := isMDS_pbrFinalGen (rI := rI) (rF := rF) h0 hkI
        ((isParallelBlockReconstructible_iff M).mp hPBR).1
      exact hasDecodingProperty_merge hP hI.1 hI.2 hF.1 hF.2
    · have hk0 : kI = 0 := by omega
      subst hk0
      rw [hasDecodingProperty_def]
      constructor
      · intro i B₁ _
        have hconst : (fun ω : (Fin (lI * (0 - ℓ)) → F) × (Fin (lI * ℓ) → F) ↦
            fun a : Fin (0 - ℓ) ↦ ω.1 (finProdFinEquiv (i, a))) = fun _ ↦ 0 := by
          ext ω a; exact False.elim (Fin.elim0 (Fin.cast (by simp) a))
        rw [hconst]
        exact condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable
      · intro j B₂ _
        have hconst : (fun ω : (Fin (lI * (0 - ℓ)) → F) × (Fin (lI * ℓ) → F) ↦ ω.1) =
            fun _ ↦ 0 := by
          ext ω a; exact False.elim (Fin.elim0 (Fin.cast (by simp) a))
        rw [hconst]
        exact condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable
  · refine lem_Gjointsecrecycondition (mergePartitionEquiv lI kI) hP GhatI GhatF ?_
    intro B hB hrank
    exact rank_blockDiag_grs_mul_jointGenGe_eq h0 hℓk hPBR hα hα0 u hGRS hB hrank

/-- **Remark 3 (Split Regime GRS Secure Convertible Code)** (`ITW_full_version.tex:1077-1079`):
interchanging the roles of initial and final codes yields an `(ℓ, λ^F(k^F - ℓ))`-secure
convertible code in the split regime (`λ^I = 1`, `k^I = λ^F k^F`). -/
theorem thm_GRSsecureconv_split [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lF kF rI rF ℓ : ℕ} (h0 : 0 < lF) (hℓk : ℓ ≤ kF)
    {M : Matrix (Fin lF × Fin kF) (Fin (max rF rI)) F}
    (hPBR : IsParallelBlockReconstructible M)
    {α : Fin (kF + max rF rI) → F}
    (hα : Function.Injective α) (hα0 : ∀ c : Fin (kF + max rF rI), α c ≠ 0)
    (u : Fin (kF + max rF rI) → Fˣ)
    (hGRS : (TauCeti.grsCode α u kF).IsGeneratorMatrix (pbrUnpuncturedInitialGen h0 M)) :
    let P_s := grsPrecoderSecret (α ∘ Fin.castAdd (max rF rI)) (u ∘ Fin.castAdd (max rF rI)) ℓ
    let P_κ := grsPrecoderKey (α ∘ Fin.castAdd (max rF rI)) (u ∘ Fin.castAdd (max rF rI)) ℓ
    let GhatI := pbrFinalGen (rI := rF) (rF := rI) M
    let GhatF := pbrInitialGen (rI := rF) (rF := rI) h0 M
    IsSecureConvertibleEncoding (lF * kF) kF ℓ
      Prod.fst
      (fun (_ : Fin 1) (ω : (Fin (lF * (kF - ℓ)) → F) × (Fin (lF * ℓ) → F)) ↦ ω.1)
      (fun (j : Fin lF) (ω : (Fin (lF * (kF - ℓ)) → F) × (Fin (lF * ℓ) → F)) (a : Fin (kF - ℓ)) ↦
        ω.1 (finProdFinEquiv (j, a)))
      (initialCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF)
      (finalCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lF * (kF - ℓ)) (lF * ℓ)) := by
  classical
  intro P_s P_κ GhatI GhatF
  have hmerge := thm_GRSsecureconv (rI := rF) (rF := rI) h0 hℓk hPBR hα hα0 u hGRS
  rw [isSecureConvertibleEncoding_iff] at hmerge ⊢
  refine ⟨?_, ?_⟩
  · by_cases hkF : 1 ≤ kF
    · have hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ) :=
        hasTwoSidedInverse_grsPrecoder hℓk (hα.comp (Fin.castAdd_injective _ _)) _
      have hI := isMDS_pbrFinalGen (rI := rF) (rF := rI) h0 hkF
        ((isParallelBlockReconstructible_iff M).mp hPBR).1
      have hF := isMDS_pbrInitialGen (rI := rF) (rF := rI) h0 hkF
        ((isParallelBlockReconstructible_iff M).mp hPBR).1
      exact hasDecodingProperty_split hP hI.1 hI.2 hF.1 hF.2
    · have hk0 : kF = 0 := by omega
      subst hk0
      rw [hasDecodingProperty_def]
      constructor
      · intro i B₁ _
        have hconst : (fun ω : (Fin (lF * (0 - ℓ)) → F) × (Fin (lF * ℓ) → F) ↦ ω.1) =
            fun _ ↦ 0 := by
          ext ω a; exact False.elim (Fin.elim0 (Fin.cast (by simp) a))
        rw [hconst]
        exact condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable
      · intro j B₂ _
        have hconst : (fun ω : (Fin (lF * (0 - ℓ)) → F) × (Fin (lF * ℓ) → F) ↦
            fun a : Fin (0 - ℓ) ↦ ω.1 (finProdFinEquiv (j, a))) = fun _ ↦ 0 := by
          ext ω a; exact False.elim (Fin.elim0 (Fin.cast (by simp) a))
        rw [hconst]
        exact condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable
  · have hsec := hmerge.2
    rw [hasEllSecrecy_def] at hsec ⊢
    intro EI EF hcard
    have hswap := hsec EF EI (by omega)
    let eSwap : ((EF → F) × (EI → F)) ≃ᵐ ((EI → F) × (EF → F)) := MeasurableEquiv.prodComm
    have heq :
        (fun ω ↦
          (fun e : EI ↦
            initialCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω e.1,
           fun e : EF ↦
            finalCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω e.1)) =
        eSwap ∘
          (fun ω ↦
            (fun e : EF ↦
              initialCodewordsGe (mergePartitionEquiv lF kF) P_s P_κ GhatF GhatI ω e.1,
             fun e : EI ↦
              finalCodewordsGe (mergePartitionEquiv lF kF) P_s P_κ GhatF GhatI ω e.1)) := by
      funext ω
      ext e
      · rw [← splitPartitionEquiv_eq_mergePartitionEquiv]
        exact initialCodewordsLt_eq_finalCodewordsGe
          (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω e.1
      · rw [← splitPartitionEquiv_eq_mergePartitionEquiv]
        exact finalCodewordsLt_eq_initialCodewordsGe
          (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω e.1
    rw [heq, condEntropyRVReal_comp_equiv_right eSwap
      measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable]
    exact hswap

end Theorem2

end Papers.arxiv_2610_34863
