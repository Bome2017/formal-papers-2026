module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Hamming

/-!
# The Generalized Random Access Problem: Dual-Code Viewpoint

Formalizes under standard Lean axioms the dual-code characterization of recovering sets,
dual-distance bounds on `α_I(s)`, and the dual-MDS specialization from Section 3.3 of
Gruica, Petrillo, and Zullo, "The Generalized Random Access Problem for Linear Codes"
(`arXiv:2608.20152v1`).

## Main declarations

- **Dual-code recovery criteria**: `mulVec_eq_sum_smul_col`,
  `mem_euclideanDual_generatedBy_iff`, `isRecoveringSet_singleton_iff_dual`,
  `isRecoveringSet_singleton_iff_dual_finset`, `isRecoveringSet_iff_dual`,
  `isRecoveringSet_iff_dual_finset`, `alphaCount_eq_card_dual`, `alphaCount_eq_card_dual_finset`.
- **Dual minimum-distance obstructions and MDS specialization**:
  `alphaCount_eq_zero_of_lt_dual`, `isRecoveringSet_iff_image_subset_of_succ_lt_dualMinDist`,
  `alphaCount_eq_choose_of_le_of_succ_lt_dualMinDist`,
  `alphaCount_eq_choose_of_dualMinDist_eq_succ`,
  `isMDS_euclideanDual_of_isSystematic_of_isMDS`,
  `hammingMinDist_euclideanDual_of_isSystematic_of_isMDS`,
  `alphaCount_eq_choose_of_isSystematic_of_isMDS_lt`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 3.3:
    - Lemma 3.4: `isRecoveringSet_singleton_iff_dual`,
      `isRecoveringSet_singleton_iff_dual_finset`.
    - Corollary 3.5: `isRecoveringSet_iff_dual`,
      `isRecoveringSet_iff_dual_finset`, `alphaCount_eq_card_dual`,
      `alphaCount_eq_card_dual_finset`.
    - Proposition 3.7: `alphaCount_eq_zero_of_lt_dual`,
      `isRecoveringSet_iff_image_subset_of_succ_lt_dualMinDist`,
      `alphaCount_eq_choose_of_le_of_succ_lt_dualMinDist`.
    - Remark 3.8: `alphaCount_eq_choose_of_dualMinDist_eq_succ`,
      `isMDS_euclideanDual_of_isSystematic_of_isMDS`,
      `hammingMinDist_euclideanDual_of_isSystematic_of_isMDS`,
      `alphaCount_eq_choose_of_isSystematic_of_isMDS_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix

section DualViewpoint
variable {F : Type*} [Field F] {k n : ℕ}

/-- Matrix-vector multiplication `G *ᵥ h` equals the column combination `∑ j, h j • G.col j`. -/
theorem mulVec_eq_sum_smul_col (G : Matrix (Fin k) (Fin n) F) (h : Fin n → F) :
    G *ᵥ h = ∑ j : Fin n, h j • G.col j := by
  ext r; rw [Matrix.mulVec_apply, dotProduct]; simp [mul_comm]

/-- A vector `h` lies in the Euclidean dual of `G.generatedBy` iff `∑ j, h j • G.col j = 0`. -/
theorem mem_euclideanDual_generatedBy_iff (G : Matrix (Fin k) (Fin n) F) (h : Fin n → F) :
    h ∈ Submodule.euclideanDual G.generatedBy ↔ ∑ j : Fin n, h j • G.col j = 0 := by
  rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy G, Matrix.mem_checkedBy_iff,
    mulVec_eq_sum_smul_col]

/-- For a systematic matrix `G`, `{i}` is `S`-recovering iff systematic coordinate `i` lies in `S`
or there is a dual codeword `h` nonzero at `i` with `support h ⊆ insert i S`. -/
theorem isRecoveringSet_singleton_iff_dual {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G)
    (i : Fin k) (S : Finset (Fin n)) :
    IsRecoveringSet G {i} S ↔
      Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Function.support h ⊆ insert (Fin.castLE hG.le i) (S : Set (Fin n)) := by
  classical
  let i₀ : Fin n := Fin.castLE hG.le i
  rw [isRecoveringSet_iff]; simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro hrec
    by_cases hiS : i₀ ∈ S
    · exact Or.inl hiS
    · refine Or.inr ?_
      have hrng : G.col '' (S : Set (Fin n)) = Set.range (fun j : S ↦ G.col j.1) := by ext v; simp
      rw [hrng, Submodule.mem_span_range_iff_exists_fun] at hrec; obtain ⟨c, hc⟩ := hrec
      let h : Fin n → F := fun j ↦ if j = i₀ then 1 else if hj : j ∈ S then -c ⟨j, hj⟩ else 0
      have hi₀_val : h i₀ = 1 := ite_eq_left (rfl : i₀ = i₀)
      refine ⟨h, (mem_euclideanDual_generatedBy_iff G h).mpr ?_,
        by rw [hi₀_val]; exact one_ne_zero, fun j hj ↦ ?_⟩
      · have hsupp : ∀ j : Fin n, j ∉ insert i₀ S → h j • G.col j = 0 := fun j hj ↦ by
          rw [Finset.mem_insert, not_or] at hj
          have h1 : j ≠ i₀ := hj.1; have h2 : j ∉ S := hj.2; simp [h, h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (insert i₀ S))
          (fun j _ hj ↦ hsupp j hj), Finset.sum_insert hiS]
        have hS_sum : ∑ j ∈ S, h j • G.col j = - ∑ j : S, c j • G.col j.1 := by
          have hsub : ∑ j ∈ S, h j • G.col j =
              ∑ j ∈ S.attach, (if hj : j.1 ∈ S then -c ⟨j.1, hj⟩ else 0) • G.col j.1 := by
            rw [← Finset.sum_attach S (fun j ↦ h j • G.col j)]
            exact Finset.sum_congr rfl fun j _ ↦ by
              have hne : j.1 ≠ i₀ := fun heq ↦ hiS (heq ▸ j.2); simp [h, hne]
          rw [hsub, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.2, neg_smul]
        rw [hi₀_val, one_smul, hG.col_castLE i, hS_sum, hc, add_neg_cancel]
      · rw [Function.mem_support] at hj; simp only [Set.mem_insert_iff, Finset.mem_coe]
        by_contra hnot; rw [not_or] at hnot
        have h1 : j ≠ i₀ := hnot.1; have h2 : j ∉ S := hnot.2; exact hj (by simp [h, h1, h2])
  · rintro (hiS | ⟨h, hdual, hi0, hsupp⟩)
    · rw [← hG.col_castLE i]; exact Submodule.subset_span ⟨i₀, hiS, rfl⟩
    · by_cases hiS : i₀ ∈ S
      · rw [← hG.col_castLE i]; exact Submodule.subset_span ⟨i₀, hiS, rfl⟩
      · have hsum : ∑ j : Fin n, h j • G.col j = 0 :=
          (mem_euclideanDual_generatedBy_iff G h).mp hdual
        have hsub : ∑ j : Fin n, h j • G.col j = ∑ j ∈ insert i₀ S, h j • G.col j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hj0 : h j = 0 := by
            by_contra hne; exact hj (by simpa [i₀] using hsupp (Function.mem_support.mpr hne))
          rw [hj0, zero_smul]
        rw [hsub, Finset.sum_insert hiS, hG.col_castLE i] at hsum
        have h1 : h i₀ • (Pi.single i (1 : F) : Fin k → F) = - ∑ j ∈ S, h j • G.col j :=
          eq_neg_of_add_eq_zero_left hsum
        have heq : Pi.single i (1 : F) = ∑ j ∈ S, (-(h j / h i₀)) • G.col j := by
          calc (Pi.single i (1 : F) : Fin k → F)
              = (h i₀)⁻¹ • (h i₀ • Pi.single i (1 : F)) := by
                  rw [smul_smul, inv_mul_cancel₀ hi0, one_smul]
            _ = (h i₀)⁻¹ • (- ∑ j ∈ S, h j • G.col j) := by rw [h1]
            _ = ∑ j ∈ S, (-(h j / h i₀)) • G.col j := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, neg_smul, ← div_eq_inv_mul]
        rw [heq]; exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private lemma filter_ne_zero_subset_iff [DecidableEq F] (h : Fin n → F) (T : Finset (Fin n)) :
    Finset.univ.filter (fun j ↦ h j ≠ 0) ⊆ T ↔ Function.support h ⊆ (T : Set (Fin n)) := by
  rw [← Finset.coe_subset, Finset.coe_filter_univ]; rfl

/-- Finset-support version of `isRecoveringSet_singleton_iff_dual`. -/
theorem isRecoveringSet_singleton_iff_dual_finset [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (i : Fin k) (S : Finset (Fin n)) :
    IsRecoveringSet G {i} S ↔
      Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Finset.univ.filter (fun j ↦ h j ≠ 0) ⊆ insert (Fin.castLE hG.le i) S := by
  rw [isRecoveringSet_singleton_iff_dual hG i S]
  refine or_congr_right (exists_congr fun h ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_)
  rw [filter_ne_zero_subset_iff, Finset.coe_insert]

/-- Dual-code characterization of `I`-recovering sets for a systematic matrix `G`. -/
theorem isRecoveringSet_iff_dual {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G)
    (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsRecoveringSet G I S ↔
      ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Function.support h ⊆ insert (Fin.castLE hG.le i) (S : Set (Fin n)) := by
  rw [show IsRecoveringSet G I S ↔ ∀ i ∈ I, IsRecoveringSet G {i} S by
    simp only [isRecoveringSet_iff, Finset.mem_singleton, forall_eq]]
  exact forall₂_congr fun i _ ↦ isRecoveringSet_singleton_iff_dual hG i S

/-- Finset-support version of `isRecoveringSet_iff_dual`. -/
theorem isRecoveringSet_iff_dual_finset [DecidableEq F] {G : Matrix (Fin k) (Fin n) F}
    (hG : IsSystematic G) (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsRecoveringSet G I S ↔
      ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Finset.univ.filter (fun j ↦ h j ≠ 0) ⊆ insert (Fin.castLE hG.le i) S := by
  rw [show IsRecoveringSet G I S ↔ ∀ i ∈ I, IsRecoveringSet G {i} S by
    simp only [isRecoveringSet_iff, Finset.mem_singleton, forall_eq]]
  exact forall₂_congr fun i _ ↦ isRecoveringSet_singleton_iff_dual_finset hG i S

/-- Dual-code counting identity for `alphaCount G I s` when `G` is systematic. -/
theorem alphaCount_eq_card_dual {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G)
    (I : Finset (Fin k)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦
      ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Function.support h ⊆ insert (Fin.castLE hG.le i) (S : Set (Fin n))] :
    alphaCount G I s =
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S : Finset (Fin n) ↦
        ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
          ∃ h ∈ Submodule.euclideanDual G.generatedBy,
            h (Fin.castLE hG.le i) ≠ 0 ∧
              Function.support h ⊆ insert (Fin.castLE hG.le i) (S : Set (Fin n))).card := by
  classical
  rw [alphaCount_def]; congr 1
  exact Finset.filter_congr fun S _ ↦ isRecoveringSet_iff_dual hG I S

/-- Finset-support version of `alphaCount_eq_card_dual`. -/
theorem alphaCount_eq_card_dual_finset [DecidableEq F] {G : Matrix (Fin k) (Fin n) F}
    (hG : IsSystematic G) (I : Finset (Fin k)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦
      ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
        ∃ h ∈ Submodule.euclideanDual G.generatedBy,
          h (Fin.castLE hG.le i) ≠ 0 ∧
            Finset.univ.filter (fun j ↦ h j ≠ 0) ⊆ insert (Fin.castLE hG.le i) S] :
    alphaCount G I s =
      (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S : Finset (Fin n) ↦
        ∀ i ∈ I, Fin.castLE hG.le i ∈ S ∨
          ∃ h ∈ Submodule.euclideanDual G.generatedBy,
            h (Fin.castLE hG.le i) ≠ 0 ∧
              Finset.univ.filter (fun j ↦ h j ≠ 0) ⊆ insert (Fin.castLE hG.le i) S).card := by
  classical
  rw [alphaCount_def]; congr 1
  exact Finset.filter_congr fun S _ ↦ isRecoveringSet_iff_dual_finset hG I S

/-- For `I` of cardinality `m` and `s < m`, `alphaCount G I s = 0`. -/
theorem alphaCount_eq_zero_of_lt_dual (G : Matrix (Fin k) (Fin n) F) {I : Finset (Fin k)}
    {m s : ℕ} (hI : I.card = m) (hs : s < m) : alphaCount G I s = 0 :=
  alphaCount_eq_zero_of_lt G (hI ▸ hs)

/-- When `s + 1 < d(C^⊥)`, an `s`-subset `S` is `I`-recovering iff it contains the systematic
positions indexed by `I`. -/
theorem isRecoveringSet_iff_image_subset_of_succ_lt_dualMinDist [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (I : Finset (Fin k))
    {S : Finset (Fin n)} {s : ℕ} (hS : S.card = s)
    (hsd : s + 1 <
      Set.hammingMinDist (Submodule.euclideanDual G.generatedBy : Set (Fin n → F))) :
    IsRecoveringSet G I S ↔ I.image (Fin.castLE hG.le) ⊆ S := by
  refine ⟨fun hrec j hj ↦ ?_, hG.isRecoveringSet_of_subset⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; by_contra hnot
  rcases (isRecoveringSet_singleton_iff_dual_finset hG i S).mp
    (hrec.anti_left (Finset.singleton_subset_iff.mpr hi)) with hmem | ⟨h, hdual, hi0, hsupp⟩
  · exact hnot hmem
  · have hne0 : h ≠ 0 := fun h0 ↦ hi0 (by rw [h0, Pi.zero_apply])
    have hdle : Set.hammingMinDist (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)) ≤
        hammingNorm h := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hdual hne0
    have hwt : hammingNorm h ≤ s + 1 := by
      have hcard : (Finset.univ.filter fun j ↦ h j ≠ 0).card ≤
          (insert (Fin.castLE hG.le i) S).card := Finset.card_le_card hsupp
      have hnorm : hammingNorm h = (Finset.univ.filter fun j ↦ h j ≠ 0).card := by
        simp [hammingNorm]
      rw [hnorm]; exact hcard.trans ((Finset.card_insert_le _ _).trans_eq (by rw [hS]))
    omega

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (U T : Finset α) (hTU : T ⊆ U) {m s : ℕ} (hT : T.card = m) (hms : m ≤ s) :
    ((U.powersetCard s).filter fun S ↦ T ⊆ S).card = (U.card - m).choose (s - m) := by
  have hbij : ((U.powersetCard s).filter fun S ↦ T ⊆ S).card =
      ((U \ T).powersetCard (s - m)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ T) ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hS.1.1 Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hT]⟩
    · intro S₁ hS₁ S₂ hS₂ h; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, h]
    · intro R hR; rw [Finset.mem_powersetCard] at hR
      have hdisj : Disjoint R T :=
        Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hR.1 hx)).2
      refine ⟨R ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hTU,
          by rw [Finset.card_union_of_disjoint hdisj, hR.2, hT]; exact Nat.sub_add_cancel hms⟩,
        Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTU, hT]

/-- When `m ≤ s` and `s + 1 < d(C^⊥)`, `alphaCount G I s = (n - m).choose (s - m)`. -/
theorem alphaCount_eq_choose_of_le_of_succ_lt_dualMinDist [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) {I : Finset (Fin k)} {m s : ℕ}
    (hI : I.card = m) (hms : m ≤ s)
    (hsd : s + 1 <
      Set.hammingMinDist (Submodule.euclideanDual G.generatedBy : Set (Fin n → F))) :
    alphaCount G I s = (n - m).choose (s - m) := by
  classical
  rw [alphaCount_def, Finset.filter_congr (fun S hS ↦
    isRecoveringSet_iff_image_subset_of_succ_lt_dualMinDist hG I
      (Finset.mem_powersetCard.mp hS).2 hsd)]
  simpa using card_powersetCard_filter_subset (Finset.univ : Finset (Fin n))
    (I.image (Fin.castLE hG.le)) (Finset.subset_univ _)
    ((Finset.card_image_of_injective I (Fin.castLE_injective hG.le)).trans hI) hms

/-- When `d(C^⊥) = k + 1`, `alphaCount G I s = (n - m).choose (s - m)` for all `m ≤ s < k`. -/
theorem alphaCount_eq_choose_of_dualMinDist_eq_succ [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) {I : Finset (Fin k)} {m s : ℕ}
    (hI : I.card = m) (hms : m ≤ s) (hsk : s < k)
    (hd : Set.hammingMinDist (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)) = k + 1) :
    alphaCount G I s = (n - m).choose (s - m) :=
  alphaCount_eq_choose_of_le_of_succ_lt_dualMinDist hG hI hms (by omega)

/-- For a systematic MDS generator matrix `G` with `k < n`, the dual code `C^⊥` is also MDS. -/
theorem isMDS_euclideanDual_of_isSystematic_of_isMDS [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (hkn : k < n)
    (hmds : TauCeti.IsMDS G.generatedBy) :
    TauCeti.IsMDS (Submodule.euclideanDual G.generatedBy) := by
  refine hmds.euclideanDual fun htop ↦ ?_
  have hdim : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, hG.rank_eq]
  rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
  omega

/-- For a systematic MDS generator matrix `G` with `k < n`, the dual minimum distance equals
`k + 1`. -/
theorem hammingMinDist_euclideanDual_of_isSystematic_of_isMDS [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (hkn : k < n)
    (hmds : TauCeti.IsMDS G.generatedBy) :
    Set.hammingMinDist (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)) = k + 1 := by
  have hdual_mds := isMDS_euclideanDual_of_isSystematic_of_isMDS hG hkn hmds
  have hsum := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
  have hdim : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, hG.rank_eq]
  rw [hdim, Fintype.card_fin] at hsum
  rw [hdual_mds.hammingMinDist_eq, Fintype.card_fin]
  omega

/-- For any systematic MDS generator matrix `G` with `k < n`,
`alphaCount G I s = (n - m).choose (s - m)` for all `m ≤ s < k`. -/
theorem alphaCount_eq_choose_of_isSystematic_of_isMDS_lt [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (hkn : k < n)
    (hmds : TauCeti.IsMDS G.generatedBy) {I : Finset (Fin k)} {m s : ℕ}
    (hI : I.card = m) (hms : m ≤ s) (hsk : s < k) :
    alphaCount G I s = (n - m).choose (s - m) :=
  alphaCount_eq_choose_of_dualMinDist_eq_succ hG hI hms hsk
    (hammingMinDist_euclideanDual_of_isSystematic_of_isMDS hG hkn hmds)

end DualViewpoint

end Papers.arxiv_2608_20152
