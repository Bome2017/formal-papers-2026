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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_20152.AutomorphismGroup
public import Papers.arxiv_2608_20152.DualCode
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Generalized Random Access Problem: Elementary Examples

Formalizes under standard Lean axioms the two elementary benchmark families from Section 3.5 of
Gruica, Petrillo, and Zullo, "The Generalized Random Access Problem for Linear Codes"
(`arXiv:2608.20152v1`): the asymmetric encoder `G = (e_1, ..., e_k, e_1)` and the systematic
single-parity-check encoder `G = (I_k | 1)`.

## Main declarations

- **Asymmetric encoder**: `asymmetricGeneratorMatrix`, `isSystematic_asymmetricGeneratorMatrix`,
  `rank_asymmetricGeneratorMatrix`, `expectedRecoveryTime_asymmetricGeneratorMatrix_zero`,
  `expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero`,
  `maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_two_le`,
  `maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_eq_one`,
  `avgExpectedRecoveryTime_asymmetricGeneratorMatrix_one`.
- **Systematic single-parity-check encoder**: `singleParityGeneratorMatrix`,
  `isSystematic_singleParityGeneratorMatrix`, `rank_singleParityGeneratorMatrix`,
  `alphaCount_singleParityGeneratorMatrix`, `expectedRecoveryTime_singleParityGeneratorMatrix`,
  `expectedRecoveryTime_singleParityGeneratorMatrix_singleton`,
  `expectedRecoveryTime_singleParityGeneratorMatrix_univ`,
  `inducedInfoPermGroup_singleParityGeneratorMatrix`,
  `instIsPretransitiveInducedInfoPermGroupSingleParityGeneratorMatrix`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 3.5:
    - Example 3.12: `asymmetricGeneratorMatrix`,
      `rank_asymmetricGeneratorMatrix`, `expectedRecoveryTime_asymmetricGeneratorMatrix_zero`,
      `expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero`,
      `maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_two_le`,
      `maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_eq_one`,
      `avgExpectedRecoveryTime_asymmetricGeneratorMatrix_one`.
    - Example 3.13: `singleParityGeneratorMatrix`,
      `isSystematic_singleParityGeneratorMatrix`, `rank_singleParityGeneratorMatrix`,
      `alphaCount_singleParityGeneratorMatrix`,
      `expectedRecoveryTime_singleParityGeneratorMatrix`,
      `expectedRecoveryTime_singleParityGeneratorMatrix_singleton`,
      `expectedRecoveryTime_singleParityGeneratorMatrix_univ`,
      `inducedInfoPermGroup_singleParityGeneratorMatrix`,
      `instIsPretransitiveInducedInfoPermGroupSingleParityGeneratorMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix

section ElementaryExamples

/-- The `k × (k + 1)` generator matrix `G = (e_1, e_2, ..., e_k, e_1)`. -/
def asymmetricGeneratorMatrix (F : Type*) [Field F] (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) F :=
  Matrix.of fun i j ↦
    if (j : ℕ) < k then (if (i : ℕ) = j then (1 : F) else 0)
    else (if (i : ℕ) = 0 then (1 : F) else 0)

section
variable {F : Type*} [Field F]

/-- Entrywise evaluation of `asymmetricGeneratorMatrix`. -/
@[simp]
theorem asymmetricGeneratorMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    asymmetricGeneratorMatrix F k i j =
      if (j : ℕ) < k then (if (i : ℕ) = j then (1 : F) else 0)
      else (if (i : ℕ) = 0 then (1 : F) else 0) := by rfl

/-- `asymmetricGeneratorMatrix F k` is systematic. -/
theorem isSystematic_asymmetricGeneratorMatrix (k : ℕ) :
    IsSystematic (asymmetricGeneratorMatrix F k) := by
  refine ⟨Nat.le_succ k, ?_⟩; ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- `asymmetricGeneratorMatrix F k` has full row rank `k`. -/
theorem rank_asymmetricGeneratorMatrix (k : ℕ) :
    (asymmetricGeneratorMatrix F k).rank = k :=
  (isSystematic_asymmetricGeneratorMatrix k).rank_eq

private lemma linearMap_apply_eq_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module F V]
    {S : Set V} {v : V} (φ : V →ₗ[F] F) (hvan : ∀ w ∈ S, φ w = 0)
    (hv : v ∈ Submodule.span F S) : φ v = 0 :=
  Submodule.span_induction hvan (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ by simp [hx]) hv

private lemma expectedRecoveryTime_eq_sum_choose_sub_alphaCount
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k)
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    expectedRecoveryTime G I =
      ∑ s ∈ Finset.range n,
        ((n.choose s - alphaCount G I s : ℕ) : ℝ) / ((n - 1).choose s : ℝ) := by
  have ⟨i₀, _⟩ := hI
  have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  rw [expectedRecoveryTime_eq G hG I hI]
  have hharm : (n : ℝ) * (harmonic n : ℝ) =
      ∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) := by
    have hterm : ∀ s ∈ Finset.range n,
        (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
      intro s hs; have hs_lt : s < n := Finset.mem_range.mp hs
      have hid := Nat.choose_mul_succ_eq (n - 1) s; rw [Nat.sub_add_cancel hn] at hid
      have hidR : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
        exact_mod_cast hid
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (Nat.cast_ne_zero.mpr (by omega)), ← hidR, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect]
    have href : ∑ s ∈ Finset.range n, (n : ℝ) / ((n - (n - 1 - s) : ℕ) : ℝ) =
        (n : ℝ) * ∑ s ∈ Finset.range n, ((s + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < n := Finset.mem_range.mp hs
      rw [show n - (n - 1 - s) = s + 1 by omega, div_eq_mul_inv]
    rw [href]; congr 1; rw [harmonic, Rat.cast_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  have hico0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have halpha_range : ∑ s ∈ Finset.Ico 1 n, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) =
      ∑ s ∈ Finset.range n, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) := by
    rw [hico0, Finset.sum_insert (by simp), alphaCount_zero_of_nonempty G hI, Nat.cast_zero,
      zero_div, zero_add]
  rw [hharm, halpha_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← sub_div, Nat.cast_sub (alphaCount_le_choose G I s)]

private lemma isRecoveringSet_asymmetric_zero_iff {k : ℕ} (hk : 0 < k)
    (S : Finset (Fin (k + 1))) :
    IsRecoveringSet (asymmetricGeneratorMatrix F k) {⟨0, hk⟩} S ↔
      (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ S ∨ (⟨k, lt_add_one k⟩ : Fin (k + 1)) ∈ S := by
  let G := asymmetricGeneratorMatrix F k
  let i₀ : Fin k := ⟨0, hk⟩
  let j₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let jₖ : Fin (k + 1) := ⟨k, lt_add_one k⟩
  have hj₀ : G.col j₀ = Pi.single i₀ (1 : F) := by
    ext r; simp only [G, Matrix.col_apply, asymmetricGeneratorMatrix_apply, Pi.single_apply,
      j₀, i₀, hk, ↓reduceIte]
    by_cases hr : r.1 = 0 <;> simp [hr, Fin.ext_iff]
  have hjₖ : G.col jₖ = Pi.single i₀ (1 : F) := by
    ext r; simp only [G, Matrix.col_apply, asymmetricGeneratorMatrix_apply, Pi.single_apply,
      jₖ, i₀, lt_irrefl, ↓reduceIte]
    by_cases hr : r.1 = 0 <;> simp [hr, Fin.ext_iff]
  rw [isRecoveringSet_iff]; simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro hmem; by_contra hnot; rw [not_or] at hnot
    let φ : (Fin k → F) →ₗ[F] F := LinearMap.proj i₀
    have hvan : ∀ v ∈ G.col '' (S : Set (Fin (k + 1))), φ v = 0 := by
      rintro _ ⟨j, hj, rfl⟩
      have hj1 : j ≠ j₀ := by rintro rfl; exact hnot.1 hj
      have hj2 : j ≠ jₖ := by rintro rfl; exact hnot.2 hj
      simp only [φ, LinearMap.proj_apply, Matrix.col_apply]; dsimp [G, i₀]
      by_cases hjk : j.1 < k
      · have hij : (0 : ℕ) ≠ j.1 := fun h ↦ hj1 (Fin.ext h.symm)
        simp [hjk, hij]
      · exact absurd (Fin.ext (by dsimp [jₖ]; omega)) hj2
    have hspan := linearMap_apply_eq_zero_of_mem_span φ hvan hmem
    have h1 : φ (Pi.single i₀ (1 : F)) = 1 := by simp [φ]
    rw [h1] at hspan; exact one_ne_zero hspan
  · rintro (h | h)
    · rw [← hj₀]; exact Submodule.subset_span ⟨j₀, h, rfl⟩
    · rw [← hjₖ]; exact Submodule.subset_span ⟨jₖ, h, rfl⟩

private lemma isRecoveringSet_asymmetric_ne_zero_iff {k : ℕ} (i : Fin k) (hi : i.1 ≠ 0)
    (S : Finset (Fin (k + 1))) :
    IsRecoveringSet (asymmetricGeneratorMatrix F k) {i} S ↔
      (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (k + 1)) ∈ S := by
  let jᵢ : Fin (k + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have hjᵢ : (asymmetricGeneratorMatrix F k).col jᵢ = Pi.single i (1 : F) := by
    ext r; simp only [Matrix.col_apply, asymmetricGeneratorMatrix_apply, Pi.single_apply,
      jᵢ, i.isLt, ↓reduceIte]
    by_cases hr : r.1 = i.1 <;> simp [hr, Fin.ext_iff]
  rw [isRecoveringSet_iff]; simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro hmem; by_contra hnot
    let φ : (Fin k → F) →ₗ[F] F := LinearMap.proj i
    have hvan : ∀ v ∈ (asymmetricGeneratorMatrix F k).col '' (S : Set (Fin (k + 1))), φ v = 0 := by
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ jᵢ := by rintro rfl; exact hnot hj
      simp only [φ, LinearMap.proj_apply, Matrix.col_apply, asymmetricGeneratorMatrix_apply]
      by_cases hjk : j.1 < k
      · have hij : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hjk, hij]
      · simp [hjk, hi]
    have hspan := linearMap_apply_eq_zero_of_mem_span φ hvan hmem
    simp [φ] at hspan
  · intro h; rw [← hjᵢ]; exact Submodule.subset_span ⟨jᵢ, h, rfl⟩

/-- For `G = (e_1, ..., e_k, e_1)`, `𝔼[τ_{1}(G)] = (k + 1) / 2`. -/
theorem expectedRecoveryTime_asymmetricGeneratorMatrix_zero {k : ℕ} (hk : 0 < k) :
    expectedRecoveryTime (asymmetricGeneratorMatrix F k) {⟨0, hk⟩} = ((k + 1 : ℕ) : ℝ) / 2 := by
  classical
  let G := asymmetricGeneratorMatrix F k
  let i₀ : Fin k := ⟨0, hk⟩
  let j₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let jₖ : Fin (k + 1) := ⟨k, lt_add_one k⟩
  have hjne : j₀ ≠ jₖ := fun h ↦ hk.ne' (Fin.ext_iff.mp h).symm
  rw [expectedRecoveryTime_eq_sum_choose_sub_alphaCount G (rank_asymmetricGeneratorMatrix k)
    {i₀} (Finset.singleton_nonempty i₀)]
  have hcard_not : ∀ s : ℕ, (k + 1).choose s - alphaCount G {i₀} s = (k - 1).choose s := by
    intro s
    rw [← @card_not_isRecoveringSet_eq_choose_sub_alphaCount
      _ _ _ _ G {i₀} s (Classical.decPred _)]
    have hfilt : ((Finset.univ : Finset (Fin (k + 1))).powersetCard s).filter
        (fun S ↦ ¬ IsRecoveringSet G {i₀} S) =
        (Finset.univ \ ({j₀, jₖ} : Finset (Fin (k + 1)))).powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_sdiff, Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
        and_comm]
      rw [isRecoveringSet_asymmetric_zero_iff hk, not_or]
      change S.card = s ∧ j₀ ∉ S ∧ jₖ ∉ S ↔ S.card = s ∧ jₖ ∉ S ∧ j₀ ∉ S; tauto
    rw [hfilt, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hjne, show k + 1 - 2 = k - 1 by omega]
  have hterm : ∀ s ∈ Finset.range (k + 1),
      ((k - 1).choose s : ℝ) / (k.choose s : ℝ) = ((k - s : ℕ) : ℝ) / (k : ℝ) := by
    intro s hs; have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rcases eq_or_lt_of_le hs_le with rfl | hs_lt
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.sub_self]; simp
    · have hid := Nat.choose_mul_succ_eq (k - 1) s; rw [Nat.sub_add_cancel hk] at hid
      have hidR : ((k - 1).choose s : ℝ) * (k : ℝ) = (k.choose s : ℝ) * ((k - s : ℕ) : ℝ) := by
        exact_mod_cast hid
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hs_le).ne')
        (Nat.cast_ne_zero.mpr hk.ne'), hidR, mul_comm]
  simp_rw [Nat.add_sub_cancel, hcard_not]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum_id : ∑ s ∈ Finset.range (k + 1), (k - s) = k * (k + 1) / 2 := by
    rw [← Finset.sum_range_reflect (fun s ↦ k - s) (k + 1)]
    have href : ∑ s ∈ Finset.range (k + 1), (k - (k + 1 - 1 - s)) =
        ∑ s ∈ Finset.range (k + 1), s :=
      Finset.sum_congr rfl fun s hs ↦ by have := Finset.mem_range.mp hs; omega
    rw [href, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [hsum_id, Nat.cast_div (Nat.even_mul_succ_self k).two_dvd (by norm_num), Nat.cast_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  norm_num; field_simp

/-- For `G = (e_1, ..., e_k, e_1)` and `i ≠ 0`, `𝔼[τ_{i}(G)] = k + 1`. -/
theorem expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero {k : ℕ} (i : Fin k)
    (hi : i.1 ≠ 0) :
    expectedRecoveryTime (asymmetricGeneratorMatrix F k) {i} = ((k + 1 : ℕ) : ℝ) := by
  classical
  let G := asymmetricGeneratorMatrix F k
  let jᵢ : Fin (k + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  rw [expectedRecoveryTime_eq_sum_choose_sub_alphaCount G (rank_asymmetricGeneratorMatrix k)
    {i} (Finset.singleton_nonempty i)]
  have hcard_not : ∀ s : ℕ, (k + 1).choose s - alphaCount G {i} s = k.choose s := by
    intro s
    rw [← @card_not_isRecoveringSet_eq_choose_sub_alphaCount
      _ _ _ _ G {i} s (Classical.decPred _)]
    have hfilt : ((Finset.univ : Finset (Fin (k + 1))).powersetCard s).filter
        (fun S ↦ ¬ IsRecoveringSet G {i} S) =
        (Finset.univ \ ({jᵢ} : Finset (Fin (k + 1)))).powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_sdiff, Finset.disjoint_singleton_right, and_comm]
      rw [isRecoveringSet_asymmetric_ne_zero_iff i hi]
    rw [hfilt, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, Nat.add_sub_cancel]
  have hterm : ∀ s ∈ Finset.range (k + 1), (k.choose s : ℝ) / (k.choose s : ℝ) = 1 :=
    fun s hs ↦ div_self (Nat.cast_ne_zero.mpr
      (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).ne')
  simp_rw [Nat.add_sub_cancel, hcard_not]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- For `G = (e_1, ..., e_k, e_1)` and `2 ≤ k`, `T_max^{(1)}(G) = k + 1`. -/
theorem maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    maxExpectedRecoveryTime (asymmetricGeneratorMatrix F k) 1 = ((k + 1 : ℕ) : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine maxExpectedRecoveryTime_le _ (by omega) fun I hI ↦ ?_
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
        expectedRecoveryTime_asymmetricGeneratorMatrix_zero (by omega)]
      linarith
    · rw [expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero i hi0]
  · let i₁ : Fin k := ⟨1, by omega⟩
    rw [← expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero (F := F) i₁ (by simp [i₁])]
    exact expectedRecoveryTime_le_maxExpectedRecoveryTime _ (Finset.card_singleton i₁)

/-- For `G = (e_1, e_1)` (`k = 1`), `T_max^{(1)}(G) = 1`. -/
theorem maxExpectedRecoveryTime_asymmetricGeneratorMatrix_one_of_eq_one :
    maxExpectedRecoveryTime (asymmetricGeneratorMatrix F 1) 1 = 1 := by
  let i₀ : Fin 1 := ⟨0, Nat.one_pos⟩
  have h0 : expectedRecoveryTime (asymmetricGeneratorMatrix F 1) {i₀} = 1 := by
    rw [expectedRecoveryTime_asymmetricGeneratorMatrix_zero Nat.one_pos]; norm_num
  refine le_antisymm (maxExpectedRecoveryTime_le _ le_rfl fun I hI ↦ ?_)
    (h0 ▸ expectedRecoveryTime_le_maxExpectedRecoveryTime _ (Finset.card_singleton i₀))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  rw [show i = i₀ from Fin.ext (Nat.lt_one_iff.mp i.2), h0]

/-- For `G = (e_1, ..., e_k, e_1)` and `1 ≤ k`,
`T_avg^{(1)}(G) = ((k + 1) / 2 + (k - 1) * (k + 1)) / k`. -/
theorem avgExpectedRecoveryTime_asymmetricGeneratorMatrix_one {k : ℕ} (hk : 1 ≤ k) :
    avgExpectedRecoveryTime (asymmetricGeneratorMatrix F k) 1 =
      (((k + 1 : ℕ) : ℝ) / 2 + ((k - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) / (k : ℝ) := by
  rw [avgExpectedRecoveryTime_def, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]; congr 1; let i₀ : Fin k := ⟨0, hk⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    expectedRecoveryTime_asymmetricGeneratorMatrix_zero hk]; congr 1
  have hcongr : ∑ i ∈ Finset.univ.erase i₀,
      expectedRecoveryTime (asymmetricGeneratorMatrix F k) {i} =
      ∑ _i ∈ Finset.univ.erase i₀, ((k + 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ expectedRecoveryTime_asymmetricGeneratorMatrix_ne_zero i
      fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

/-- The `k × (k + 1)` systematic single-parity-check generator matrix `G = (I_k | 1)`. -/
def singleParityGeneratorMatrix (F : Type*) [Field F] (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) F :=
  Matrix.of fun i j ↦ if (j : ℕ) < k then (if (i : ℕ) = j then (1 : F) else 0) else 1

section
variable {F : Type*} [Field F]

/-- Entrywise evaluation of `singleParityGeneratorMatrix`. -/
@[simp]
theorem singleParityGeneratorMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    singleParityGeneratorMatrix F k i j =
      if (j : ℕ) < k then (if (i : ℕ) = j then (1 : F) else 0) else 1 := by rfl

/-- `singleParityGeneratorMatrix F k` is systematic. -/
theorem isSystematic_singleParityGeneratorMatrix (k : ℕ) :
    IsSystematic (singleParityGeneratorMatrix F k) := by
  refine ⟨Nat.le_succ k, ?_⟩; ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- `singleParityGeneratorMatrix F k` has full row rank `k`. -/
theorem rank_singleParityGeneratorMatrix (k : ℕ) :
    (singleParityGeneratorMatrix F k).rank = k :=
  (isSystematic_singleParityGeneratorMatrix k).rank_eq

private lemma col_singleParity_castSucc (k : ℕ) (r : Fin k) :
    (singleParityGeneratorMatrix F k).col r.castSucc = Pi.single r (1 : F) := by
  ext i
  simp only [Matrix.col_apply, singleParityGeneratorMatrix_apply, Fin.val_castSucc, r.isLt,
    ↓reduceIte, Pi.single_apply]
  by_cases hi : i.1 = r.1 <;> simp [hi, Fin.ext_iff]

private lemma col_singleParity_last (k : ℕ) :
    (singleParityGeneratorMatrix F k).col (Fin.last k) = fun _ : Fin k ↦ (1 : F) := by
  ext i; simp

private lemma isRecoveringSet_singleParity_of_card_lt {k : ℕ}
    {I : Finset (Fin k)} {S : Finset (Fin (k + 1))} (hS : S.card < k) :
    IsRecoveringSet (singleParityGeneratorMatrix F k) I S ↔ I.image Fin.castSucc ⊆ S := by
  let G := singleParityGeneratorMatrix F k
  refine ⟨fun hrec ↦ ?_, (isSystematic_singleParityGeneratorMatrix k).isRecoveringSet_of_subset⟩
  by_contra hnot; rw [Finset.not_subset] at hnot
  obtain ⟨j₁, hj₁img, hj₁S⟩ := hnot
  obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hj₁img
  have hmem : Pi.single i₁ (1 : F) ∈ Submodule.span F (G.col '' (S : Set (Fin (k + 1)))) :=
    hrec i₁ hi₁
  by_cases hp : Fin.last k ∈ S
  · let R : Finset (Fin k) := Finset.univ.filter fun r ↦ r.castSucc ∈ S
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨Fin.last k, hp⟩
    have hk2 : 2 ≤ k := by omega
    have hRcard : R.card ≤ k - 2 := by
      have himg : R.image Fin.castSucc ⊆ S.erase (Fin.last k) := by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r, (Finset.mem_filter.mp hr).2⟩
      have h1 : R.card ≤ (S.erase (Fin.last k)).card :=
        (Finset.card_image_of_injective R (Fin.castSucc_injective (n := k))).symm.trans_le
          (Finset.card_le_card himg)
      rw [Finset.card_erase_of_mem hp] at h1; omega
    have hi₁R : i₁ ∉ R := fun h ↦ hj₁S (Finset.mem_filter.mp h).2
    have hcomp_card : 1 ≤ ((Finset.univ \ R).erase i₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₁R⟩),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hcomp_card
    have hr₀ne : r₀ ≠ i₁ := (Finset.mem_erase.mp hr₀).1
    have hr₀S : r₀.castSucc ∉ S := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr₀).2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let φ : (Fin k → F) →ₗ[F] F :=
      (LinearMap.proj i₁ : (Fin k → F) →ₗ[F] F) - LinearMap.proj r₀
    have hvan : ∀ v ∈ G.col '' (S : Set (Fin (k + 1))), φ v = 0 := by
      rintro _ ⟨j, hj, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl
      · have hri₁ : r ≠ i₁ := fun h ↦ hj₁S (h ▸ hj)
        have hrr₀ : r ≠ r₀ := fun h ↦ hr₀S (h ▸ hj)
        simp [φ, G, col_singleParity_castSucc, hri₁, hrr₀]
      · simp [φ, G, col_singleParity_last]
    have hspan := linearMap_apply_eq_zero_of_mem_span φ hvan hmem
    simp [φ, hr₀ne.symm] at hspan
  · let φ : (Fin k → F) →ₗ[F] F := LinearMap.proj i₁
    have hvan : ∀ v ∈ G.col '' (S : Set (Fin (k + 1))), φ v = 0 := by
      rintro _ ⟨j, hj, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl
      · have hri₁ : r ≠ i₁ := fun h ↦ hj₁S (h ▸ hj)
        simp [φ, G, col_singleParity_castSucc, hri₁]
      · exact absurd hj hp
    have hspan := linearMap_apply_eq_zero_of_mem_span φ hvan hmem
    simp [φ] at hspan

private lemma isRecoveringSet_singleParity_of_card_eq {k : ℕ}
    (I : Finset (Fin k)) {S : Finset (Fin (k + 1))} (hS : S.card = k) :
    IsRecoveringSet (singleParityGeneratorMatrix F k) I S := by
  let G := singleParityGeneratorMatrix F k
  have hcomp : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcomp
  have hmem_of_ne : ∀ j : Fin (k + 1), j ≠ j₀ → j ∈ S := fun j hj ↦ by
    by_contra hnot
    have hmem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hj₀, Finset.mem_singleton] at hmem; exact hj hmem
  rw [isRecoveringSet_iff]; intro i _
  by_cases hi : i.castSucc = j₀
  · have hpS : Fin.last k ∈ S := hmem_of_ne (Fin.last k) (hi ▸ (Fin.castSucc_ne_last i).symm)
    have hrS : ∀ r ∈ Finset.univ.erase i, r.castSucc ∈ S := fun r hr ↦
      hmem_of_ne r.castSucc (hi ▸ (Fin.castSucc_injective (n := k)).ne (Finset.mem_erase.mp hr).1)
    have hsum_all : G.col (Fin.last k) = ∑ r : Fin k, G.col r.castSucc := by
      ext x; simp [G, col_singleParity_castSucc]
    have hdecomp : Pi.single i (1 : F) =
        G.col (Fin.last k) - ∑ r ∈ Finset.univ.erase i, G.col r.castSucc := by
      rw [hsum_all, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        col_singleParity_castSucc, add_sub_cancel_right]
    rw [hdecomp]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, hpS, rfl⟩)
      (Submodule.sum_mem _ fun r hr ↦ Submodule.subset_span ⟨r.castSucc, hrS r hr, rfl⟩)
  · rw [← col_singleParity_castSucc (F := F) k i]
    exact Submodule.subset_span ⟨i.castSucc, hmem_of_ne i.castSucc hi, rfl⟩

/-- For `G = (I_k | 1)` and `s < |I|`, `alphaCount G I s = 0`. -/
theorem alphaCount_singleParityGeneratorMatrix_lt (k : ℕ) {I : Finset (Fin k)}
    {m s : ℕ} (hI : I.card = m) (hs : s < m) :
    alphaCount (singleParityGeneratorMatrix F k) I s = 0 :=
  alphaCount_eq_zero_of_lt _ (hI ▸ hs)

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

/-- For `G = (I_k | 1)` with `|I| = m ≥ 1` and `m ≤ s ≤ k - 1`,
`alphaCount G I s = (k - m + 1).choose (s - m)`. -/
theorem alphaCount_singleParityGeneratorMatrix_between (k : ℕ) {I : Finset (Fin k)}
    {m s : ℕ} (hI : I.card = m) (hm : 1 ≤ m) (hms : m ≤ s) (hsk : s ≤ k - 1) :
    alphaCount (singleParityGeneratorMatrix F k) I s = (k - m + 1).choose (s - m) := by
  classical
  have hmk : m ≤ k := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
  have hk1 : 1 ≤ k := hm.trans hmk
  have hslt : s < k := by omega
  rw [alphaCount_def]
  have hfilt : ((Finset.univ : Finset (Fin (k + 1))).powersetCard s).filter
      (fun S ↦ IsRecoveringSet (singleParityGeneratorMatrix F k) I S) =
      ((Finset.univ : Finset (Fin (k + 1))).powersetCard s).filter
        (fun S ↦ I.image Fin.castSucc ⊆ S) :=
    Finset.filter_congr fun S hS ↦ isRecoveringSet_singleParity_of_card_lt
      ((Finset.mem_powersetCard.mp hS).2 ▸ hslt)
  rw [hfilt]
  have himg : (I.image Fin.castSucc).card = m :=
    (Finset.card_image_of_injective I (Fin.castSucc_injective (n := k))).trans hI
  have hcho := card_powersetCard_filter_subset (Finset.univ : Finset (Fin (k + 1)))
    (I.image Fin.castSucc) (Finset.subset_univ _) himg hms
  rw [Finset.card_univ, Fintype.card_fin] at hcho; rw [hcho]; congr 1; omega

/-- For `G = (I_k | 1)`, `alphaCount G I k = k + 1`. -/
theorem alphaCount_singleParityGeneratorMatrix_self (k : ℕ) (I : Finset (Fin k)) :
    alphaCount (singleParityGeneratorMatrix F k) I k = k + 1 := by
  classical
  rw [alphaCount_def]
  have hfilt : ((Finset.univ : Finset (Fin (k + 1))).powersetCard k).filter
      (fun S ↦ IsRecoveringSet (singleParityGeneratorMatrix F k) I S) =
      (Finset.univ : Finset (Fin (k + 1))).powersetCard k := by
    rw [Finset.filter_eq_self]
    intro S hS; exact isRecoveringSet_singleParity_of_card_eq I (Finset.mem_powersetCard.mp hS).2
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_succ_self_right]

/-- For `G = (I_k | 1)`, `alphaCount G I (k + 1) = 1`. -/
theorem alphaCount_singleParityGeneratorMatrix_succ (k : ℕ) (I : Finset (Fin k)) :
    alphaCount (singleParityGeneratorMatrix F k) I (k + 1) = 1 :=
  alphaCount_self _ (rank_singleParityGeneratorMatrix k) I

/-- Piecewise formula for `alphaCount (singleParityGeneratorMatrix F k) I s` when `|I| = m ≥ 1`
and `0 ≤ s ≤ k + 1`. -/
theorem alphaCount_singleParityGeneratorMatrix (k : ℕ) {I : Finset (Fin k)}
    {m : ℕ} (hI : I.card = m) (hm : 1 ≤ m) (s : ℕ) (hs : s ≤ k + 1) :
    alphaCount (singleParityGeneratorMatrix F k) I s =
      if s < m then 0
      else if s ≤ k - 1 then (k - m + 1).choose (s - m)
      else if s = k then k + 1
      else 1 := by
  have hmk : m ≤ k := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
  have hk1 : 1 ≤ k := hm.trans hmk
  split_ifs with h1 h2 h3
  · exact alphaCount_singleParityGeneratorMatrix_lt k hI h1
  · exact alphaCount_singleParityGeneratorMatrix_between k hI hm (not_lt.mp h1) h2
  · rw [h3]; exact alphaCount_singleParityGeneratorMatrix_self k I
  · rw [show s = k + 1 by omega]; exact alphaCount_singleParityGeneratorMatrix_succ k I

/-- Exact expected recovery time for `G = (I_k | 1)` and `|I| = m ≥ 1`:
`𝔼[τ_I(G)] = (k + 1)(H_{k+1} - 1) - ∑ s ∈ Ico m k, choose (k - m + 1) (s - m) / choose k s`. -/
theorem expectedRecoveryTime_singleParityGeneratorMatrix (k : ℕ) {I : Finset (Fin k)}
    {m : ℕ} (hI : I.card = m) (hm : 1 ≤ m) :
    expectedRecoveryTime (singleParityGeneratorMatrix F k) I =
      ((k + 1 : ℕ) : ℝ) * ((harmonic (k + 1) : ℝ) - 1) -
        ∑ s ∈ Finset.Ico m k, ((k - m + 1).choose (s - m) : ℝ) / (k.choose s : ℝ) := by
  have hmk : m ≤ k := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
  have hk1 : 1 ≤ k := hm.trans hmk
  have hIne : I.Nonempty := Finset.card_pos.mp (hI ▸ hm)
  rw [expectedRecoveryTime_eq _ (rank_singleParityGeneratorMatrix k) I hIne, Nat.add_sub_cancel]
  have hico_top : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico_top, Finset.sum_insert (by simp), alphaCount_singleParityGeneratorMatrix_self,
    Nat.choose_self, Nat.cast_one, div_one, ← Finset.Ico_union_Ico_eq_Ico hm hmk,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 m k)]
  have hlow_zero : ∑ s ∈ Finset.Ico 1 m,
      (alphaCount (singleParityGeneratorMatrix F k) I s : ℝ) / (k.choose s : ℝ) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [alphaCount_singleParityGeneratorMatrix_lt k hI (Finset.mem_Ico.mp hs).2,
        Nat.cast_zero, zero_div]
  have hmid_eq : ∑ s ∈ Finset.Ico m k,
      (alphaCount (singleParityGeneratorMatrix F k) I s : ℝ) / (k.choose s : ℝ) =
      ∑ s ∈ Finset.Ico m k, ((k - m + 1).choose (s - m) : ℝ) / (k.choose s : ℝ) :=
    Finset.sum_congr rfl fun s hs ↦ by
      obtain ⟨hms, hsk⟩ := Finset.mem_Ico.mp hs
      rw [alphaCount_singleParityGeneratorMatrix_between k hI hm hms (by omega)]
  rw [hlow_zero, zero_add, hmid_eq]; ring

/-- Singleton specialization (`m = 1`) for `G = (I_k | 1)`: `𝔼[τ_{i}(G)] = k`. -/
theorem expectedRecoveryTime_singleParityGeneratorMatrix_singleton (k : ℕ) (i : Fin k) :
    expectedRecoveryTime (singleParityGeneratorMatrix F k) {i} = (k : ℝ) := by
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt i.pos
  rw [expectedRecoveryTime_singleParityGeneratorMatrix k (Finset.card_singleton i) le_rfl]
  have hid := sum_choose_div_choose_pred (K := ℝ) (n := k + 1) (c := 1) le_rfl (by omega)
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
  have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hh1, hsub1] at hid
  have hico : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp), Nat.choose_self, Nat.cast_one, div_one] at hid
  have hsub2 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hck : (k.choose (k - 1) : ℝ) = (k : ℝ) := by
    nth_rw 1 [← hsub2]; rw [Nat.choose_succ_self_right, hsub2]
  rw [hck] at hid; rw [hsub2]; linarith

/-- Full-recovery specialization (`m = k`) for `G = (I_k | 1)`: for `0 < k`,
`𝔼[τ_{[k]}(G)] = (k + 1)(H_{k+1} - 1)`. -/
theorem expectedRecoveryTime_singleParityGeneratorMatrix_univ {k : ℕ} (hk : 0 < k) :
    expectedRecoveryTime (singleParityGeneratorMatrix F k) Finset.univ =
      ((k + 1 : ℕ) : ℝ) * ((harmonic (k + 1) : ℝ) - 1) := by
  rw [expectedRecoveryTime_singleParityGeneratorMatrix k (Fintype.card_fin k) hk, Finset.Ico_self,
    Finset.sum_empty, sub_zero]

end

private def permMatrix (F : Type*) [Field F] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j ↦ if i = π j then 1 else 0

private lemma permMatrix_mul_inv (F : Type*) [Field F] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permMatrix F π * permMatrix F π⁻¹ = 1 := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π⁻¹ j)]
  · simp
  · intro r _ hr; have hr' : r ≠ π.symm j := hr; simp [hr']
  · intro h; exact absurd (Finset.mem_univ (π⁻¹ j)) h

private def glPermMatrix (F : Type*) [Field F] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix.GeneralLinearGroup (Fin k) F where
  val := permMatrix F π; inv := permMatrix F π⁻¹
  val_inv := permMatrix_mul_inv F π; inv_val := by simpa using permMatrix_mul_inv F π⁻¹

private def extendPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun j := if hj : (j : ℕ) < k then (π ⟨j, hj⟩).castSucc else Fin.last k
  invFun j := if hj : (j : ℕ) < k then (π⁻¹ ⟨j, hj⟩).castSucc else Fin.last k
  left_inv j := by rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl <;> simp
  right_inv j := by rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl <;> simp

private lemma glPermMatrix_mulVec_single (F : Type*) [Field F] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (i : Fin k) :
    (glPermMatrix F π : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      Pi.single (π i) (1 : F) := by
  ext r; simp only [glPermMatrix, permMatrix, Matrix.mulVec_apply, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma glPermMatrix_mulVec_const (F : Type*) [Field F] (k : ℕ)
    (π : Equiv.Perm (Fin k)) :
    (glPermMatrix F π : Matrix (Fin k) (Fin k) F) *ᵥ (fun _ : Fin k ↦ (1 : F)) =
      fun _ : Fin k ↦ (1 : F) := by
  ext r; simp only [glPermMatrix, permMatrix, Matrix.mulVec_apply, dotProduct, mul_one]
  rw [Finset.sum_eq_single (π⁻¹ r)]
  · simp
  · intro j _ hj
    have hne : r ≠ π j := fun h ↦ hj (by rw [h, Equiv.Perm.inv_def, π.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (π⁻¹ r)) h

section
variable {F : Type*} [Field F]

/-- Every permutation of `[k]` is induced by an information-preserving automorphism of
`G = (I_k | 1)`, so `Π(G) = S_k`. -/
theorem inducedInfoPermGroup_singleParityGeneratorMatrix (k : ℕ) :
    inducedInfoPermGroup (singleParityGeneratorMatrix F k) = ⊤ := by
  rw [eq_top_iff]; intro π _
  let x : InfoAut (singleParityGeneratorMatrix F k) :=
    { toGL := glPermMatrix F π, perm := extendPerm π
      col_equiv := fun j ↦ ⟨1, by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl
        · have hext : extendPerm π r.castSucc = (π r).castSucc := by simp [extendPerm, r.isLt]
          rw [hext, col_singleParity_castSucc, col_singleParity_castSucc, Units.val_one, one_smul]
          exact glPermMatrix_mulVec_single F π r
        · have hext : extendPerm π (Fin.last k) = Fin.last k := by simp [extendPerm]
          rw [hext, col_singleParity_last, Units.val_one, one_smul]
          exact glPermMatrix_mulVec_const F k π⟩
      basis_equiv := ⟨π, fun i ↦ ⟨1, by
        rw [Units.val_one, one_smul]; exact glPermMatrix_mulVec_single F π i⟩⟩ }
  refine ⟨x, (InfoAut.infoPerm_eq_iff x π).mpr fun i ↦ ⟨1, ?_⟩⟩
  rw [Units.val_one, one_smul]; exact glPermMatrix_mulVec_single F π i

/-- `Π(I_k | 1)` acts transitively on `m`-subsets of `[k]` for every `m`. -/
instance instIsPretransitiveInducedInfoPermGroupSingleParityGeneratorMatrix (k m : ℕ) :
    MulAction.IsPretransitive (inducedInfoPermGroup (singleParityGeneratorMatrix F k))
      {I : Finset (Fin k) // I.card = m} := by
  classical
  refine ⟨fun x y ↦ ?_⟩
  let e₁ : x.1 ≃ y.1 := Fintype.equivOfCardEq (by simp [x.2, y.2])
  let e₂ : {a : Fin k // a ∉ x.1} ≃ {b : Fin k // b ∉ y.1} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, x.2, y.2])
  let π : Equiv.Perm (Fin k) :=
    { toFun := fun a ↦ if ha : a ∈ x.1 then (e₁ ⟨a, ha⟩).1 else (e₂ ⟨a, ha⟩).1
      invFun := fun b ↦ if hb : b ∈ y.1 then (e₁.symm ⟨b, hb⟩).1 else (e₂.symm ⟨b, hb⟩).1
      left_inv := fun a ↦ by
        by_cases ha : a ∈ x.1
        · simp [ha, (e₁ ⟨a, ha⟩).2]
        · simp [ha, (e₂ ⟨a, ha⟩).2]
      right_inv := fun b ↦ by
        by_cases hb : b ∈ y.1
        · simp [hb, (e₁.symm ⟨b, hb⟩).2]
        · simp [hb, (e₂.symm ⟨b, hb⟩).2] }
  have hπ : π ∈ inducedInfoPermGroup (singleParityGeneratorMatrix F k) := by
    rw [inducedInfoPermGroup_singleParityGeneratorMatrix]; exact Subgroup.mem_top π
  refine ⟨⟨π, hπ⟩, Subtype.ext ?_⟩
  ext b; simp only [smul_val_infoPermSubset, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; dsimp only [π, Equiv.coe_fn_mk]
    rw [dite_eq_left ha]; exact (e₁ ⟨a, ha⟩).2
  · intro hb; refine ⟨(e₁.symm ⟨b, hb⟩).1, (e₁.symm ⟨b, hb⟩).2, ?_⟩
    dsimp only [π, Equiv.coe_fn_mk]; rw [dite_eq_left (e₁.symm ⟨b, hb⟩).2]; simp

end

end ElementaryExamples

end Papers.arxiv_2608_20152
