module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13090.Classification

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairwise Inequivalence and Faithfulness Analysis of Complex Homogeneous 2-Local Representations

This module completes the classification of Section 4 of Keshari, Mayassi, Prabhakar, and Nasser
(`arXiv:2605.13090`) by proving pairwise inequivalence of the eight representation families
$\zeta_1, \dots, \zeta_8$ (completing Theorem 4.1, lines 1072–1104) and establishing Theorem 4.2
(lines 1108–1138) on the unfaithfulness of $\zeta_1, \dots, \zeta_7$ and of $\zeta_8$ when
$a \in \{-1, 0, 1\}$.

## Main declarations

* `Papers.arxiv_2605_13090.RepFamilyMem`,
  `Papers.arxiv_2605_13090.pairwise_inequivalent_families`: pairwise inequivalence of the eight
  families $\zeta_1, \dots, \zeta_8$ for all $k \ge 1$ and $n \ge 3$.
* `Papers.arxiv_2605_13090.twinGen_zero_ne_one`,
  `Papers.arxiv_2605_13090.twinGen_zero_mul_twinGen_one_sq_ne_one`,
  `Papers.arxiv_2605_13090.twinGen_zero_mul_virtualGen_one_pow_four_ne_one`,
  `Papers.arxiv_2605_13090.twinGen_one_mul_virtualGen_zero_pow_four_ne_one`,
  `Papers.arxiv_2605_13090.twinGen_zero_mul_virtualGen_one_pow_three_ne_one`: nontriviality in
  $M_kVT_n$ of the explicit kernel words used in the proof of Theorem 4.2.
* `Papers.arxiv_2605_13090.unfaithful_zeta1`..`Papers.arxiv_2605_13090.unfaithful_zeta7`,
  `Papers.arxiv_2605_13090.unfaithful_zeta8_of_mem`,
  `Papers.arxiv_2605_13090.theorem_4_2`,
  `Papers.arxiv_2605_13090.unfaithful_of_isHomogeneousTwoLocalRep`: unfaithfulness of
  $\zeta_1, \dots, \zeta_7$ and of $\zeta_8$ for $a \in \{-1, 0, 1\}$.

## Source correspondence

* `main.tex` (`arXiv:2605.13090`, Section 4):
  - Pairwise inequivalence in Theorem 4.1 (lines 1072–1104): `pairwise_inequivalent_families`.
  - Theorem 4.2 (lines 1108–1138): `unfaithful_zeta1`..`unfaithful_zeta7`,
    `unfaithful_zeta8_of_mem`, `theorem_4_2`.

## Formalization Notes

None in Theorem 4.1 or Theorem 4.2.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_13090

open MultiVirtualTwinGroup

/-! ### Top-left 3×3 block helpers for trace invariants and kernel words -/

section ThreeByThreeHelpers

private def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then a00 else if (j : ℕ) = 1 then a01 else a02
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then a10 else if (j : ℕ) = 1 then a11 else a12
    else
      if (j : ℕ) = 0 then a20 else if (j : ℕ) = 1 then a21 else a22

@[simp] private lemma mat3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := by rfl
@[simp] private lemma mat3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := by rfl
@[simp] private lemma mat3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := by rfl
@[simp] private lemma mat3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := by rfl
@[simp] private lemma mat3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := by rfl
@[simp] private lemma mat3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := by rfl
@[simp] private lemma mat3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := by rfl
@[simp] private lemma mat3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := by rfl
@[simp] private lemma mat3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := by rfl

private def blockThreeZero (n : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s : Fin n ↦
    if hr : (r : ℕ) < 3 then
      if hs : (s : ℕ) < 3 then A ⟨r, hr⟩ ⟨s, hs⟩ else 0
    else if r = s then 1 else 0

private lemma blockThreeZero_apply_lt {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    {r s : Fin n} (hr : (r : ℕ) < 3) (hs : (s : ℕ) < 3) :
    blockThreeZero n A r s = A ⟨r, hr⟩ ⟨s, hs⟩ := by simp [blockThreeZero, hr, hs]

private lemma blockThreeZero_apply_lt_left {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin 3) (Fin 3) ℂ) {r : Fin n} (hr : (r : ℕ) < 3) (b : Fin 3) :
    blockThreeZero n A r ⟨b, by omega⟩ = A ⟨r, hr⟩ b := by simp [blockThreeZero, hr]

private lemma blockThreeZero_apply_lt_right {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) {s : Fin n} (hs : (s : ℕ) < 3) :
    blockThreeZero n A ⟨a, by omega⟩ s = A a ⟨s, hs⟩ := by simp [blockThreeZero, hs]

private lemma blockThreeZero_apply_in {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    blockThreeZero n A ⟨a, by omega⟩ ⟨b, by omega⟩ = A a b := by simp [blockThreeZero]

private lemma blockThreeZero_apply_of_left_ge {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    {r s : Fin n} (hr : 3 ≤ (r : ℕ)) :
    blockThreeZero n A r s = if r = s then 1 else 0 := by
  have hr' : ¬ (r : ℕ) < 3 := by omega
  simp [blockThreeZero, hr']

private lemma blockThreeZero_apply_of_right_ge {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    {r s : Fin n} (hs : 3 ≤ (s : ℕ)) :
    blockThreeZero n A r s = if r = s then 1 else 0 := by
  have hs' : ¬ (s : ℕ) < 3 := by omega
  by_cases hr : (r : ℕ) < 3
  · have hrs : r ≠ s := fun h ↦ by subst h; omega
    simp [blockThreeZero, hr, hs', hrs]
  · simp [blockThreeZero, hr]

private lemma blockThreeZero_one (n : ℕ) : blockThreeZero n 1 = 1 := by
  ext r s
  by_cases hr : (r : ℕ) < 3 <;> by_cases hs : (s : ℕ) < 3
  · simp [blockThreeZero, hr, hs, Matrix.one_apply, Fin.ext_iff]
  · have hrs : r ≠ s := fun h ↦ by subst h; exact hs hr
    simp [blockThreeZero, hr, hs, Matrix.one_apply, hrs]
  · have hrs : r ≠ s := fun h ↦ by subst h; exact hr hs
    simp [blockThreeZero, hr, Matrix.one_apply, hrs]
  · simp [blockThreeZero, hr, Matrix.one_apply]

private lemma blockThreeZero_mul {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    blockThreeZero n A * blockThreeZero n B = blockThreeZero n (A * B) := by
  let p₀ : Fin n := ⟨((0 : Fin 3) : ℕ), by omega⟩
  let p₁ : Fin n := ⟨((1 : Fin 3) : ℕ), by omega⟩
  let p₂ : Fin n := ⟨((2 : Fin 3) : ℕ), by omega⟩
  have h₀₁ : p₀ ≠ p₁ := by simp only [p₀, p₁]; norm_num
  have h₀₂ : p₀ ≠ p₂ := by simp only [p₀, p₂]; norm_num
  have h₁₂ : p₁ ≠ p₂ := by simp only [p₁, p₂]; norm_num
  ext r s; rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) < 3
  · by_cases hs : (s : ℕ) < 3
    · have hsum : ∑ k : Fin n, blockThreeZero n A r k * blockThreeZero n B k s =
          blockThreeZero n A r p₀ * blockThreeZero n B p₀ s +
          blockThreeZero n A r p₁ * blockThreeZero n B p₁ s +
          blockThreeZero n A r p₂ * blockThreeZero n B p₂ s := by
        rw [← Finset.sum_subset (Finset.subset_univ {p₀, p₁, p₂}) (fun k _ hk ↦ ?_),
          Finset.sum_insert (by simp [h₀₁, h₀₂]), Finset.sum_pair h₁₂, add_assoc]
        have hk3 : 3 ≤ (k : ℕ) := by
          have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (by simp [p₀, Fin.ext_iff, h])
          have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hk (by simp [p₁, Fin.ext_iff, h])
          have hk2 : (k : ℕ) ≠ 2 := fun h ↦ hk (by simp [p₂, Fin.ext_iff, h])
          omega
        have hrk : r ≠ k := fun h ↦ by subst h; omega
        rw [blockThreeZero_apply_of_right_ge A hk3]; simp [hrk]
      rw [hsum]; simp only [p₀, p₁, p₂]
      rw [blockThreeZero_apply_lt_left hn A hr 0, blockThreeZero_apply_lt_right hn B 0 hs,
        blockThreeZero_apply_lt_left hn A hr 1, blockThreeZero_apply_lt_right hn B 1 hs,
        blockThreeZero_apply_lt_left hn A hr 2, blockThreeZero_apply_lt_right hn B 2 hs,
        blockThreeZero_apply_lt (A * B) hr hs, Matrix.mul_apply, Fin.sum_univ_three]
    · have hs3 : 3 ≤ (s : ℕ) := by omega
      rw [blockThreeZero_apply_of_right_ge (A * B) hs3,
        Finset.sum_eq_single s (fun k _ hks ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [blockThreeZero_apply_of_right_ge B hs3, blockThreeZero_apply_of_right_ge A hs3]; simp
      · rw [blockThreeZero_apply_of_right_ge B hs3]; simp [hks]
  · have hr3 : 3 ≤ (r : ℕ) := by omega
    rw [blockThreeZero_apply_of_left_ge (A * B) hr3,
      Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [blockThreeZero_apply_of_left_ge A hr3, blockThreeZero_apply_of_left_ge B hr3]; simp
    · rw [blockThreeZero_apply_of_left_ge A hr3]; simp [hkr.symm]

private lemma blockThreeZero_pow {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (m : ℕ) :
    (blockThreeZero n A) ^ m = blockThreeZero n (A ^ m) := by
  induction m with
  | zero => simp [blockThreeZero_one]
  | succ m ih => rw [pow_succ, pow_succ, ih, blockThreeZero_mul hn]

private lemma blockThreeZero_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (blockThreeZero n) := by
  intro A B hAB; ext a b
  simpa only [blockThreeZero_apply_in hn] using
    congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ⟨a, by omega⟩ ⟨b, by omega⟩) hAB

private lemma trace_blockThreeZero {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (blockThreeZero n A) = A 0 0 + A 1 1 + A 2 2 + ((n - 3 : ℕ) : ℂ) := by
  let p₀ : Fin n := ⟨((0 : Fin 3) : ℕ), by omega⟩
  let p₁ : Fin n := ⟨((1 : Fin 3) : ℕ), by omega⟩
  let p₂ : Fin n := ⟨((2 : Fin 3) : ℕ), by omega⟩
  have h₀₁ : p₀ ≠ p₁ := by simp only [p₀, p₁]; norm_num
  have h₀₂ : p₀ ≠ p₂ := by simp only [p₀, p₂]; norm_num
  have h₁₂ : p₁ ≠ p₂ := by simp only [p₁, p₂]; norm_num
  rw [Matrix.trace]; simp only [Matrix.diag_apply]
  have hp₀ : p₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hp₁ : p₁ ∈ (Finset.univ : Finset (Fin n)).erase p₀ :=
    Finset.mem_erase.mpr ⟨h₀₁.symm, Finset.mem_univ _⟩
  have hp₂ : p₂ ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁ :=
    Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_erase.mpr ⟨h₀₂.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase Finset.univ _ hp₀,
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) _ hp₁,
    ← Finset.add_sum_erase (((Finset.univ : Finset (Fin n)).erase p₀).erase p₁) _ hp₂]
  have hrest : ∑ x ∈ (((Finset.univ : Finset (Fin n)).erase p₀).erase p₁).erase p₂,
      blockThreeZero n A x x = ((n - 3 : ℕ) : ℂ) := by
    have hsum : ∑ x ∈ (((Finset.univ : Finset (Fin n)).erase p₀).erase p₁).erase p₂,
        blockThreeZero n A x x =
        ∑ _x ∈ (((Finset.univ : Finset (Fin n)).erase p₀).erase p₁).erase p₂, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hx
      have hx3 : 3 ≤ (x : ℕ) := by
        have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx.2.2.1 (Fin.ext h)
        have hx1 : (x : ℕ) ≠ 1 := fun h ↦ hx.2.1 (Fin.ext h)
        have hx2 : (x : ℕ) ≠ 2 := fun h ↦ hx.1 (Fin.ext h)
        omega
      simp [blockThreeZero_apply_of_left_ge A hx3]
    have hsub : n - 1 - 1 - 1 = n - 3 := by omega
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hp₂, Finset.card_erase_of_mem hp₁, Finset.card_erase_of_mem hp₀,
      Finset.card_fin, hsub]
  dsimp only [p₀, p₁, p₂]
  rw [hrest, blockThreeZero_apply_in hn A 0 0, blockThreeZero_apply_in hn A 1 1,
    blockThreeZero_apply_in hn A 2 2, ← add_assoc, ← add_assoc]

private def embedTwoZero (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  mat3 (M 0 0) (M 0 1) 0 (M 1 0) (M 1 1) 0 0 0 1

private def embedTwoOne (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  mat3 1 0 0 0 (M 0 0) (M 0 1) 0 (M 1 0) (M 1 1)

private lemma blockTwo_zero_apply_lt {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    Matrix.blockTwo n ⟨0, by omega⟩ M ⟨a, by omega⟩ ⟨b, by omega⟩ = embedTwoZero M a b := by
  fin_cases a <;> fin_cases b
  · exact Matrix.blockTwo_apply_self ⟨0, by omega⟩ M
  · exact Matrix.blockTwo_apply_self_succ ⟨0, by omega⟩ M
  · rw [Matrix.blockTwo_apply_of_right_ne ⟨0, by omega⟩ M (by simp)]; simp [embedTwoZero]
  · exact Matrix.blockTwo_apply_succ_self ⟨0, by omega⟩ M
  · exact Matrix.blockTwo_apply_succ ⟨0, by omega⟩ M
  · rw [Matrix.blockTwo_apply_of_right_ne ⟨0, by omega⟩ M (by simp)]; simp [embedTwoZero]
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨0, by omega⟩ M (by simp)]; simp [embedTwoZero]
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨0, by omega⟩ M (by simp)]; simp [embedTwoZero]
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨0, by omega⟩ M (by simp)]; simp [embedTwoZero]

private lemma blockTwo_one_apply_lt {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    Matrix.blockTwo n ⟨1, by omega⟩ M ⟨a, by omega⟩ ⟨b, by omega⟩ = embedTwoOne M a b := by
  fin_cases a <;> fin_cases b
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨1, by omega⟩ M (by simp)]; simp [embedTwoOne]
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨1, by omega⟩ M (by simp)]; simp [embedTwoOne]
  · rw [Matrix.blockTwo_apply_of_left_ne ⟨1, by omega⟩ M (by simp)]; simp [embedTwoOne]
  · rw [Matrix.blockTwo_apply_of_right_ne ⟨1, by omega⟩ M (by simp)]; simp [embedTwoOne]
  · exact Matrix.blockTwo_apply_self ⟨1, by omega⟩ M
  · exact Matrix.blockTwo_apply_self_succ ⟨1, by omega⟩ M
  · rw [Matrix.blockTwo_apply_of_right_ne ⟨1, by omega⟩ M (by simp)]; simp [embedTwoOne]
  · exact Matrix.blockTwo_apply_succ_self ⟨1, by omega⟩ M
  · exact Matrix.blockTwo_apply_succ ⟨1, by omega⟩ M

private lemma blockTwo_zero_eq_blockThreeZero {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.blockTwo n ⟨0, by omega⟩ M = blockThreeZero n (embedTwoZero M) := by
  ext r s
  by_cases hr : (r : ℕ) < 3
  · by_cases hs : (s : ℕ) < 3
    · have hr' : r = ⟨((⟨r, hr⟩ : Fin 3) : ℕ), by omega⟩ := Fin.ext rfl
      have hs' : s = ⟨((⟨s, hs⟩ : Fin 3) : ℕ), by omega⟩ := Fin.ext rfl
      rw [blockThreeZero_apply_lt (embedTwoZero M) hr hs]
      conv_lhs => rw [hr', hs']
      exact blockTwo_zero_apply_lt hn M ⟨r, hr⟩ ⟨s, hs⟩
    · have hs' : (s : ℕ) ≠ 0 ∧ (s : ℕ) ≠ 1 := ⟨by omega, by omega⟩
      rw [Matrix.blockTwo_apply_of_right_ne ⟨0, by omega⟩ M hs',
        blockThreeZero_apply_of_right_ge _ (by omega)]
  · have hr' : (r : ℕ) ≠ 0 ∧ (r : ℕ) ≠ 1 := ⟨by omega, by omega⟩
    rw [Matrix.blockTwo_apply_of_left_ne ⟨0, by omega⟩ M hr',
      blockThreeZero_apply_of_left_ge _ (by omega)]

private lemma blockTwo_one_eq_blockThreeZero {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.blockTwo n ⟨1, by omega⟩ M = blockThreeZero n (embedTwoOne M) := by
  ext r s
  by_cases hr : (r : ℕ) < 3
  · by_cases hs : (s : ℕ) < 3
    · have hr' : r = ⟨((⟨r, hr⟩ : Fin 3) : ℕ), by omega⟩ := Fin.ext rfl
      have hs' : s = ⟨((⟨s, hs⟩ : Fin 3) : ℕ), by omega⟩ := Fin.ext rfl
      rw [blockThreeZero_apply_lt (embedTwoOne M) hr hs]
      conv_lhs => rw [hr', hs']
      exact blockTwo_one_apply_lt hn M ⟨r, hr⟩ ⟨s, hs⟩
    · have hs' : (s : ℕ) ≠ 1 ∧ (s : ℕ) ≠ 2 := ⟨by omega, by omega⟩
      rw [Matrix.blockTwo_apply_of_right_ne ⟨1, by omega⟩ M hs',
        blockThreeZero_apply_of_right_ge _ (by omega)]
  · have hr' : (r : ℕ) ≠ 1 ∧ (r : ℕ) ≠ 2 := ⟨by omega, by omega⟩
    rw [Matrix.blockTwo_apply_of_left_ne ⟨1, by omega⟩ M hr',
      blockThreeZero_apply_of_left_ge _ (by omega)]

end ThreeByThreeHelpers

/-! ### Pairwise inequivalence of the eight representation families -/

section PairwiseInequivalence

private noncomputable def traceSig (k n : ℕ) (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ℂ × ℂ × ℂ × ℂ × ℂ :=
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩; let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let α₀ : Fin k := ⟨0, hk⟩
  (Matrix.trace (ζ (virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ),
   Matrix.trace (ζ (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ),
   Matrix.trace (ζ (twinGen i₀ * virtualGen α₀ i₁) : Matrix (Fin n) (Fin n) ℂ),
   Matrix.trace (ζ (twinGen i₀ * virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ),
   Matrix.trace (ζ ((twinGen i₀ * virtualGen α₀ i₀ * virtualGen α₀ i₁) ^ 2) :
     Matrix (Fin n) (Fin n) ℂ))

private lemma traceSig_eq_of_repEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ₁ ζ₂) : traceSig k n hk hn ζ₁ = traceSig k n hk hn ζ₂ := by
  simp only [traceSig, Prod.mk.injEq]
  exact ⟨trace_eq_of_repEquiv h _, trace_eq_of_repEquiv h _, trace_eq_of_repEquiv h _,
    trace_eq_of_repEquiv h _, trace_eq_of_repEquiv h _⟩

private lemma traceSig_mkSwap {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ) :
    let u : ℂ := (y ⟨0, hk⟩ : ℂ); let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (mkSwapTwoLocal k n S hS y) =
      (1 + m, S 0 0 + S 1 1 + 1 + m, S 0 0 + m,
       S 0 1 * u + S 1 0 * u⁻¹ + 1 + m, (S 0 1 * u) ^ 2 + 2 * S 1 0 * u⁻¹ + m) := by
  intro u m; let α₀ : Fin k := ⟨0, hk⟩
  let s00 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let s01 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let s10 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let s11 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  let A : Matrix (Fin 3) (Fin 3) ℂ := mat3 s00 s01 0 s10 s11 0 0 0 1
  let U₀ : Matrix (Fin 3) (Fin 3) ℂ := mat3 0 u⁻¹ 0 u 0 0 0 0 1
  let U₁ : Matrix (Fin 3) (Fin 3) ℂ := mat3 1 0 0 0 0 u⁻¹ 0 u 0
  have hS0 : (mkSwapTwoLocal k n S hS y (twinGen ⟨0, by omega⟩) :
      Matrix (Fin n) (Fin n) ℂ) = blockThreeZero n A := by
    simp [blockTwo_zero_eq_blockThreeZero hn, embedTwoZero, A, s00, s01, s10, s11]
  have hV0 : (mkSwapTwoLocal k n S hS y (virtualGen α₀ ⟨0, by omega⟩) :
      Matrix (Fin n) (Fin n) ℂ) = blockThreeZero n U₀ := by
    simp [blockTwo_zero_eq_blockThreeZero hn, embedTwoZero, U₀, u, α₀]
  have hV1 : (mkSwapTwoLocal k n S hS y (virtualGen α₀ ⟨1, by omega⟩) :
      Matrix (Fin n) (Fin n) ℂ) = blockThreeZero n U₁ := by
    simp [blockTwo_one_eq_blockThreeZero hn, embedTwoOne, U₁, u, α₀]
  have hAU1 : A * U₁ = mat3 s00 0 (s01 * u⁻¹) s10 0 (s11 * u⁻¹) 0 u 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, U₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hAU0 : A * U₀ = mat3 (s01 * u) (s00 * u⁻¹) 0 (s11 * u) (s10 * u⁻¹) 0 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, U₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hu : u ≠ 0 := (y α₀).ne_zero
  have hAU01_sq : (A * U₀ * U₁) ^ 2 =
      mat3 ((s01 * u) ^ 2) (s00 * u⁻¹) (s01 * s00 * u⁻¹)
        (s11 * s01 * u ^ 2) (s10 * u⁻¹) (s11 * s00 * u⁻¹)
        (s11 * u ^ 2) 0 (s10 * u⁻¹) := by
    have h1 : A * U₀ * U₁ =
        mat3 (s01 * u) 0 (s00 * (u⁻¹ * u⁻¹)) (s11 * u) 0 (s10 * (u⁻¹ * u⁻¹)) 0 u 0 := by
      rw [hAU0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, Matrix.mul_apply, Fin.sum_univ_three, mul_assoc]
    rw [sq, h1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
  have hW3 : (mkSwapTwoLocal k n S hS y (twinGen ⟨0, by omega⟩ * virtualGen α₀ ⟨1, by omega⟩) :
      Matrix (Fin n) (Fin n) ℂ) = blockThreeZero n (A * U₁) := by
    rw [map_mul, Units.val_mul, hS0, hV1, blockThreeZero_mul hn]
  have hW4 : (mkSwapTwoLocal k n S hS y (twinGen ⟨0, by omega⟩ * virtualGen α₀ ⟨0, by omega⟩) :
      Matrix (Fin n) (Fin n) ℂ) = blockThreeZero n (A * U₀) := by
    rw [map_mul, Units.val_mul, hS0, hV0, blockThreeZero_mul hn]
  have hW5 : (mkSwapTwoLocal k n S hS y ((twinGen ⟨0, by omega⟩ * virtualGen α₀ ⟨0, by omega⟩ *
      virtualGen α₀ ⟨1, by omega⟩) ^ 2) : Matrix (Fin n) (Fin n) ℂ) =
      blockThreeZero n ((A * U₀ * U₁) ^ 2) := by
    rw [map_pow, map_mul, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mul,
      hS0, hV0, hV1, blockThreeZero_mul hn, blockThreeZero_mul hn, blockThreeZero_pow hn]
  have htr1 : U₀ 0 0 + U₀ 1 1 + U₀ 2 2 = 1 := by simp [U₀]
  have htr2 : A 0 0 + A 1 1 + A 2 2 = s00 + s11 + 1 := by simp [A, s00, s11]
  have htr3 : (A * U₁) 0 0 + (A * U₁) 1 1 + (A * U₁) 2 2 = s00 := by rw [hAU1]; simp [s00]
  have htr4 : (A * U₀) 0 0 + (A * U₀) 1 1 + (A * U₀) 2 2 = s01 * u + s10 * u⁻¹ + 1 := by
    rw [hAU0]; simp [s01, s10]
  have htr5 : ((A * U₀ * U₁) ^ 2) 0 0 + ((A * U₀ * U₁) ^ 2) 1 1 + ((A * U₀ * U₁) ^ 2) 2 2 =
      (s01 * u) ^ 2 + 2 * s10 * u⁻¹ := by rw [hAU01_sq]; simp [s01, s10]; ring
  simp only [traceSig]
  rw [hV0, hS0, hW3, hW4, hW5, trace_blockThreeZero hn, trace_blockThreeZero hn,
    trace_blockThreeZero hn, trace_blockThreeZero hn, trace_blockThreeZero hn,
    htr1, htr2, htr3, htr4, htr5]

private lemma traceSig_zeta1 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta1 k n) = (3 + m, 3 + m, 3 + m, 3 + m, 3 + m) := by
  intro m
  have hone : ((1 : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      blockThreeZero n 1 := (blockThreeZero_one n).symm
  simp only [traceSig, zeta1_apply, hone, trace_blockThreeZero hn, Matrix.one_apply_eq]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta2 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ) :
    let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta2 k n y) = (1 + m, 3 + m, 1 + m, 1 + m, m) := by
  intro m; rw [zeta2_def, traceSig_mkSwap]
  simp only [Units.val_one, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta3 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ) :
    let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta3 k n y) = (1 + m, 1 + m, 1 + m, 1 + m, m) := by
  intro m; rw [zeta3_def, traceSig_mkSwap]
  simp only [coe_twinMat3, mat2_00, mat2_01, mat2_10, mat2_11, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta4 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ) :
    let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta4 k n y) = (1 + m, 1 + m, -1 + m, 1 + m, m) := by
  intro m; rw [zeta4_def, traceSig_mkSwap]
  simp only [coe_twinMat4, mat2_00, mat2_01, mat2_10, mat2_11, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta5 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ) :
    let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta5 k n y) = (1 + m, -1 + m, -1 + m, 1 + m, m) := by
  intro m; rw [zeta5_def, traceSig_mkSwap]
  simp only [coe_twinMat5, mat2_00, mat2_01, mat2_10, mat2_11, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta6 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (z : ℂˣ) (y : Fin k → ℂˣ) :
    let u : ℂ := (y ⟨0, hk⟩ : ℂ); let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta6 k n z y) =
      (1 + m, 1 + m, 1 + m, (z : ℂ) * u + 1 + m, ((z : ℂ) * u) ^ 2 + m) := by
  intro u m; rw [zeta6_def, traceSig_mkSwap]
  simp only [coe_twinMat6, mat2_00, mat2_01, mat2_10, mat2_11, u, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta7 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (z : ℂˣ) (y : Fin k → ℂˣ) :
    let u : ℂ := (y ⟨0, hk⟩ : ℂ); let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta7 k n z y) =
      (1 + m, 1 + m, -1 + m, (z : ℂ) * u + 1 + m, ((z : ℂ) * u) ^ 2 + m) := by
  intro u m; rw [zeta7_def, traceSig_mkSwap]
  simp only [coe_twinMat7, mat2_00, mat2_01, mat2_10, mat2_11, u, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (by ring))))

private lemma traceSig_zeta8 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) :
    let u : ℂ := (y ⟨0, hk⟩ : ℂ); let m : ℂ := ((n - 3 : ℕ) : ℂ)
    traceSig k n hk hn (zeta8 k n a b y) =
      (1 + m, 1 + m, -a + m, (-(a ^ 2 - 1) / (b : ℂ)) * u + (b : ℂ) * u⁻¹ + 1 + m,
       ((-(a ^ 2 - 1) / (b : ℂ)) * u) ^ 2 + 2 * (b : ℂ) * u⁻¹ + m) := by
  intro u m; rw [zeta8_def, traceSig_mkSwap]
  simp only [coe_twinMat8, mat2_00, mat2_01, mat2_10, mat2_11, u, m]
  exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl (by ring))))

private lemma unit_mul_ne_zero (z u : ℂˣ) : (z : ℂ) * (u : ℂ) ≠ 0 :=
  mul_ne_zero z.ne_zero u.ne_zero

private lemma unit_div_ne_zero (b u : ℂˣ) : (b : ℂ) * (u : ℂ)⁻¹ ≠ 0 :=
  mul_ne_zero b.ne_zero (inv_ne_zero u.ne_zero)

private lemma mulVec_intertwine_of_repEquiv {k n : ℕ}
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (P : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hP : ∀ g : MultiVirtualTwinGroup k n, P⁻¹ * ζ₁ g * P = ζ₂ g)
    (g : MultiVirtualTwinGroup k n) (v : Fin n → ℂ) :
    (ζ₁ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((P : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) =
      (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((ζ₂ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) := by
  have hg : ζ₁ g * P = P * ζ₂ g := by
    calc ζ₁ g * P = P * (P⁻¹ * ζ₁ g * P) := by group
      _ = P * ζ₂ g := by rw [hP g]
  have hmat : (ζ₁ g : Matrix (Fin n) (Fin n) ℂ) * (P : Matrix (Fin n) (Fin n) ℂ) =
      (P : Matrix (Fin n) (Fin n) ℂ) * (ζ₂ g : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [Units.val_mul] using
      congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℂ ↦
        (X : Matrix (Fin n) (Fin n) ℂ)) hg
  rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]

private lemma gl_mulVec_ne_zero {n : ℕ} (P : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {v : Fin n → ℂ} (hv : v ≠ 0) : (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ≠ 0 := by
  intro hw; apply hv
  calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
          ((P : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = 0 := by rw [hw, Matrix.mulVec_zero]

private lemma not_repEquiv_zeta6_zeta8_of_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (z : ℂˣ) (y : Fin k → ℂˣ) (b : ℂˣ) (y' : Fin k → ℂˣ)
    (hb : (b : ℂ) = 2 * (y' ⟨0, hk⟩ : ℂ)) :
    ¬ RepEquiv (zeta6 k n z y) (zeta8 k n (-1) b y') := by
  rw [repEquiv_def]
  rintro ⟨P, hP⟩
  let α₀ : Fin k := ⟨0, hk⟩; let u : ℂ := (y' α₀ : ℂ)
  let v : Fin n → ℂ := fun r ↦ u ^ (r : ℕ)
  let w : Fin n → ℂ := (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ v
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have h0 := congrFun hv0 ⟨0, by omega⟩; simp [v] at h0
  have hw_ne : w ≠ 0 := gl_mulVec_ne_zero P hv_ne
  have hs_fix : ∀ i : Fin (n - 1),
      (zeta6 k n z y (twinGen i) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = w := by
    intro i; rw [mulVec_intertwine_of_repEquiv P hP (twinGen i) v]; congr 1; ext r
    rw [zeta8_twinGen, Matrix.GeneralLinearGroup.coe_blockTwo, mulVec_blockTwo_apply]
    split_ifs with hr0 hr1
    · simp [v, hr0]
    · have hb' : (b : ℂ) = 2 * u := hb
      simp only [coe_twinMat8, mat2_10, mat2_11, v, hr1, hb', pow_succ]; ring
    · rfl
  have hr_fix :
      (zeta6 k n z y (virtualGen α₀ ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = w := by
    rw [mulVec_intertwine_of_repEquiv P hP (virtualGen α₀ ⟨0, by omega⟩) v]; congr 1; ext r
    rw [zeta8_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo, mulVec_blockTwo_apply]
    have hu : u ≠ 0 := (y' α₀).ne_zero
    split_ifs with hr0 hr1
    · simp [v, hr0, u, hu]
    · simp [v, hr1, u]
    · rfl
  have hw_succ : ∀ i : Fin (n - 1), w ⟨(i : ℕ) + 1, by omega⟩ = 0 := by
    intro i; have hi := congrFun (hs_fix i) ⟨i, by omega⟩
    rw [zeta6_twinGen, Matrix.GeneralLinearGroup.coe_blockTwo, mulVec_blockTwo_apply] at hi
    simp only [coe_twinMat6, mat2_00, mat2_01, ↓reduceIte, one_mul, add_eq_left] at hi
    exact (mul_eq_zero.mp hi).resolve_left z.ne_zero
  have hw_one : w ⟨1, by omega⟩ = 0 := hw_succ ⟨0, by omega⟩
  have hw_zero : w ⟨0, by omega⟩ = 0 := by
    have h0 := congrFun hr_fix ⟨1, by omega⟩
    rw [zeta6_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo, mulVec_blockTwo_apply] at h0
    simp only [coe_virtualSwapTwo, mat2_10, mat2_11,
      one_ne_zero, ↓reduceIte, zero_mul, add_zero, hw_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (y α₀).ne_zero
  apply hw_ne; ext r
  rcases Nat.eq_zero_or_pos (r : ℕ) with hr | hr
  · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr; rw [hr', hw_zero]; rfl
  · have hr1_lt : (r - 1 : ℕ) + 1 < n := by omega
    have hr' : r = ⟨(r - 1 : ℕ) + 1, hr1_lt⟩ := Fin.ext (by simp; omega)
    rw [hr', hw_succ ⟨r - 1, by omega⟩]; rfl

private lemma not_repEquiv_zeta7_zeta8_of_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (z : ℂˣ) (y : Fin k → ℂˣ) (b : ℂˣ) (y' : Fin k → ℂˣ)
    (hb : (b : ℂ) = 2 * (y' ⟨0, hk⟩ : ℂ)) :
    ¬ RepEquiv (zeta7 k n z y) (zeta8 k n 1 b y') := by
  rw [repEquiv_def]
  rintro ⟨P, hP⟩
  let α₀ : Fin k := ⟨0, hk⟩; let u : ℂ := (y' α₀ : ℂ)
  let i₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
  let r₀ : Fin n := ⟨n - 2, by omega⟩; let r₁ : Fin n := ⟨n - 1, by omega⟩
  have hr₀₁ : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]; omega
  have hr1_lt : (i₀ : ℕ) + 1 < n := by simp [i₀]; omega
  have hr₀_eq : (⟨(i₀ : ℕ), by omega⟩ : Fin n) = r₀ := rfl
  have hr₁_eq : (⟨(i₀ : ℕ) + 1, hr1_lt⟩ : Fin n) = r₁ := Fin.ext (by simp [i₀, r₁]; omega)
  let v : Fin n → ℂ := (-2 : ℂ) • Pi.single r₀ 1 + (2 * u) • Pi.single r₁ 1
  let w : Fin n → ℂ := (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ v
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have h0 := congrFun hv0 r₀; simp [v, hr₀₁] at h0
  have hw_ne : w ≠ 0 := gl_mulVec_ne_zero P hv_ne
  have hs8 : (zeta8 k n 1 b y' (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single r₀ 1 -
      Pi.single r₀ 1 = v := by
    rw [zeta8_twinGen, Matrix.GeneralLinearGroup.coe_blockTwo]
    have hmul := Matrix.mulVec_blockTwo_single_self i₀ (twinMat8 1 b : Matrix (Fin 2) (Fin 2) ℂ)
      (by omega) hr1_lt
    rw [hr₀_eq, hr₁_eq] at hmul; rw [hmul]; ext r
    have hb' : (b : ℂ) = 2 * u := hb; simp [v, hb']; ring
  have hw_eq : ∃ c : ℂ, w = c • Pi.single r₀ 1 := by
    let x : Fin n → ℂ := (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single r₀ 1
    have hxw : w = (zeta7 k n z y (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x - x := by
      calc w = (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ
            ((zeta8 k n 1 b y' (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single r₀ 1 -
              Pi.single r₀ 1) := by rw [hs8]
        _ = (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ
              ((zeta8 k n 1 b y' (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single r₀ 1) -
            x := Matrix.mulVec_sub _ _ _
        _ = (zeta7 k n z y (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x - x := by
            rw [← mulVec_intertwine_of_repEquiv P hP (twinGen i₀) (Pi.single r₀ 1)]
    refine ⟨-2 * x r₀ + (z : ℂ) * x r₁, ?_⟩
    rw [hxw]; ext r
    rw [Pi.sub_apply, zeta7_twinGen, Matrix.GeneralLinearGroup.coe_blockTwo,
      mulVec_blockTwo_apply, hr₀_eq, hr₁_eq]
    split_ifs with h0 h1
    · have hr' : r = r₀ := Fin.ext h0; subst hr'; simp; ring
    · have hr' : r = r₁ := Fin.ext (by simp [r₁, i₀] at h1 ⊢; omega)
      subst hr'; simp [hr₀₁.symm]
    · have hne0 : r ≠ r₀ := fun h ↦ h0 (congrArg Fin.val h); simp [hne0]
  obtain ⟨c, hc⟩ := hw_eq
  have hr8 : (zeta8 k n 1 b y' (virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = -v := by
    rw [zeta8_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hmul0 := Matrix.mulVec_blockTwo_single_self i₀
      (virtualSwapTwo (y' α₀) : Matrix (Fin 2) (Fin 2) ℂ) (by omega) hr1_lt
    have hmul1 := Matrix.mulVec_blockTwo_single_succ i₀
      (virtualSwapTwo (y' α₀) : Matrix (Fin 2) (Fin 2) ℂ) (by omega) hr1_lt
    rw [hr₀_eq, hr₁_eq] at hmul0 hmul1; rw [hmul0, hmul1]
    have hu : u ≠ 0 := (y' α₀).ne_zero; ext r
    simp only [coe_virtualSwapTwo, mat2_00, mat2_01, mat2_10, mat2_11,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, v, u]
    field_simp; ring
  have hr7 : (zeta7 k n z y (virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = -w := by
    calc (zeta7 k n z y (virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w
        = (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ
            ((zeta8 k n 1 b y' (virtualGen α₀ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) :=
          mulVec_intertwine_of_repEquiv P hP (virtualGen α₀ i₀) v
      _ = (P : Matrix (Fin n) (Fin n) ℂ) *ᵥ (-v) := by rw [hr8]
      _ = -w := Matrix.mulVec_neg _ _
  have h1 := congrFun hr7 r₁
  rw [hc, zeta7_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo,
    Matrix.mulVec_smul, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
    Matrix.mulVec_blockTwo_single_self i₀ _ (by omega) hr1_lt, hr₁_eq] at h1
  simp only [coe_virtualSwapTwo, mat2_00, mat2_10,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, Pi.single_eq_same, mul_one,
    Pi.single_eq_of_ne hr₀₁.symm, mul_zero, neg_zero] at h1
  have hc0 : c = 0 := (mul_eq_zero.mp h1).resolve_right (y α₀).ne_zero
  apply hw_ne; rw [hc, hc0, zero_smul]

/-- Membership predicate indexing the eight families `zeta1`..`zeta8` by `Fin 8`. -/
def RepFamilyMem (k n : ℕ) (i : Fin 8)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  match i with
  | 0 => ζ = zeta1 k n
  | 1 => ∃ y : Fin k → ℂˣ, ζ = zeta2 k n y
  | 2 => ∃ y : Fin k → ℂˣ, ζ = zeta3 k n y
  | 3 => ∃ y : Fin k → ℂˣ, ζ = zeta4 k n y
  | 4 => ∃ y : Fin k → ℂˣ, ζ = zeta5 k n y
  | 5 => ∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta6 k n z y
  | 6 => ∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta7 k n z y
  | 7 => ∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta8 k n a b y

/-- Definitional expansion of `RepFamilyMem`. -/
theorem repFamilyMem_def (k n : ℕ) (i : Fin 8)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    RepFamilyMem k n i ζ = match i with
      | 0 => ζ = zeta1 k n
      | 1 => ∃ y : Fin k → ℂˣ, ζ = zeta2 k n y
      | 2 => ∃ y : Fin k → ℂˣ, ζ = zeta3 k n y
      | 3 => ∃ y : Fin k → ℂˣ, ζ = zeta4 k n y
      | 4 => ∃ y : Fin k → ℂˣ, ζ = zeta5 k n y
      | 5 => ∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta6 k n z y
      | 6 => ∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta7 k n z y
      | 7 => ∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta8 k n a b y := by rfl

private lemma not_repEquiv_zeta1_of {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : (traceSig k n hk hn ζ).1 = 1 + ((n - 3 : ℕ) : ℂ)) : ¬ RepEquiv (zeta1 k n) ζ := by
  intro heq
  have h1 := congrArg Prod.fst (traceSig_eq_of_repEquiv hk hn heq)
  rw [traceSig_zeta1, h] at h1
  have h31 : (3 : ℂ) = 1 := (add_left_inj _).mp h1; norm_num at h31

private lemma not_repEquiv_zeta2_of {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    {c : ℂ} (h : (traceSig k n hk hn ζ).2.1 = c + ((n - 3 : ℕ) : ℂ)) (hc : (3 : ℂ) ≠ c) :
    ¬ RepEquiv (zeta2 k n y) ζ := by
  intro heq
  have h2 := congrArg (fun t ↦ t.2.1) (traceSig_eq_of_repEquiv hk hn heq)
  rw [traceSig_zeta2, h] at h2
  exact hc ((add_left_inj _).mp h2)

private lemma not_repEquiv_zeta5_of {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : (traceSig k n hk hn ζ).2.1 = 1 + ((n - 3 : ℕ) : ℂ)) :
    ¬ RepEquiv (zeta5 k n y) ζ := by
  intro heq
  have h2 := congrArg (fun t ↦ t.2.1) (traceSig_eq_of_repEquiv hk hn heq)
  rw [traceSig_zeta5, h] at h2
  have h11 : (-1 : ℂ) = 1 := (add_left_inj _).mp h2; norm_num at h11

private lemma not_repEquiv_of_zeta5 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : (traceSig k n hk hn ζ).2.1 = 1 + ((n - 3 : ℕ) : ℂ)) :
    ¬ RepEquiv ζ (zeta5 k n y) :=
  fun heq ↦ not_repEquiv_zeta5_of hk hn y h heq.symm

private lemma not_repEquiv_thd_ne {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    {x y : ℂ}
    (h1 : (traceSig k n hk hn ζ₁).2.2.1 = x + ((n - 3 : ℕ) : ℂ))
    (h2 : (traceSig k n hk hn ζ₂).2.2.1 = y + ((n - 3 : ℕ) : ℂ))
    (hxy : x ≠ y) : ¬ RepEquiv ζ₁ ζ₂ := by
  intro heq
  have h3 := congrArg (fun t ↦ t.2.2.1) (traceSig_eq_of_repEquiv hk hn heq)
  rw [h1, h2] at h3
  exact hxy ((add_left_inj _).mp h3)

private lemma not_repEquiv_zeta34_zeta67 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (z : ℂˣ) (y : Fin k → ℂˣ)
    (h1 : (traceSig k n hk hn ζ₁).2.2.2.1 = 1 + ((n - 3 : ℕ) : ℂ))
    (h2 : (traceSig k n hk hn ζ₂).2.2.2.1 = (z : ℂ) * (y ⟨0, hk⟩ : ℂ) + 1 + ((n - 3 : ℕ) : ℂ)) :
    ¬ RepEquiv ζ₁ ζ₂ := by
  intro h
  have h4 := congrArg (fun t ↦ t.2.2.2.1) (traceSig_eq_of_repEquiv hk hn h)
  rw [h1, h2] at h4
  exact unit_mul_ne_zero z (y ⟨0, hk⟩) (by linear_combination -((add_left_inj _).mp h4))

private lemma not_repEquiv_zeta34_zeta8 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ₁ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (c : ℂ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ)
    (h13 : (traceSig k n hk hn ζ₁).2.2.1 = c + ((n - 3 : ℕ) : ℂ))
    (h14 : (traceSig k n hk hn ζ₁).2.2.2.1 = 1 + ((n - 3 : ℕ) : ℂ))
    (hc : c ^ 2 = 1) : ¬ RepEquiv ζ₁ (zeta8 k n a b y) := by
  intro h
  have hsig := traceSig_eq_of_repEquiv hk hn h
  have h3 := congrArg (fun t ↦ t.2.2.1) hsig
  rw [h13, traceSig_zeta8] at h3; dsimp only at h3
  have ha : a = -c := by linear_combination (add_left_inj _).mp h3
  have h4 := congrArg (fun t ↦ t.2.2.2.1) hsig
  rw [h14, traceSig_zeta8, ha] at h4; dsimp only at h4
  have hzero : -((-c) ^ 2 - 1) / (b : ℂ) = 0 := by
    have ha2 : (-c) ^ 2 - 1 = 0 := by linear_combination hc
    rw [ha2, neg_zero, zero_div]
  rw [hzero, zero_mul, zero_add] at h4
  exact unit_div_ne_zero b (y ⟨0, hk⟩) (by linear_combination -((add_left_inj _).mp h4))

private lemma eq_two_mul_of_traceSig_zeta8 {k n : ℕ} (hk : 1 ≤ k)
    (c : ℂ) (z : ℂˣ) (y₁ : Fin k → ℂˣ) (a : ℂ) (b : ℂˣ) (y₂ : Fin k → ℂˣ)
    (h3 : c + ((n - 3 : ℕ) : ℂ) = -a + ((n - 3 : ℕ) : ℂ))
    (h4 : (z : ℂ) * (y₁ ⟨0, hk⟩ : ℂ) + 1 + ((n - 3 : ℕ) : ℂ) =
      (-(a ^ 2 - 1) / (b : ℂ)) * (y₂ ⟨0, hk⟩ : ℂ) +
        (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ + 1 + ((n - 3 : ℕ) : ℂ))
    (h5 : ((z : ℂ) * (y₁ ⟨0, hk⟩ : ℂ)) ^ 2 + ((n - 3 : ℕ) : ℂ) =
      ((-(a ^ 2 - 1) / (b : ℂ)) * (y₂ ⟨0, hk⟩ : ℂ)) ^ 2 +
        2 * (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ + ((n - 3 : ℕ) : ℂ))
    (hc : c ^ 2 = 1) : a = -c ∧ (b : ℂ) = 2 * (y₂ ⟨0, hk⟩ : ℂ) := by
  have ha : a = -c := by linear_combination (add_left_inj ((n - 3 : ℕ) : ℂ)).mp h3
  refine ⟨ha, ?_⟩
  rw [ha] at h4 h5
  have hzero : -((-c) ^ 2 - 1) / (b : ℂ) = 0 := by
    have ha2 : (-c) ^ 2 - 1 = 0 := by linear_combination hc
    rw [ha2, neg_zero, zero_div]
  rw [hzero, zero_mul, zero_add] at h4
  rw [hzero, zero_mul] at h5
  simp only [zero_pow two_ne_zero, zero_add] at h5
  have h4' : (z : ℂ) * (y₁ ⟨0, hk⟩ : ℂ) = (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ := by
    linear_combination h4
  have h5' : ((z : ℂ) * (y₁ ⟨0, hk⟩ : ℂ)) ^ 2 = 2 * (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ := by
    linear_combination h5
  rw [h4'] at h5'
  have hpoly : (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ *
      ((b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ - 2) = 0 := by linear_combination h5'
  have hbu2 : (b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹ = 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left (unit_div_ne_zero b (y₂ ⟨0, hk⟩)))
  have hu : (y₂ ⟨0, hk⟩ : ℂ) ≠ 0 := (y₂ ⟨0, hk⟩).ne_zero
  calc (b : ℂ) = ((b : ℂ) * (y₂ ⟨0, hk⟩ : ℂ)⁻¹) * (y₂ ⟨0, hk⟩ : ℂ) := by field_simp
    _ = 2 * (y₂ ⟨0, hk⟩ : ℂ) := by rw [hbu2]

private lemma not_repEquiv_of_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {i j : Fin 8} (hij : i < j)
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h₁ : RepFamilyMem k n i ζ₁) (h₂ : RepFamilyMem k n j ζ₂) : ¬ RepEquiv ζ₁ ζ₂ := by
  fin_cases i <;> fin_cases j <;> simp only [RepFamilyMem] at h₁ h₂
  all_goals try (dsimp only at hij; exact absurd hij (by decide))
  · rcases h₁ with rfl; rcases h₂ with ⟨y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta2])
  · rcases h₁ with rfl; rcases h₂ with ⟨y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta3])
  · rcases h₁ with rfl; rcases h₂ with ⟨y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta4])
  · rcases h₁ with rfl; rcases h₂ with ⟨y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta5])
  · rcases h₁ with rfl; rcases h₂ with ⟨z, y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta6])
  · rcases h₁ with rfl; rcases h₂ with ⟨z, y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta7])
  · rcases h₁ with rfl; rcases h₂ with ⟨a, b, y, rfl⟩
    exact not_repEquiv_zeta1_of hk hn (by rw [traceSig_zeta8])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta3]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta4]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta5]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta6]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta7]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    exact not_repEquiv_zeta2_of hk hn y₁ (by rw [traceSig_zeta8]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_thd_ne hk hn (by rw [traceSig_zeta3]) (by rw [traceSig_zeta4]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_of_zeta5 hk hn y₂ (by rw [traceSig_zeta3])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta34_zeta67 hk hn z y₂ (by rw [traceSig_zeta3]) (by rw [traceSig_zeta6])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_thd_ne hk hn (by rw [traceSig_zeta3]) (by rw [traceSig_zeta7]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    exact not_repEquiv_zeta34_zeta8 hk hn 1 a b y₂
      (by rw [traceSig_zeta3]) (by rw [traceSig_zeta3]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨y₂, rfl⟩
    exact not_repEquiv_of_zeta5 hk hn y₂ (by rw [traceSig_zeta4])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_thd_ne hk hn (by rw [traceSig_zeta4]) (by rw [traceSig_zeta6]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta34_zeta67 hk hn z y₂ (by rw [traceSig_zeta4]) (by rw [traceSig_zeta7])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    exact not_repEquiv_zeta34_zeta8 hk hn (-1) a b y₂
      (by rw [traceSig_zeta4]) (by rw [traceSig_zeta4]) (by norm_num)
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta5_of hk hn y₁ (by rw [traceSig_zeta6])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨z, y₂, rfl⟩
    exact not_repEquiv_zeta5_of hk hn y₁ (by rw [traceSig_zeta7])
  · rcases h₁ with ⟨y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    exact not_repEquiv_zeta5_of hk hn y₁ (by rw [traceSig_zeta8])
  · rcases h₁ with ⟨z₁, y₁, rfl⟩; rcases h₂ with ⟨z₂, y₂, rfl⟩
    exact not_repEquiv_thd_ne hk hn (by rw [traceSig_zeta6]) (by rw [traceSig_zeta7]) (by norm_num)
  · rcases h₁ with ⟨z, y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    intro heq
    have hsig := traceSig_eq_of_repEquiv hk hn heq
    rw [traceSig_zeta6, traceSig_zeta8] at hsig; simp only [Prod.mk.injEq] at hsig
    obtain ⟨rfl, hb2u⟩ := eq_two_mul_of_traceSig_zeta8 hk 1 z y₁ a b y₂
      hsig.2.2.1 hsig.2.2.2.1 hsig.2.2.2.2 (by norm_num)
    exact not_repEquiv_zeta6_zeta8_of_eq hk hn z y₁ b y₂ hb2u heq
  · rcases h₁ with ⟨z, y₁, rfl⟩; rcases h₂ with ⟨a, b, y₂, rfl⟩
    intro heq
    have hsig := traceSig_eq_of_repEquiv hk hn heq
    rw [traceSig_zeta7, traceSig_zeta8] at hsig; simp only [Prod.mk.injEq] at hsig
    obtain ⟨ha, hb2u⟩ := eq_two_mul_of_traceSig_zeta8 hk (-1) z y₁ a b y₂
      hsig.2.2.1 hsig.2.2.2.1 hsig.2.2.2.2 (by norm_num)
    have ha1 : a = 1 := by linear_combination ha
    subst ha1
    exact not_repEquiv_zeta7_zeta8_of_eq hk hn z y₁ b y₂ hb2u heq

/-- Pairwise inequivalence of the eight families `zeta1`..`zeta8` for all `k ≥ 1` and `n ≥ 3`. -/
theorem pairwise_inequivalent_families {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {i j : Fin 8} (hij : i ≠ j)
    {ζ₁ ζ₂ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h₁ : RepFamilyMem k n i ζ₁) (h₂ : RepFamilyMem k n j ζ₂) : ¬ RepEquiv ζ₁ ζ₂ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_repEquiv_of_lt hk hn hlt h₁ h₂
  · exact fun h ↦ not_repEquiv_of_lt hk hn hgt h₂ h₁ h.symm

end PairwiseInequivalence

/-! ### Faithfulness analysis (Theorem 4.2) -/

section Faithfulness

private lemma mkSwap_twin_sq_eq_one_iff {k n : ℕ} (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ) :
    mkSwapTwoLocal k n S hS y ((twinGen ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩) ^ 2) = 1 ↔
      (embedTwoZero S * embedTwoOne S) ^ 2 = 1 := by
  rw [Units.ext_iff, Units.val_one, ← blockThreeZero_one n, map_pow, map_mul,
    Units.val_pow_eq_pow_val, Units.val_mul, mkSwapTwoLocal_twinGen, mkSwapTwoLocal_twinGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, Matrix.GeneralLinearGroup.coe_blockTwo,
    blockTwo_zero_eq_blockThreeZero hn, blockTwo_one_eq_blockThreeZero hn,
    blockThreeZero_mul hn, blockThreeZero_pow hn, (blockThreeZero_injective hn).eq_iff]

private lemma mkSwap_twin0_virtual1_pow_eq_one_iff {k n : ℕ} (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (y : Fin k → ℂˣ) (α : Fin k) (m : ℕ) :
    mkSwapTwoLocal k n S hS y
        ((twinGen ⟨0, by omega⟩ * virtualGen α ⟨1, by omega⟩) ^ m) = 1 ↔
      (embedTwoZero S * embedTwoOne (virtualSwapTwo (y α))) ^ m = 1 := by
  rw [Units.ext_iff, Units.val_one, ← blockThreeZero_one n, map_pow, map_mul,
    Units.val_pow_eq_pow_val, Units.val_mul, mkSwapTwoLocal_twinGen, mkSwapTwoLocal_virtualGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, Matrix.GeneralLinearGroup.coe_blockTwo,
    blockTwo_zero_eq_blockThreeZero hn, blockTwo_one_eq_blockThreeZero hn,
    blockThreeZero_mul hn, blockThreeZero_pow hn, (blockThreeZero_injective hn).eq_iff]

private lemma mkSwap_twin1_virtual0_pow_eq_one_iff {k n : ℕ} (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (y : Fin k → ℂˣ) (α : Fin k) (m : ℕ) :
    mkSwapTwoLocal k n S hS y
        ((twinGen ⟨1, by omega⟩ * virtualGen α ⟨0, by omega⟩) ^ m) = 1 ↔
      (embedTwoOne S * embedTwoZero (virtualSwapTwo (y α))) ^ m = 1 := by
  rw [Units.ext_iff, Units.val_one, ← blockThreeZero_one n, map_pow, map_mul,
    Units.val_pow_eq_pow_val, Units.val_mul, mkSwapTwoLocal_twinGen, mkSwapTwoLocal_virtualGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, Matrix.GeneralLinearGroup.coe_blockTwo,
    blockTwo_one_eq_blockThreeZero hn, blockTwo_zero_eq_blockThreeZero hn,
    blockThreeZero_mul hn, blockThreeZero_pow hn, (blockThreeZero_injective hn).eq_iff]

private lemma mat3_pow_three (M : Matrix (Fin 3) (Fin 3) ℂ) : M ^ 3 = M * M * M := by
  simp only [pow_succ, pow_zero, one_mul]

private lemma mat3_pow_four (M : Matrix (Fin 3) (Fin 3) ℂ) : M ^ 4 = (M * M) * (M * M) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The real twin generator `s₀` is nontrivial in `M_kVT_n` for `n ≥ 3`. -/
theorem twinGen_zero_ne_one {k n : ℕ} (hn : 3 ≤ n) :
    twinGen (k := k) (n := n) ⟨0, by omega⟩ ≠ 1 :=
  MultiVirtualTwinGroup.twinGen_ne_one ⟨0, by omega⟩

/-- The word `(s₀ s₁)^2` is nontrivial in `M_kVT_n` for `n ≥ 3`. -/
theorem twinGen_zero_mul_twinGen_one_sq_ne_one {k n : ℕ} (hn : 3 ≤ n) :
    (twinGen (k := k) (n := n) ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩) ^ 2 ≠ 1 := by
  intro h; have hζ := congrArg (zeta8 k n 0 1 (fun _ ↦ 1)) h
  rw [map_one, zeta8_def, mkSwap_twin_sq_eq_one_iff hn] at hζ
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hζ
  simp [embedTwoZero, embedTwoOne, Matrix.mul_apply, Fin.sum_univ_three, sq] at h01

/-- The word `(s₀ ρ₁^0)^4` is nontrivial in `M_kVT_n` for `k ≥ 1` and `n ≥ 3`. -/
theorem twinGen_zero_mul_virtualGen_one_pow_four_ne_one {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    (twinGen (k := k) (n := n) ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 4 ≠ 1 := by
  intro h; have hζ := congrArg (zeta8 k n 0 1 (fun _ ↦ 1)) h
  rw [map_one, zeta8_def, mkSwap_twin0_virtual1_pow_eq_one_iff hn] at hζ
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) hζ
  simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- The word `(s₁ ρ₀^0)^4` is nontrivial in `M_kVT_n` for `k ≥ 1` and `n ≥ 3`. -/
theorem twinGen_one_mul_virtualGen_zero_pow_four_ne_one {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    (twinGen (k := k) (n := n) ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩) ^ 4 ≠ 1 := by
  intro h; have hζ := congrArg (zeta8 k n 0 1 (fun _ ↦ 1)) h
  rw [map_one, zeta8_def, mkSwap_twin1_virtual0_pow_eq_one_iff hn] at hζ
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hζ
  simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- The word `(s₀ ρ₁^0)^3` is nontrivial in `M_kVT_n` for `k ≥ 1` and `n ≥ 3`. -/
theorem twinGen_zero_mul_virtualGen_one_pow_three_ne_one {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    (twinGen (k := k) (n := n) ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 3 ≠ 1 := by
  intro h; have hζ := congrArg (zeta6 k n 1 (fun _ ↦ 1)) h
  rw [map_one, zeta6_def, mkSwap_twin0_virtual1_pow_eq_one_iff hn] at hζ
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hζ
  simp [embedTwoZero, embedTwoOne, mat3_pow_three, Matrix.mul_apply, Fin.sum_univ_three] at h01

private lemma not_injective_of_kernel_witness {k n : ℕ}
    {ζ₀ ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (heq : RepEquiv ζ ζ₀) (w : MultiVirtualTwinGroup k n)
    (hw_ne : w ≠ 1) (hw_ker : ζ₀ w = 1) : ¬ Function.Injective ζ := by
  rw [injective_iff_of_repEquiv heq]
  intro hinj; exact hw_ne (hinj (hw_ker.trans (map_one ζ₀).symm))

private lemma embed_diag_sq_eq_one (d₀ d₁ : ℂ) (hd₀ : d₀ * d₀ = 1) (hd₁ : d₁ * d₁ = 1) :
    (embedTwoZero (mat2 d₀ 0 0 d₁) * embedTwoOne (mat2 d₀ 0 0 d₁)) ^ 2 = 1 := by
  have hd10 : (d₁ * d₀) * (d₁ * d₀) = 1 := by
    calc (d₁ * d₀) * (d₁ * d₀) = (d₀ * d₀) * (d₁ * d₁) := by ring
      _ = 1 := by rw [hd₀, hd₁, mul_one]
  have h1 : embedTwoZero (mat2 d₀ 0 0 d₁) * embedTwoOne (mat2 d₀ 0 0 d₁) =
      mat3 d₀ 0 0 0 (d₁ * d₀) 0 0 0 d₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [embedTwoZero, embedTwoOne, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : mat3 d₀ 0 0 0 (d₁ * d₀) 0 0 0 d₁ *
      mat3 d₀ 0 0 0 (d₁ * d₀) 0 0 0 d₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hd₀, hd₁, hd10]
  rw [sq, h1, h2]

private lemma zeta8_kernel_word_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (b : ℂˣ) (y : Fin k → ℂˣ) :
    zeta8 k n 0 b y
      ((twinGen ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 3) = 1 := by
  rw [zeta8_def, mkSwap_twin0_virtual1_pow_eq_one_iff hn]
  have hb : (b : ℂ) ≠ 0 := b.ne_zero
  have hy : (y ⟨0, hk⟩ : ℂ) ≠ 0 := (y ⟨0, hk⟩).ne_zero
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [embedTwoZero, embedTwoOne, mat3_pow_three, Matrix.mul_apply, Fin.sum_univ_three];
    field_simp

/-- Any representation equivalent to `zeta1` is unfaithful for `n ≥ 3`. -/
theorem unfaithful_zeta1 {k n : ℕ} (hn : 3 ≤ n)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta1 k n)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h (twinGen ⟨0, by omega⟩)
    (twinGen_zero_ne_one hn) (zeta1_twinGen k n ⟨0, by omega⟩)

/-- Any representation equivalent to `zeta2 y` is unfaithful for `n ≥ 3`. -/
theorem unfaithful_zeta2 {k n : ℕ} (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta2 k n y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h (twinGen ⟨0, by omega⟩)
    (twinGen_zero_ne_one hn) (zeta2_twinGen k n y ⟨0, by omega⟩)

/-- Any representation equivalent to `zeta3 y` is unfaithful for `n ≥ 3`. -/
theorem unfaithful_zeta3 {k n : ℕ} (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta3 k n y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h ((twinGen ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩) ^ 2)
    (twinGen_zero_mul_twinGen_one_sq_ne_one hn)
    (by
      rw [zeta3_def, mkSwap_twin_sq_eq_one_iff hn, coe_twinMat3]
      exact embed_diag_sq_eq_one 1 (-1) (mul_one 1) (by ring))

/-- Any representation equivalent to `zeta4 y` is unfaithful for `n ≥ 3`. -/
theorem unfaithful_zeta4 {k n : ℕ} (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta4 k n y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h ((twinGen ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩) ^ 2)
    (twinGen_zero_mul_twinGen_one_sq_ne_one hn)
    (by
      rw [zeta4_def, mkSwap_twin_sq_eq_one_iff hn, coe_twinMat4]
      exact embed_diag_sq_eq_one (-1) 1 (by ring) (mul_one 1))

/-- Any representation equivalent to `zeta5 y` is unfaithful for `n ≥ 3`. -/
theorem unfaithful_zeta5 {k n : ℕ} (hn : 3 ≤ n) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta5 k n y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h ((twinGen ⟨0, by omega⟩ * twinGen ⟨1, by omega⟩) ^ 2)
    (twinGen_zero_mul_twinGen_one_sq_ne_one hn)
    (by
      rw [zeta5_def, mkSwap_twin_sq_eq_one_iff hn, coe_twinMat5]
      exact embed_diag_sq_eq_one (-1) (-1) (by ring) (by ring))

/-- Any representation equivalent to `zeta6 z y` is unfaithful for `k ≥ 1` and `n ≥ 3`. -/
theorem unfaithful_zeta6 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (z : ℂˣ) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta6 k n z y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h
    ((twinGen ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 4)
    (twinGen_zero_mul_virtualGen_one_pow_four_ne_one hk hn)
    (by
      rw [zeta6_def, mkSwap_twin0_virtual1_pow_eq_one_iff hn]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three])

/-- Any representation equivalent to `zeta7 z y` is unfaithful for `k ≥ 1` and `n ≥ 3`. -/
theorem unfaithful_zeta7 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (z : ℂˣ) (y : Fin k → ℂˣ)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta7 k n z y)) : ¬ Function.Injective ζ :=
  not_injective_of_kernel_witness h
    ((twinGen ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩) ^ 4)
    (twinGen_one_mul_virtualGen_zero_pow_four_ne_one hk hn)
    (by
      rw [zeta7_def, mkSwap_twin1_virtual0_pow_eq_one_iff hn]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three])

/-- Any representation equivalent to `zeta8 a b y` with `a ∈ {-1, 0, 1}` is unfaithful for
`k ≥ 1` and `n ≥ 3`. -/
theorem unfaithful_zeta8_of_mem {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) (ha : a ∈ ({-1, 0, 1} : Set ℂ))
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta8 k n a b y)) : ¬ Function.Injective ζ := by
  rcases ha with rfl | rfl | rfl
  · exact not_injective_of_kernel_witness h
      ((twinGen ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 4)
      (twinGen_zero_mul_virtualGen_one_pow_four_ne_one hk hn)
      (by
        rw [zeta8_def, mkSwap_twin0_virtual1_pow_eq_one_iff hn]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three])
  · exact not_injective_of_kernel_witness h
      ((twinGen ⟨0, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨1, by omega⟩) ^ 3)
      (twinGen_zero_mul_virtualGen_one_pow_three_ne_one hk hn)
      (zeta8_kernel_word_zero hk hn b y)
  · exact not_injective_of_kernel_witness h
      ((twinGen ⟨1, by omega⟩ * virtualGen ⟨0, hk⟩ ⟨0, by omega⟩) ^ 4)
      (twinGen_one_mul_virtualGen_zero_pow_four_ne_one hk hn)
      (by
        rw [zeta8_def, mkSwap_twin1_virtual0_pow_eq_one_iff hn]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [embedTwoZero, embedTwoOne, mat3_pow_four, Matrix.mul_apply, Fin.sum_univ_three])

/-- Unfaithfulness of representations equivalent to any of `zeta1`..`zeta7` (Theorem 4.2(a)). -/
theorem theorem_4_2_a {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ (zeta1 k n) ∨ (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta3 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta4 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta5 k n y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta6 k n z y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta7 k n z y))) :
    ¬ Function.Injective ζ := by
  rcases h with h1 | ⟨y, h2⟩ | ⟨y, h3⟩ | ⟨y, h4⟩ | ⟨y, h5⟩ | ⟨z, y, h6⟩ | ⟨z, y, h7⟩
  · exact unfaithful_zeta1 hn h1
  · exact unfaithful_zeta2 hn y h2
  · exact unfaithful_zeta3 hn y h3
  · exact unfaithful_zeta4 hn y h4
  · exact unfaithful_zeta5 hn y h5
  · exact unfaithful_zeta6 hk hn z y h6
  · exact unfaithful_zeta7 hk hn z y h7

/-- Unfaithfulness of representations equivalent to `zeta8 a b y` when `a ∈ {-1, 0, 1}`
(Theorem 4.2(b)). -/
theorem theorem_4_2_b {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ)
    (h : RepEquiv ζ (zeta8 k n a b y)) (ha : a ∈ ({-1, 0, 1} : Set ℂ)) :
    ¬ Function.Injective ζ :=
  unfaithful_zeta8_of_mem hk hn a b y ha h

/-- **Unfaithfulness of Complex Homogeneous 2-Local Representations** (Theorem 4.2): for `k ≥ 1`
and `n ≥ 3`, any representation equivalent to `zeta1`..`zeta7` is unfaithful, and any
representation equivalent to `zeta8 a b y` with `a ∈ {-1, 0, 1}` is unfaithful. -/
theorem theorem_4_2 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ((RepEquiv ζ (zeta1 k n) ∨ (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta3 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta4 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta5 k n y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta6 k n z y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta7 k n z y))) →
        ¬ Function.Injective ζ) ∧
    (∀ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ),
      RepEquiv ζ (zeta8 k n a b y) → a ∈ ({-1, 0, 1} : Set ℂ) → ¬ Function.Injective ζ) :=
  ⟨fun h ↦ theorem_4_2_a hk hn h, fun a b y h ha ↦ theorem_4_2_b hk hn a b y h ha⟩

/-- Direct unfaithfulness criterion for any homogeneous `2`-local representation `ζ` of `M_kVT_n`
(`k ≥ 1`, `n ≥ 3`) whose `zeta8`-representatives all have `a ∈ {-1, 0, 1}`. -/
theorem unfaithful_of_isHomogeneousTwoLocalRep {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hζ : Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n) ζ)
    (ha8 : ∀ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ),
      RepEquiv ζ (zeta8 k n a b y) → a ∈ ({-1, 0, 1} : Set ℂ)) :
    ¬ Function.Injective ζ := by
  rcases theorem_4_1 hk hn ζ hζ with
    h1 | ⟨y, h2⟩ | ⟨y, h3⟩ | ⟨y, h4⟩ | ⟨y, h5⟩ | ⟨z, y, h6⟩ | ⟨z, y, h7⟩ | ⟨a, b, y, h8⟩
  · exact unfaithful_zeta1 hn h1
  · exact unfaithful_zeta2 hn y h2
  · exact unfaithful_zeta3 hn y h3
  · exact unfaithful_zeta4 hn y h4
  · exact unfaithful_zeta5 hn y h5
  · exact unfaithful_zeta6 hk hn z y h6
  · exact unfaithful_zeta7 hk hn z y h7
  · exact unfaithful_zeta8_of_mem hk hn a b y (ha8 a b y h8) h8

end Faithfulness

end Papers.arxiv_2605_13090
