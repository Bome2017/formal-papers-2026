module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27059.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Consecutive-Difference Gluing, AP Blocks, Chains, and Nested Chain Unions

This module provides the finite block-gluing infrastructure used in the inductive construction of
infinite, not eventually periodic `S`-difference sets in `Papers.arxiv_2607_27059`:

- `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn`,
  `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn.union_of_lt`,
  `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn.union_of_max_eq_min`:
  consecutive-difference preservation under disjoint end-to-end and shared-endpoint gluing of
  finite subsets of `ℤ`.
- `Papers.arxiv_2607_27059.apFinset`, `Papers.arxiv_2607_27059.hasConsecutiveDiffsIn_apFinset`,
  `Papers.arxiv_2607_27059.image_sub_mul_eq_apFinset`,
  `Papers.arxiv_2607_27059.apFinset_consecutive_pair`:
  finite arithmetic-progression blocks in `ℤ`, their extrema, consecutive gaps, and reversal
  identity.
- `Papers.arxiv_2607_27059.apChain`, `Papers.arxiv_2607_27059.apChainSpan`,
  `Papers.arxiv_2607_27059.apChain_props`,
  `Papers.arxiv_2607_27059.apChain_exists_consecutive_of_mem_union`:
  chained arithmetic-progression blocks realizing prescribed step multiplicities and realizing
  every step in `steps` as a consecutive gap.
- `Papers.arxiv_2607_27059.isDiffSet_iUnion_of_chain`:
  nested increasing end-extending `Finset ℤ` chain union criterion producing `IsDiffSet S W`.

## Main declarations

- `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn`
- `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn.union_of_lt`
- `Papers.arxiv_2607_27059.HasConsecutiveDiffsIn.union_of_max_eq_min`
- `Papers.arxiv_2607_27059.apFinset`
- `Papers.arxiv_2607_27059.apChain`
- `Papers.arxiv_2607_27059.apChainSpan`
- `Papers.arxiv_2607_27059.apChain_props`
- `Papers.arxiv_2607_27059.apChain_exists_consecutive_of_mem_union`
- `Papers.arxiv_2607_27059.isDiffSet_iUnion_of_chain`

## Source correspondence

Supports the inductive block-chain constructions in Sections 3 and 4 (Theorems `\label{th1}` and
`\label{th2}`) of `arXiv:2607.27059v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059

/-! ### 1. Finite consecutive-difference gluing on `Finset ℤ` -/

/-- A finite set `F : Finset ℤ` has consecutive differences in `S : Finset ℕ` if for every
consecutive pair `x < y` in `F`, `y - x = (s : ℤ)` for some `s ∈ S`. -/
def HasConsecutiveDiffsIn (F : Finset ℤ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → (∀ z ∈ F, x < z → y ≤ z) → ∃ s ∈ S, y - x = (s : ℤ)

/-- Definitional unfolding of `HasConsecutiveDiffsIn`. -/
theorem hasConsecutiveDiffsIn_def (F : Finset ℤ) (S : Finset ℕ) :
    HasConsecutiveDiffsIn F S =
      (∀ x ∈ F, ∀ y ∈ F, x < y → (∀ z ∈ F, x < z → y ≤ z) → ∃ s ∈ S, y - x = (s : ℤ)) := rfl

/-- Characterization of `HasConsecutiveDiffsIn`. -/
@[grind =]
theorem hasConsecutiveDiffsIn_iff {F : Finset ℤ} {S : Finset ℕ} :
    HasConsecutiveDiffsIn F S ↔
      ∀ x ∈ F, ∀ y ∈ F, x < y → (∀ z ∈ F, x < z → y ≤ z) → ∃ s ∈ S, y - x = (s : ℤ) := Iff.rfl

/-- Minimum of `A ∪ B` when `A.max' ≤ B.min'`. -/
theorem min'_union_of_max'_le_min' {A B : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hle : A.max' ha ≤ B.min' hb) :
    (A ∪ B).min' (ha.mono Finset.subset_union_left) = A.min' ha := by
  rw [Finset.min'_union ha hb]
  exact min_eq_left ((A.min'_le_max' ha).trans hle)

/-- Maximum of `A ∪ B` when `A.max' ≤ B.min'`. -/
theorem max'_union_of_max'_le_min' {A B : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hle : A.max' ha ≤ B.min' hb) :
    (A ∪ B).max' (ha.mono Finset.subset_union_left) = B.max' hb := by
  rw [Finset.max'_union ha hb]
  exact max_eq_right (hle.trans (B.min'_le_max' hb))

/-- Consecutive pairs in `A` remain consecutive in `A ∪ B` when `A.max' ≤ B.min'`. -/
theorem consecutive_union_left {A B : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hle : A.max' ha ≤ B.min' hb) {x y : ℤ} (hy : y ∈ A) (hcon : ∀ z ∈ A, x < z → y ≤ z) :
    ∀ z ∈ A ∪ B, x < z → y ≤ z := by
  intro z hz hxz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · exact hcon z hzA hxz
  · exact (A.le_max' y hy).trans (hle.trans (B.min'_le z hzB))

/-- Consecutive pairs in `B` remain consecutive in `A ∪ B` when `A.max' ≤ B.min'`. -/
theorem consecutive_union_right {A B : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hle : A.max' ha ≤ B.min' hb) {x : ℤ} (hx : x ∈ B) {y : ℤ}
    (hcon : ∀ z ∈ B, x < z → y ≤ z) :
    ∀ z ∈ A ∪ B, x < z → y ≤ z := by
  intro z hz hxz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · have hzx : z ≤ x := (A.le_max' z hzA).trans (hle.trans (B.min'_le x hx))
    exact absurd hxz (not_lt_of_ge hzx)
  · exact hcon z hzB hxz

/-- Disjoint end-to-end gluing: if `A.max' < B.min'` and `B.min' - A.max' ∈ S`, then `A ∪ B`
preserves `HasConsecutiveDiffsIn · S`. -/
theorem HasConsecutiveDiffsIn.union_of_lt {S : Finset ℕ} {A B : Finset ℤ}
    (hA : HasConsecutiveDiffsIn A S) (hB : HasConsecutiveDiffsIn B S)
    (ha : A.Nonempty) (hb : B.Nonempty) (hlt : A.max' ha < B.min' hb)
    (hgap : ∃ s ∈ S, B.min' hb - A.max' ha = (s : ℤ)) :
    HasConsecutiveDiffsIn (A ∪ B) S := by
  intro x hx y hy hxy hcon
  rcases Finset.mem_union.mp hx with hxA | hxB <;>
    rcases Finset.mem_union.mp hy with hyA | hyB
  · exact hA x hxA y hyA hxy fun z hzA hxz ↦ hcon z (Finset.mem_union_left B hzA) hxz
  · have hx_le_max : x ≤ A.max' ha := A.le_max' x hxA
    have hmin_le_y : B.min' hb ≤ y := B.min'_le y hyB
    have hx_eq : x = A.max' ha := by
      refine le_antisymm hx_le_max ?_
      by_contra! hlt_max
      have hy_le : y ≤ A.max' ha :=
        hcon (A.max' ha) (Finset.mem_union_left B (A.max'_mem ha)) hlt_max
      omega
    have hy_eq : y = B.min' hb := by
      refine le_antisymm ?_ hmin_le_y
      exact hcon (B.min' hb) (Finset.mem_union_right A (B.min'_mem hb)) (hx_eq ▸ hlt)
    rwa [hx_eq, hy_eq]
  · have hy_le_x : y ≤ x := (A.le_max' y hyA).trans (hlt.le.trans (B.min'_le x hxB))
    omega
  · exact hB x hxB y hyB hxy fun z hzB hxz ↦ hcon z (Finset.mem_union_right A hzB) hxz

/-- Shared-endpoint gluing: if `A.max' = B.min'`, then `A ∪ B` preserves
`HasConsecutiveDiffsIn · S`. -/
theorem HasConsecutiveDiffsIn.union_of_max_eq_min {S : Finset ℕ} {A B : Finset ℤ}
    (hA : HasConsecutiveDiffsIn A S) (hB : HasConsecutiveDiffsIn B S)
    (ha : A.Nonempty) (hb : B.Nonempty) (heq : A.max' ha = B.min' hb) :
    HasConsecutiveDiffsIn (A ∪ B) S := by
  intro x hx y hy hxy hcon
  rcases Finset.mem_union.mp hx with hxA | hxB <;>
    rcases Finset.mem_union.mp hy with hyA | hyB
  · exact hA x hxA y hyA hxy fun z hzA hxz ↦ hcon z (Finset.mem_union_left B hzA) hxz
  · have hx_le : x ≤ A.max' ha := A.le_max' x hxA
    have hy_ge : B.min' hb ≤ y := B.min'_le y hyB
    by_cases hlt_max : x < A.max' ha
    · have hy_le : y ≤ A.max' ha :=
        hcon (A.max' ha) (Finset.mem_union_left B (A.max'_mem ha)) hlt_max
      have hy_eq : y = A.max' ha := by omega
      exact hA x hxA y (hy_eq ▸ A.max'_mem ha) hxy fun z hzA hxz ↦
        hcon z (Finset.mem_union_left B hzA) hxz
    · have hx_eq : x = B.min' hb := by omega
      exact hB x (hx_eq ▸ B.min'_mem hb) y hyB hxy fun z hzB hxz ↦
        hcon z (Finset.mem_union_right A hzB) hxz
  · have hy_le_x : y ≤ x := (A.le_max' y hyA).trans (heq ▸ B.min'_le x hxB)
    omega
  · exact hB x hxB y hyB hxy fun z hzB hxz ↦ hcon z (Finset.mem_union_right A hzB) hxz

/-! ### 2. Finite arithmetic progression blocks `apFinset` -/

/-- Arithmetic progression block `{a + d * t | m ≤ t ≤ n}` as a `Finset ℤ`. -/
def apFinset (a d : ℤ) (m n : ℕ) : Finset ℤ :=
  (Finset.Icc m n).image fun t : ℕ ↦ a + d * (t : ℤ)

/-- Definitional unfolding of `apFinset`. -/
theorem apFinset_def (a d : ℤ) (m n : ℕ) :
    apFinset a d m n = (Finset.Icc m n).image fun t : ℕ ↦ a + d * (t : ℤ) := rfl

/-- Membership characterization for `apFinset`. -/
@[simp, grind =]
theorem mem_apFinset_iff {a d : ℤ} {m n : ℕ} {x : ℤ} :
    x ∈ apFinset a d m n ↔ ∃ t : ℕ, m ≤ t ∧ t ≤ n ∧ a + d * (t : ℤ) = x := by
  simp only [apFinset_def, Finset.mem_image, Finset.mem_Icc, and_assoc]

/-- Nonemptiness of `apFinset a d m n` when `m ≤ n`. -/
theorem apFinset_nonempty {a d : ℤ} {m n : ℕ} (hmn : m ≤ n) :
    (apFinset a d m n).Nonempty :=
  ⟨a + d * (m : ℤ), mem_apFinset_iff.mpr ⟨m, le_rfl, hmn, rfl⟩⟩

/-- Minimum of `apFinset a d m n` for `0 ≤ d` and `m ≤ n`. -/
theorem min'_apFinset {a d : ℤ} (hd : 0 ≤ d) {m n : ℕ} (hmn : m ≤ n) :
    (apFinset a d m n).min' (apFinset_nonempty hmn) = a + d * (m : ℤ) := by
  refine le_antisymm (Finset.min'_le _ _ (mem_apFinset_iff.mpr ⟨m, le_rfl, hmn, rfl⟩)) ?_
  refine Finset.le_min' _ _ _ fun x hx ↦ ?_
  obtain ⟨t, hmt, _, rfl⟩ := mem_apFinset_iff.mp hx
  have hle : (m : ℤ) ≤ (t : ℤ) := by exact_mod_cast hmt
  nlinarith

/-- Maximum of `apFinset a d m n` for `0 ≤ d` and `m ≤ n`. -/
theorem max'_apFinset {a d : ℤ} (hd : 0 ≤ d) {m n : ℕ} (hmn : m ≤ n) :
    (apFinset a d m n).max' (apFinset_nonempty hmn) = a + d * (n : ℤ) := by
  refine le_antisymm ?_ (Finset.le_max' _ _ (mem_apFinset_iff.mpr ⟨n, hmn, le_rfl, rfl⟩))
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  obtain ⟨t, _, htn, rfl⟩ := mem_apFinset_iff.mp hx
  have hle : (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast htn
  nlinarith

/-- Every arithmetic progression block with positive step `d ∈ (↑) '' (S : Set ℕ)` has
consecutive differences in `S`. -/
theorem hasConsecutiveDiffsIn_apFinset {S : Finset ℕ} {a d : ℤ} {m n : ℕ}
    (hd : 0 < d) (hdS : ∃ s ∈ S, d = (s : ℤ)) :
    HasConsecutiveDiffsIn (apFinset a d m n) S := by
  intro x hx y hy hxy hcon
  obtain ⟨t₁, ht₁m, ht₁n, rfl⟩ := mem_apFinset_iff.mp hx
  obtain ⟨t₂, ht₂m, ht₂n, rfl⟩ := mem_apFinset_iff.mp hy
  have ht_lt : t₁ < t₂ := by
    by_contra! hle
    have hle' : (t₂ : ℤ) ≤ (t₁ : ℤ) := by exact_mod_cast hle
    nlinarith
  have hnext_mem : a + d * ((t₁ + 1 : ℕ) : ℤ) ∈ apFinset a d m n :=
    mem_apFinset_iff.mpr ⟨t₁ + 1, by omega, by omega, rfl⟩
  have hnext_gt : a + d * (t₁ : ℤ) < a + d * ((t₁ + 1 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have hy_le := hcon _ hnext_mem hnext_gt
  have ht₂_le : t₂ ≤ t₁ + 1 := by
    by_contra! hgt
    have hgt' : ((t₁ + 1 : ℕ) : ℤ) < (t₂ : ℤ) := by exact_mod_cast hgt
    nlinarith
  have ht₂_eq : t₂ = t₁ + 1 := by omega
  obtain ⟨s, hs, rfl⟩ := hdS
  refine ⟨s, hs, ?_⟩
  rw [ht₂_eq]
  push_cast
  ring

/-- Reversal identity expressing `{b - d * t | 0 ≤ t ≤ k}` as an `apFinset`. -/
theorem image_sub_mul_eq_apFinset (b d : ℤ) (k : ℕ) :
    ((Finset.Icc 0 k).image fun t : ℕ ↦ b - d * (t : ℤ)) =
      apFinset (b - d * (k : ℤ)) d 0 k := by
  ext x
  rw [Finset.mem_image, mem_apFinset_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_Icc] at ht
    refine ⟨k - t, Nat.zero_le _, Nat.sub_le k t, ?_⟩
    rw [Nat.cast_sub ht.2]
    ring
  · rintro ⟨t, _, htk, rfl⟩
    refine ⟨k - t, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le k t⟩, ?_⟩
    rw [Nat.cast_sub htk]
    ring

/-- Adjacent terms inside `apFinset a d m n` are consecutive in `apFinset a d m n` with gap `d`. -/
theorem apFinset_consecutive_pair {a d : ℤ} (hd : 0 < d) {m n t : ℕ}
    (htm : m ≤ t) (htn : t + 1 ≤ n) :
    let x := a + d * (t : ℤ)
    let y := a + d * ((t + 1 : ℕ) : ℤ)
    x ∈ apFinset a d m n ∧ y ∈ apFinset a d m n ∧ x < y ∧
      (∀ z ∈ apFinset a d m n, x < z → y ≤ z) ∧ y - x = d := by
  refine ⟨mem_apFinset_iff.mpr ⟨t, htm, by omega, rfl⟩,
    mem_apFinset_iff.mpr ⟨t + 1, by omega, htn, rfl⟩, ?_, ?_, ?_⟩
  · push_cast; linarith
  · intro z hz hxz
    obtain ⟨u, _, _, rfl⟩ := mem_apFinset_iff.mp hz
    have htu : t < u := by
      by_contra! hle
      have hle' : (u : ℤ) ≤ (t : ℤ) := by exact_mod_cast hle
      nlinarith
    have htu' : (t + 1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast htu
    push_cast
    nlinarith
  · push_cast; ring

/-! ### 3. Chained arithmetic-progression blocks `apChain` -/

/-- Chain of consecutive arithmetic-progression blocks starting above `a` with step sizes from
`steps : List ℕ` and multiplicities given by `coeff : ℕ → ℕ`. -/
def apChain (a : ℤ) (coeff : ℕ → ℕ) : List ℕ → Finset ℤ
  | [] => ∅
  | s :: rest =>
    apFinset a (s : ℤ) 1 (coeff s) ∪
      apChain (a + (s : ℤ) * (coeff s : ℤ)) coeff rest

/-- Definitional unfolding of `apChain`. -/
theorem apChain_def (a : ℤ) (coeff : ℕ → ℕ) (steps : List ℕ) :
    apChain a coeff steps =
      match steps with
      | [] => ∅
      | s :: rest =>
        apFinset a (s : ℤ) 1 (coeff s) ∪
          apChain (a + (s : ℤ) * (coeff s : ℤ)) coeff rest := by
  cases steps <;> rfl

/-- Evaluation of `apChain` on the empty list of steps. -/
@[simp, grind =]
theorem apChain_nil (a : ℤ) (coeff : ℕ → ℕ) : apChain a coeff [] = ∅ := rfl

/-- Evaluation of `apChain` on a nonempty list of steps. -/
@[simp, grind =]
theorem apChain_cons (a : ℤ) (coeff : ℕ → ℕ) (s : ℕ) (rest : List ℕ) :
    apChain a coeff (s :: rest) =
      apFinset a (s : ℤ) 1 (coeff s) ∪
        apChain (a + (s : ℤ) * (coeff s : ℤ)) coeff rest := rfl

/-- Total step sum of an `apChain`. -/
def apChainSpan (coeff : ℕ → ℕ) (steps : List ℕ) : ℤ :=
  (steps.map fun (s : ℕ) ↦ (s : ℤ) * (coeff s : ℤ)).sum

/-- Definitional unfolding of `apChainSpan`. -/
theorem apChainSpan_def (coeff : ℕ → ℕ) (steps : List ℕ) :
    apChainSpan coeff steps = (steps.map fun (s : ℕ) ↦ (s : ℤ) * (coeff s : ℤ)).sum := rfl

/-- Evaluation of `apChainSpan` on the empty list of steps. -/
@[simp, grind =]
theorem apChainSpan_nil (coeff : ℕ → ℕ) : apChainSpan coeff [] = 0 := rfl

/-- Evaluation of `apChainSpan` on a nonempty list of steps. -/
@[simp, grind =]
theorem apChainSpan_cons (coeff : ℕ → ℕ) (s : ℕ) (rest : List ℕ) :
    apChainSpan coeff (s :: rest) = (s : ℤ) * (coeff s : ℤ) + apChainSpan coeff rest := by
  simp [apChainSpan_def]

/-- Nonemptiness of `apChain a coeff (s :: rest)` when every step has multiplicity `≥ 1`. -/
theorem apChain_nonempty (a : ℤ) (coeff : ℕ → ℕ) {s : ℕ} {rest : List ℕ}
    (hcoeff : 1 ≤ coeff s) :
    (apChain a coeff (s :: rest)).Nonempty :=
  (apFinset_nonempty hcoeff).mono Finset.subset_union_left

/-- Exact minimum, maximum, and `HasConsecutiveDiffsIn · S` for a nonempty `apChain`. -/
theorem apChain_props {S : Finset ℕ} {coeff : ℕ → ℕ} :
    ∀ (steps : List ℕ) (a : ℤ) (hsteps : steps ≠ []),
      (∀ s ∈ steps, s ∈ S) →
      (∀ s ∈ steps, 0 < s) →
      (∀ s ∈ steps, 1 ≤ coeff s) →
      ∃ hne : (apChain a coeff steps).Nonempty,
        (apChain a coeff steps).min' hne = a + (steps.head hsteps : ℤ) ∧
        (apChain a coeff steps).max' hne = a + apChainSpan coeff steps ∧
        HasConsecutiveDiffsIn (apChain a coeff steps) S
  | [], _, hne, _, _, _ => absurd rfl hne
  | [s], a, _, hmem, hpos, hcoeff => by
    have hsS : s ∈ S := hmem s (by simp)
    have hs_pos : 0 < s := hpos s (by simp)
    have hcs : 1 ≤ coeff s := hcoeff s (by simp)
    have hne : (apChain a coeff [s]).Nonempty := apChain_nonempty a coeff hcs
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [apChain_cons, apChain_nil, Finset.union_empty, List.head_cons]
      simpa using min'_apFinset (Int.natCast_nonneg s) hcs
    · simp only [apChain_cons, apChain_nil, Finset.union_empty, apChainSpan_cons,
        apChainSpan_nil, add_zero]
      exact max'_apFinset (Int.natCast_nonneg s) hcs
    · simp only [apChain_cons, apChain_nil, Finset.union_empty]
      exact hasConsecutiveDiffsIn_apFinset (by exact_mod_cast hs_pos) ⟨s, hsS, rfl⟩
  | s₀ :: s₁ :: rest, a, _, hmem, hpos, hcoeff => by
    have hs₀S : s₀ ∈ S := hmem s₀ (by simp)
    have hs₁S : s₁ ∈ S := hmem s₁ (by simp)
    have hs₀_pos : 0 < s₀ := hpos s₀ (by simp)
    have hs₁_pos : 0 < s₁ := hpos s₁ (by simp)
    have hc₀ : 1 ≤ coeff s₀ := hcoeff s₀ (by simp)
    have hrest := apChain_props (s₁ :: rest) (a + (s₀ : ℤ) * (coeff s₀ : ℤ))
      (List.cons_ne_nil _ _)
      (fun t ht ↦ hmem t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ hpos t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ hcoeff t (List.mem_cons_of_mem _ ht))
    obtain ⟨hneB, hminB, hmaxB, hdiffB⟩ := hrest
    let A := apFinset a (s₀ : ℤ) 1 (coeff s₀)
    let B := apChain (a + (s₀ : ℤ) * (coeff s₀ : ℤ)) coeff (s₁ :: rest)
    have hneA : A.Nonempty := apFinset_nonempty hc₀
    have hmaxA : A.max' hneA = a + (s₀ : ℤ) * (coeff s₀ : ℤ) :=
      max'_apFinset (Int.natCast_nonneg s₀) hc₀
    have hminA : A.min' hneA = a + (s₀ : ℤ) := by
      simpa using min'_apFinset (Int.natCast_nonneg s₀) hc₀
    have hminB' : B.min' hneB = a + (s₀ : ℤ) * (coeff s₀ : ℤ) + (s₁ : ℤ) := by
      simpa [B] using hminB
    have hltAB : A.max' hneA < B.min' hneB := by
      rw [hmaxA, hminB']
      linarith [show (0 : ℤ) < (s₁ : ℤ) by exact_mod_cast hs₁_pos]
    have hgapAB : ∃ t ∈ S, B.min' hneB - A.max' hneA = (t : ℤ) := by
      refine ⟨s₁, hs₁S, ?_⟩
      rw [hmaxA, hminB']
      ring
    have hdiffA : HasConsecutiveDiffsIn A S :=
      hasConsecutiveDiffsIn_apFinset (by exact_mod_cast hs₀_pos) ⟨s₀, hs₀S, rfl⟩
    have hneAB : (A ∪ B).Nonempty := hneA.mono Finset.subset_union_left
    have hEq : apChain a coeff (s₀ :: s₁ :: rest) = A ∪ B := rfl
    refine ⟨hEq ▸ hneAB, ?_, ?_, hEq ▸ hdiffA.union_of_lt hdiffB hneA hneB hltAB hgapAB⟩
    · simp only [hEq, List.head_cons]
      rw [min'_union_of_max'_le_min' hneA hneB hltAB.le, hminA]
    · simp only [hEq, apChainSpan_cons]
      rw [max'_union_of_max'_le_min' hneA hneB hltAB.le, hmaxB, apChainSpan_cons]
      ring

private lemma apChain_min'_le {coeff : ℕ → ℕ} :
    ∀ (steps : List ℕ) (a : ℤ) (hsteps : steps ≠ []),
      (∀ s ∈ steps, 0 < s) →
      (∀ s ∈ steps, 1 ≤ coeff s) →
      ∃ hne : (apChain a coeff steps).Nonempty,
        (apChain a coeff steps).min' hne = a + (steps.head hsteps : ℤ) ∧
        a + (steps.head hsteps : ℤ) ≤ (apChain a coeff steps).max' hne
  | [], _, hne, _, _ => absurd rfl hne
  | [s], a, _, _, hcoeff => by
    have hcs : 1 ≤ coeff s := hcoeff s (by simp)
    have hne : (apChain a coeff [s]).Nonempty := apChain_nonempty a coeff hcs
    have hmin : (apChain a coeff [s]).min' hne = a + (s : ℤ) := by
      simp only [apChain_cons, apChain_nil, Finset.union_empty]
      simpa using min'_apFinset (Int.natCast_nonneg s) hcs
    refine ⟨hne, by simpa using hmin, ?_⟩
    rw [List.head_cons, ← hmin]
    exact Finset.min'_le_max' (apChain a coeff [s]) hne
  | s₀ :: s₁ :: rest, a, _, hpos, hcoeff => by
    have hs₁_pos : 0 < s₁ := hpos s₁ (by simp)
    have hc₀ : 1 ≤ coeff s₀ := hcoeff s₀ (by simp)
    obtain ⟨hneB, hminB, _⟩ := apChain_min'_le (s₁ :: rest)
      (a + (s₀ : ℤ) * (coeff s₀ : ℤ)) (List.cons_ne_nil _ _)
      (fun t ht ↦ hpos t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ hcoeff t (List.mem_cons_of_mem _ ht))
    let A := apFinset a (s₀ : ℤ) 1 (coeff s₀)
    let B := apChain (a + (s₀ : ℤ) * (coeff s₀ : ℤ)) coeff (s₁ :: rest)
    have hneA : A.Nonempty := apFinset_nonempty hc₀
    have hmaxA : A.max' hneA = a + (s₀ : ℤ) * (coeff s₀ : ℤ) :=
      max'_apFinset (Int.natCast_nonneg s₀) hc₀
    have hminA : A.min' hneA = a + (s₀ : ℤ) := by
      simpa using min'_apFinset (Int.natCast_nonneg s₀) hc₀
    have hminB' : B.min' hneB = a + (s₀ : ℤ) * (coeff s₀ : ℤ) + (s₁ : ℤ) := by
      simpa [B] using hminB
    have hleAB : A.max' hneA ≤ B.min' hneB := by
      rw [hmaxA, hminB']
      linarith [show (0 : ℤ) < (s₁ : ℤ) by exact_mod_cast hs₁_pos]
    have hneAB : (A ∪ B).Nonempty := hneA.mono Finset.subset_union_left
    have hEq : apChain a coeff (s₀ :: s₁ :: rest) = A ∪ B := rfl
    have hminAB : (apChain a coeff (s₀ :: s₁ :: rest)).min' (hEq ▸ hneAB) = a + (s₀ : ℤ) := by
      simp only [hEq]
      rw [min'_union_of_max'_le_min' hneA hneB hleAB, hminA]
    refine ⟨hEq ▸ hneAB, by simpa using hminAB, ?_⟩
    rw [List.head_cons, ← hminAB]
    exact Finset.min'_le_max' (apChain a coeff (s₀ :: s₁ :: rest)) (hEq ▸ hneAB)

/-- Every step `s ∈ steps` occurs as a consecutive gap in `A ∪ apChain a coeff steps`
starting at or above `a = A.max'`. -/
theorem apChain_exists_consecutive_of_mem_union {coeff : ℕ → ℕ} :
    ∀ (steps : List ℕ) {A : Finset ℤ} {a : ℤ} (ha : A.Nonempty), A.max' ha = a →
      (∀ s ∈ steps, 0 < s) → (∀ s ∈ steps, 1 ≤ coeff s) →
      ∀ s ∈ steps, ∃ x ∈ A ∪ apChain a coeff steps, ∃ y ∈ A ∪ apChain a coeff steps,
        a ≤ x ∧ x < y ∧ (∀ z ∈ A ∪ apChain a coeff steps, x < z → y ≤ z) ∧ y - x = (s : ℤ)
  | [], _, _, _, _, _, _, s, hs => absurd hs (by simp)
  | s₀ :: rest, A, a, ha, hmax, hpos, hcoeff, s, hs => by
    have hs₀_pos : 0 < s₀ := hpos s₀ (by simp)
    have hc₀ : 1 ≤ coeff s₀ := hcoeff s₀ (by simp)
    have hneC : (apChain a coeff (s₀ :: rest)).Nonempty := apChain_nonempty a coeff hc₀
    obtain ⟨hneC', hminC, _⟩ :=
      apChain_min'_le (s₀ :: rest) a (List.cons_ne_nil _ _) hpos hcoeff
    have hminC' : (apChain a coeff (s₀ :: rest)).min' hneC = a + (s₀ : ℤ) := by
      simpa using hminC
    rcases List.mem_cons.mp hs with h_eq | hs_rest
    · refine ⟨a, Finset.mem_union_left _ (hmax ▸ A.max'_mem ha),
        a + (s₀ : ℤ), Finset.mem_union_right _ (hminC' ▸ Finset.min'_mem _ hneC),
        le_rfl, ?_, ?_, by rw [h_eq]; ring⟩
      · linarith [show (0 : ℤ) < (s₀ : ℤ) by exact_mod_cast hs₀_pos]
      · intro z hz hxz
        rcases Finset.mem_union.mp hz with hzA | hzC
        · exact absurd hxz (not_lt_of_ge (hmax ▸ A.le_max' z hzA))
        · exact hminC' ▸ Finset.min'_le _ z hzC
    · let B₀ := apFinset a (s₀ : ℤ) 1 (coeff s₀)
      have hneB₀ : B₀.Nonempty := apFinset_nonempty hc₀
      have hmaxB₀ : B₀.max' hneB₀ = a + (s₀ : ℤ) * (coeff s₀ : ℤ) :=
        max'_apFinset (Int.natCast_nonneg s₀) hc₀
      have hleAB₀ : A.max' ha ≤ B₀.min' hneB₀ := by
        rw [hmax, min'_apFinset (Int.natCast_nonneg s₀) hc₀, Nat.cast_one]
        linarith [show (0 : ℤ) < (s₀ : ℤ) by exact_mod_cast hs₀_pos]
      let AB₀ := A ∪ B₀
      have hneAB₀ : AB₀.Nonempty := ha.mono Finset.subset_union_left
      have hmaxAB₀ : AB₀.max' hneAB₀ = a + (s₀ : ℤ) * (coeff s₀ : ℤ) := by
        rw [max'_union_of_max'_le_min' ha hneB₀ hleAB₀, hmaxB₀]
      have hih := apChain_exists_consecutive_of_mem_union rest hneAB₀ hmaxAB₀
        (fun t ht ↦ hpos t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hcoeff t (List.mem_cons_of_mem _ ht)) s hs_rest
      obtain ⟨x, hx, y, hy, hax, hxy, hcon, hdiff⟩ := hih
      have hunion : A ∪ apChain a coeff (s₀ :: rest) =
          AB₀ ∪ apChain (a + (s₀ : ℤ) * (coeff s₀ : ℤ)) coeff rest := by
        simp only [apChain_cons, AB₀, B₀, Finset.union_assoc]
      refine ⟨x, hunion ▸ hx, y, hunion ▸ hy, ?_, hxy, hunion ▸ hcon, hdiff⟩
      have ha_le : a ≤ a + (s₀ : ℤ) * (coeff s₀ : ℤ) := by
        have hnonneg : (0 : ℤ) ≤ (s₀ : ℤ) * (coeff s₀ : ℤ) := by positivity
        linarith
      exact ha_le.trans hax

/-! ### 4. Nested chain union builder for `IsDiffSet` -/

private lemma chain_subset_of_le {WSeq : ℕ → Finset ℤ}
    (hmono : ∀ n, WSeq n ⊆ WSeq (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    WSeq m ⊆ WSeq n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hmono n)

private lemma chain_lt_of_mem_of_notMem {WSeq : ℕ → Finset ℤ}
    (hmono : ∀ n, WSeq n ⊆ WSeq (n + 1))
    (hend : ∀ n, ∀ x ∈ WSeq n, ∀ y ∈ WSeq (n + 1), y ∉ WSeq n → x < y)
    {m n : ℕ} (hmn : m ≤ n) {x y : ℤ} (hx : x ∈ WSeq m) (hy : y ∈ WSeq n)
    (hy_not : y ∉ WSeq m) : x < y := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact absurd hy hy_not
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact absurd hy hy_not
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      by_cases hyn : y ∈ WSeq n
      · exact ih hmn' hyn
      · exact hend n x (chain_subset_of_le hmono hmn' hx) y hy hyn

/-- **Nested chain union builder**: if `WSeq : ℕ → Finset ℤ` is an increasing end-extending chain
of nonempty finite sets of nonnegative integers, each having consecutive gaps in `S`, and each
`s ∈ S` appears as a consecutive gap at or above `(WSeq n).max'` inside `WSeq (n + 1)`, then
`W = {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq n}` is an `S`-difference set. -/
theorem isDiffSet_iUnion_of_chain {S : Finset ℕ} (hS : S.Nonempty)
    (WSeq : ℕ → Finset ℤ) (hne : ∀ n, (WSeq n).Nonempty)
    (hnonneg : ∀ n, ∀ x ∈ WSeq n, 0 ≤ x)
    (hmono : ∀ n, WSeq n ⊆ WSeq (n + 1))
    (hend : ∀ n, ∀ x ∈ WSeq n, ∀ y ∈ WSeq (n + 1), y ∉ WSeq n → x < y)
    (hdiff : ∀ n, HasConsecutiveDiffsIn (WSeq n) S)
    (hinf : ∀ s ∈ S, ∀ n, ∃ x ∈ WSeq (n + 1), ∃ y ∈ WSeq (n + 1),
      (WSeq n).max' (hne n) ≤ x ∧ x < y ∧
      (∀ z ∈ WSeq (n + 1), x < z → y ≤ z) ∧ y - x = (s : ℤ)) :
    IsDiffSet S {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq n} := by
  let W : Set ℕ := {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq n}
  have hmax_lt_succ : ∀ n, (WSeq n).max' (hne n) < (WSeq (n + 1)).max' (hne (n + 1)) := by
    intro n
    obtain ⟨s₀, hs₀⟩ := hS
    obtain ⟨x, _, y, hy, hmax_le, hxy, _, _⟩ := hinf s₀ hs₀ n
    exact lt_of_lt_of_le (lt_of_le_of_lt hmax_le hxy) (Finset.le_max' _ y hy)
  have hmax_grow : ∀ N : ℕ, ∃ n : ℕ, (N : ℤ) ≤ (WSeq n).max' (hne n) := by
    intro N
    induction N with
    | zero =>
      obtain ⟨x, hx⟩ := hne 0
      exact ⟨0, (hnonneg 0 x hx).trans (Finset.le_max' _ x hx)⟩
    | succ N ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      have hlt := hmax_lt_succ n
      omega
  have hW_inf : W.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨n, hn⟩ := hmax_grow (N + 1)
    let m := (WSeq n).max' (hne n)
    have hm_mem : m ∈ WSeq n := Finset.max'_mem _ (hne n)
    have hm_nn : 0 ≤ m := hnonneg n m hm_mem
    refine ⟨m.toNat, ⟨n, ?_⟩, ?_⟩
    · simpa [Int.toNat_of_nonneg hm_nn] using hm_mem
    · omega
  refine isDiffSet_iff_consecutive.mpr ⟨hW_inf, ?_, ?_⟩
  · intro x ⟨nx, hnx⟩ y ⟨ny, hny⟩ hxy hcon
    let n := max nx ny
    have hx_n : (x : ℤ) ∈ WSeq n := chain_subset_of_le hmono (le_max_left nx ny) hnx
    have hy_n : (y : ℤ) ∈ WSeq n := chain_subset_of_le hmono (le_max_right nx ny) hny
    have hxy_z : (x : ℤ) < (y : ℤ) := by exact_mod_cast hxy
    have hcon_n : ∀ z ∈ WSeq n, (x : ℤ) < z → (y : ℤ) ≤ z := by
      intro z hz hxz
      have hz_nn : 0 ≤ z := hnonneg n z hz
      have hxz_nat : x < z.toNat := by omega
      have hz_mem : z.toNat ∈ W := ⟨n, by simpa [Int.toNat_of_nonneg hz_nn] using hz⟩
      have hy_le := hcon z.toNat hz_mem hxz_nat
      omega
    obtain ⟨s, hs, hsub⟩ := hdiff n (x : ℤ) hx_n (y : ℤ) hy_n hxy_z hcon_n
    have hsub_nat : y - x = s := by omega
    exact hsub_nat ▸ hs
  · intro s hs N
    obtain ⟨n, hn⟩ := hmax_grow N
    obtain ⟨x, hx, y, hy, hmax_le, hxy, hcon, hgap⟩ := hinf s hs n
    have hx_nn : 0 ≤ x := hnonneg (n + 1) x hx
    have hy_nn : 0 ≤ y := hnonneg (n + 1) y hy
    have hcon_W : ∀ z ∈ W, x.toNat < z → y.toNat ≤ z := by
      intro z ⟨nz, hnz⟩ hxz
      have hxz_z : x < (z : ℤ) := by omega
      by_cases hle : nz ≤ n + 1
      · have hz_mem : (z : ℤ) ∈ WSeq (n + 1) := chain_subset_of_le hmono hle hnz
        have hy_le := hcon (z : ℤ) hz_mem hxz_z
        omega
      · have hlt : n + 1 ≤ nz := Nat.le_of_not_ge hle
        by_cases hz_mem : (z : ℤ) ∈ WSeq (n + 1)
        · have hy_le := hcon (z : ℤ) hz_mem hxz_z
          omega
        · have hy_lt := chain_lt_of_mem_of_notMem hmono hend hlt hy hnz hz_mem
          omega
    refine ⟨x.toNat, ⟨n + 1, ?_⟩, y.toNat, ⟨n + 1, ?_⟩, ?_, ?_, hcon_W, ?_⟩
    · simpa [Int.toNat_of_nonneg hx_nn] using hx
    · simpa [Int.toNat_of_nonneg hy_nn] using hy
    · omega
    · omega
    · omega

end Papers.arxiv_2607_27059
