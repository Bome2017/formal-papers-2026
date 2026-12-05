module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_03351.LZFactorization

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substring Complexity and Multiplicative Sensitivities

This module formalizes the substring complexity `δ(S)`, Property `prop:delta_concatenation`
(`main.tex` lines 250--258), the lower bound `δ(S) ≤ z(S)`, and the definitions of worst-case
ratios and multiplicative sensitivities from Sections 2.2--2.3 of Shibata and Fujie
(`arXiv:2608.03351`).

## Main definitions

* `Papers.arxiv_2608_03351.substringsOfLength`,
  `Papers.arxiv_2608_03351.distinctSubstringsCount`: `d_k(S)`.
* `Papers.arxiv_2608_03351.substringComplexity`: `δ(S) = max_{k ≥ 1} d_k(S) / k`.
* `Papers.arxiv_2608_03351.worstCaseRatio`, `Papers.arxiv_2608_03351.dPre`,
  `Papers.arxiv_2608_03351.dSub`, `Papers.arxiv_2608_03351.revSens`,
  `Papers.arxiv_2608_03351.rotSens`: worst-case ratio and sensitivities.

## Main results

* `Papers.arxiv_2608_03351.delta_concatenation` (Property `prop:delta_concatenation`):
  `δ(UV) ≤ δ(U) + δ(V) + 1`.
* `Papers.arxiv_2608_03351.substringComplexity_mono_infix`: monotonicity under substrings.
* `Papers.arxiv_2608_03351.substringComplexity_reverse`: `δ(S^R) = δ(S)`.
* `Papers.arxiv_2608_03351.substringComplexity_le_lzSize`: `δ(S) ≤ z(S)`.
-/

public section

namespace Papers.arxiv_2608_03351

/-! ## Substring Complexity (`δ(S)`) -/

section SubstringComplexity

variable {α : Type*}

/-- The finset of distinct length-`k` substrings of `S` (empty when `k = 0` or `k > S.length`). -/
def substringsOfLength [DecidableEq α] (S : List α) (k : ℕ) : Finset (List α) :=
  if 1 ≤ k ∧ k ≤ S.length then
    (Finset.range (S.length + 1 - k)).image (fun i => (S.drop i).take k)
  else ∅

/-- Number `d_k(S)` of distinct substrings of length `k` occurring in `S`. -/
noncomputable def distinctSubstringsCount (S : List α) (k : ℕ) : ℕ := by
  classical exact (substringsOfLength S k).card

theorem distinctSubstringsCount_eq_card [DecidableEq α] (S : List α) (k : ℕ) :
    distinctSubstringsCount S k = (substringsOfLength S k).card := by
  unfold distinctSubstringsCount
  congr 1
  exact congrFun (congrFun (congrArg (@substringsOfLength α) (Subsingleton.elim _ _)) S) k

theorem substringsOfLength_eq_image [DecidableEq α] {S : List α} {k : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ S.length) :
    substringsOfLength S k =
      (Finset.range (S.length + 1 - k)).image (fun i => (S.drop i).take k) := by
  have hcond : 1 ≤ k ∧ k ≤ S.length := ⟨hk, hle⟩
  unfold substringsOfLength
  simp only [hcond, and_self, ↓reduceIte]

theorem substringsOfLength_eq_empty_of_gt [DecidableEq α] {S : List α} {k : ℕ}
    (hk : S.length < k) : substringsOfLength S k = ∅ := by
  have hcond : ¬ (1 ≤ k ∧ k ≤ S.length) := by omega
  unfold substringsOfLength
  simp only [hcond, ↓reduceIte]

theorem mem_substringsOfLength_iff [DecidableEq α] {S w : List α} {k : ℕ} (hk : 1 ≤ k) :
    w ∈ substringsOfLength S k ↔ w.length = k ∧ w <:+: S := by
  unfold substringsOfLength
  by_cases hle : k ≤ S.length
  · have hcond : 1 ≤ k ∧ k ≤ S.length := ⟨hk, hle⟩
    simp only [hcond, and_self, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨by rw [List.length_take, List.length_drop]; omega, ?_⟩
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    · rintro ⟨hwlen, ⟨s, t, rfl⟩⟩
      refine ⟨s.length, by simp; omega, ?_⟩
      rw [List.append_assoc, List.drop_left, ← hwlen, List.take_left]
  · have hcond : ¬ (1 ≤ k ∧ k ≤ S.length) := by omega
    simp only [hcond, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hwlen hinf
    exact hle (hwlen ▸ hinf.length_le)

theorem distinctSubstringsCount_zero (S : List α) : distinctSubstringsCount S 0 = 0 := by
  classical
  rw [distinctSubstringsCount_eq_card, substringsOfLength]
  simp

theorem distinctSubstringsCount_of_gt {S : List α} {k : ℕ} (hk : S.length < k) :
    distinctSubstringsCount S k = 0 := by
  classical
  rw [distinctSubstringsCount_eq_card, substringsOfLength]
  have hcond : ¬ (1 ≤ k ∧ k ≤ S.length) := by omega
  simp [hcond]

theorem one_le_distinctSubstringsCount_one {S : List α} (hS : S ≠ []) :
    1 ≤ distinctSubstringsCount S 1 := by
  classical
  rw [distinctSubstringsCount_eq_card]
  rcases List.exists_cons_of_ne_nil hS with ⟨a, r, rfl⟩
  have hmem : [a] ∈ substringsOfLength (a :: r) 1 := by
    rw [mem_substringsOfLength_iff le_rfl]
    exact ⟨rfl, ⟨[], r, rfl⟩⟩
  exact Finset.card_pos.mpr ⟨[a], hmem⟩

theorem distinctSubstringsCount_mono_infix {X Y : List α} (hXY : X <:+: Y) (k : ℕ) :
    distinctSubstringsCount X k ≤ distinctSubstringsCount Y k := by
  classical
  by_cases hk : 1 ≤ k
  · rw [distinctSubstringsCount_eq_card, distinctSubstringsCount_eq_card]
    refine Finset.card_le_card fun w hw => ?_
    rw [mem_substringsOfLength_iff hk] at hw ⊢
    exact ⟨hw.1, hw.2.trans hXY⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [distinctSubstringsCount_zero]

theorem distinctSubstringsCount_reverse (S : List α) (k : ℕ) :
    distinctSubstringsCount S.reverse k = distinctSubstringsCount S k := by
  classical
  by_cases hk : 1 ≤ k
  · rw [distinctSubstringsCount_eq_card, distinctSubstringsCount_eq_card]
    refine Finset.card_bij (fun w _ => w.reverse) ?_ ?_ ?_
    · intro w hw
      rw [mem_substringsOfLength_iff hk] at hw ⊢
      exact ⟨by simpa using hw.1, List.reverse_infix.mp (by simpa using hw.2)⟩
    · intro w₁ _ w₂ _ h
      exact List.reverse_injective h
    · intro w hw
      rw [mem_substringsOfLength_iff hk] at hw
      refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
      rw [mem_substringsOfLength_iff hk]
      exact ⟨by simpa using hw.1, List.reverse_infix.mp (by simpa using hw.2)⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [distinctSubstringsCount_zero]

theorem distinctSubstringsCount_append_le (U V : List α) {k : ℕ} (hk : 1 ≤ k) :
    distinctSubstringsCount (U ++ V) k ≤
      distinctSubstringsCount U k + distinctSubstringsCount V k + (k - 1) := by
  classical
  rw [distinctSubstringsCount_eq_card, distinctSubstringsCount_eq_card,
    distinctSubstringsCount_eq_card]
  by_cases hle : k ≤ (U ++ V).length
  · set crossIdx := (Finset.Ico (U.length + 1 - k) U.length).filter
      (fun i => i + k ≤ (U ++ V).length)
    set crossSet := crossIdx.image (fun i => ((U ++ V).drop i).take k)
    have hsub : substringsOfLength (U ++ V) k ⊆
        substringsOfLength U k ∪ substringsOfLength V k ∪ crossSet := by
      intro w hw
      have hcond : 1 ≤ k ∧ k ≤ (U ++ V).length := ⟨hk, hle⟩
      rw [substringsOfLength] at hw
      simp only [hcond, and_self, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      by_cases hiU : i + k ≤ U.length
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [mem_substringsOfLength_iff hk]
        have heq : ((U ++ V).drop i).take k = (U.drop i).take k := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        rw [heq]
        exact ⟨by rw [List.length_take, List.length_drop]; omega,
          (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
      · by_cases hiV : U.length ≤ i
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [mem_substringsOfLength_iff hk]
          have heq : ((U ++ V).drop i).take k = (V.drop (i - U.length)).take k := by
            rw [List.drop_append, List.drop_eq_nil_of_le hiV, List.nil_append]
          rw [heq]
          simp only [List.length_append] at hi
          exact ⟨by rw [List.length_take, List.length_drop]; omega,
            (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hcard_cross : crossSet.card ≤ k - 1 := by
      calc
        crossSet.card ≤ crossIdx.card := Finset.card_image_le
        _ ≤ (Finset.Ico (U.length + 1 - k) U.length).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = U.length - (U.length + 1 - k) := Nat.card_Ico _ _
        _ ≤ k - 1 := by omega
    calc
      (substringsOfLength (U ++ V) k).card
        ≤ (substringsOfLength U k ∪ substringsOfLength V k ∪ crossSet).card :=
          Finset.card_le_card hsub
      _ ≤ (substringsOfLength U k ∪ substringsOfLength V k).card + crossSet.card :=
          Finset.card_union_le _ _
      _ ≤ (substringsOfLength U k).card + (substringsOfLength V k).card + crossSet.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (substringsOfLength U k).card + (substringsOfLength V k).card + (k - 1) :=
          Nat.add_le_add_left hcard_cross _
  · have hcond : ¬ (1 ≤ k ∧ k ≤ (U ++ V).length) := by omega
    rw [substringsOfLength]
    simp only [hcond, ↓reduceIte, Finset.card_empty, Nat.zero_le]

/-- Substring complexity `δ(S) = max_{k ≥ 1} d_k(S) / k` (with `δ(ε) = 0`). -/
noncomputable def substringComplexity (S : List α) : ℝ :=
  if h : 1 ≤ S.length then
    (Finset.Icc 1 S.length).sup' (Finset.nonempty_Icc.mpr h)
      (fun k => (distinctSubstringsCount S k : ℝ) / (k : ℝ))
  else 0

theorem substringComplexity_nonneg (S : List α) : 0 ≤ substringComplexity S := by
  unfold substringComplexity
  split_ifs with h
  · exact le_trans (by positivity)
      (Finset.le_sup' (fun k => (distinctSubstringsCount S k : ℝ) / k)
        (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · exact le_rfl

theorem one_le_substringComplexity {S : List α} (hS : S ≠ []) :
    1 ≤ substringComplexity S := by
  have h1 : 1 ≤ S.length := List.length_pos_of_ne_nil hS
  unfold substringComplexity
  simp only [h1, ↓reduceDIte]
  have hd1 : (1 : ℝ) ≤ (distinctSubstringsCount S 1 : ℝ) := by
    exact_mod_cast one_le_distinctSubstringsCount_one hS
  have hle := Finset.le_sup' (fun k => (distinctSubstringsCount S k : ℝ) / k)
    (Finset.mem_Icc.mpr ⟨le_rfl, h1⟩)
  simp only [Nat.cast_one, div_one] at hle
  exact hd1.trans hle

theorem div_le_substringComplexity (S : List α) {k : ℕ} (hk : 1 ≤ k) :
    (distinctSubstringsCount S k : ℝ) / (k : ℝ) ≤ substringComplexity S := by
  by_cases hle : k ≤ S.length
  · have h1 : 1 ≤ S.length := hk.trans hle
    unfold substringComplexity
    simp only [h1, ↓reduceDIte]
    exact Finset.le_sup' (fun k => (distinctSubstringsCount S k : ℝ) / k)
      (Finset.mem_Icc.mpr ⟨hk, hle⟩)
  · rw [distinctSubstringsCount_of_gt (by omega)]
    simpa using substringComplexity_nonneg S

theorem distinctSubstringsCount_le_mul_substringComplexity (S : List α) (k : ℕ) :
    (distinctSubstringsCount S k : ℝ) ≤ (k : ℝ) * substringComplexity S := by
  by_cases hk : 1 ≤ k
  · have hkpos : (0 : ℝ) < k := by positivity
    have h := div_le_substringComplexity S hk
    rwa [div_le_iff₀ hkpos, mul_comm] at h
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [distinctSubstringsCount_zero]

theorem substringComplexity_le {S : List α} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, 1 ≤ k → k ≤ S.length → (distinctSubstringsCount S k : ℝ) / k ≤ M) :
    substringComplexity S ≤ M := by
  unfold substringComplexity
  split_ifs with h1
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact h k hk.1 hk.2
  · exact hM

theorem substringComplexity_mono_infix {X Y : List α} (hXY : X <:+: Y) :
    substringComplexity X ≤ substringComplexity Y := by
  refine substringComplexity_le (substringComplexity_nonneg Y) fun k hk _ => ?_
  calc
    (distinctSubstringsCount X k : ℝ) / k
      ≤ (distinctSubstringsCount Y k : ℝ) / k := by
        gcongr
        exact_mod_cast distinctSubstringsCount_mono_infix hXY k
    _ ≤ substringComplexity Y := div_le_substringComplexity Y hk

theorem substringComplexity_reverse (S : List α) :
    substringComplexity S.reverse = substringComplexity S := by
  apply le_antisymm
  · refine substringComplexity_le (substringComplexity_nonneg S) fun k hk _ => ?_
    rw [distinctSubstringsCount_reverse]
    exact div_le_substringComplexity S hk
  · refine substringComplexity_le (substringComplexity_nonneg S.reverse) fun k hk _ => ?_
    rw [← distinctSubstringsCount_reverse S k]
    exact div_le_substringComplexity S.reverse hk

/-- **Property `prop:delta_concatenation`** (`main.tex` lines 250--258):
For any two strings `U` and `V`, `δ(UV) ≤ δ(U) + δ(V) + 1`. -/
theorem delta_concatenation (U V : List α) :
    substringComplexity (U ++ V) ≤ substringComplexity U + substringComplexity V + 1 := by
  have hnonneg : 0 ≤ substringComplexity U + substringComplexity V + 1 := by
    linarith [substringComplexity_nonneg U, substringComplexity_nonneg V]
  refine substringComplexity_le hnonneg fun k hk _ => ?_
  have hkpos : (0 : ℝ) < k := by positivity
  have hnat := distinctSubstringsCount_append_le U V hk
  have hreal : (distinctSubstringsCount (U ++ V) k : ℝ) ≤
      (distinctSubstringsCount U k : ℝ) + (distinctSubstringsCount V k : ℝ) + (k : ℝ) := by
    have : distinctSubstringsCount (U ++ V) k ≤
        distinctSubstringsCount U k + distinctSubstringsCount V k + k := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hkpos]
  calc
    (distinctSubstringsCount (U ++ V) k : ℝ)
      ≤ (distinctSubstringsCount U k : ℝ) + (distinctSubstringsCount V k : ℝ) + (k : ℝ) := hreal
    _ ≤ (k : ℝ) * substringComplexity U + (k : ℝ) * substringComplexity V + (k : ℝ) := by
        linarith [distinctSubstringsCount_le_mul_substringComplexity U k,
          distinctSubstringsCount_le_mul_substringComplexity V k]
    _ = (substringComplexity U + substringComplexity V + 1) * (k : ℝ) := by ring

/-- Every length-`k` substring of `S` has its leftmost occurrence ending within `k` positions
of the start of some phrase of an LZ-like factorization, giving `d_k(S) ≤ k * z(S)`. -/
theorem distinctSubstringsCount_le_mul_lzSize (S : List α) (k : ℕ) :
    distinctSubstringsCount S k ≤ k * lzSize S := by
  classical
  by_cases hk : 1 ≤ k ∧ k ≤ S.length
  · rw [distinctSubstringsCount_eq_card, lzSize_eq_length_lzParse]
    set ws := lzParse S
    have hflat : ws.flatten = S := flatten_lzParse S
    have hlz : IsLZLike S ws := isLZLike_lzParse S
    set dom := Finset.range ws.length ×ˢ Finset.range k
    have hsub : substringsOfLength S k ⊆
        dom.image (fun p => (S.drop (phraseStart ws p.1 + p.2 + 1 - k)).take k) := by
      intro w hw
      have hex : ∃ j, j + k ≤ S.length ∧ (S.drop j).take k = w := by
        rw [substringsOfLength] at hw
        simp only [hk, and_self, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hw
        obtain ⟨j, hj, hjeq⟩ := hw
        exact ⟨j, by omega, hjeq⟩
      let j := Nat.find hex
      have hj_spec : j + k ≤ S.length ∧ (S.drop j).take k = w := Nat.find_spec hex
      have hj_min : ∀ j' < j, j' + k ≤ S.length → (S.drop j').take k ≠ w :=
        fun j' hlt hle h => Nat.find_min hex hlt ⟨hle, h⟩
      set e := j + k - 1
      have he_lt : e < ws.flatten.length := by rw [hflat]; omega
      obtain ⟨i, hi, he_lo, he_hi⟩ := exists_phrase_containing he_lt
      have hd_lt : e - phraseStart ws i < k := by
        by_contra hge
        have hbi_le_j : phraseStart ws i ≤ j := by omega
        have hlen_ge2 : 2 ≤ ws[i].length := by omega
        obtain ⟨s, hs_lt_b, hslice_eq⟩ := isLZLike_getElem_hasEarlierOcc hlz hi hlen_ge2
        set b := phraseStart ws i
        have hocc_earlier : (S.drop (s + (j - b))).take k = w := by
          rw [← hj_spec.2]
          have hw_in : (S.drop j).take k = (ws[i].drop (j - b)).take k := by
            rw [getElem_eq_take_drop_flatten ws hi, hflat, List.drop_take, List.take_take,
              List.drop_drop, Nat.min_eq_left (by omega)]
            have hcomm : b + (j - b) = j := by omega
            simp only [b, hcomm]
          rw [hw_in, ← hslice_eq, List.drop_take, List.take_take, List.drop_drop,
            Nat.min_eq_left (by omega)]
        exact hj_min (s + (j - b)) (by omega) (by omega) hocc_earlier
      refine Finset.mem_image.mpr ⟨(i, e - phraseStart ws i), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨hi, hd_lt⟩
      · have heq_idx : phraseStart ws i + (e - phraseStart ws i) + 1 - k = j := by omega
        rw [heq_idx, hj_spec.2]
    calc
      (substringsOfLength S k).card
        ≤ (dom.image (fun p => (S.drop (phraseStart ws p.1 + p.2 + 1 - k)).take k)).card :=
          Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = ws.length * k := by simp [dom]
      _ = k * ws.length := Nat.mul_comm _ _
  · by_cases hk0 : k = 0
    · subst hk0; simp [distinctSubstringsCount_zero]
    · rw [distinctSubstringsCount_of_gt (by omega)]
      exact Nat.zero_le _

/-- Fundamental lower bound: `δ(S) ≤ z(S)` for every string `S`. -/
theorem substringComplexity_le_lzSize (S : List α) :
    substringComplexity S ≤ (lzSize S : ℝ) := by
  refine substringComplexity_le (Nat.cast_nonneg _) fun k hk _ => ?_
  have hkpos : (0 : ℝ) < k := by positivity
  rw [div_le_iff₀ hkpos, mul_comm]
  exact_mod_cast distinctSubstringsCount_le_mul_lzSize S k

end SubstringComplexity

/-! ## Worst-Case Ratios and Multiplicative Sensitivities -/

section Sensitivities

variable {α : Type*}

/-- Worst-case ratio `Ratio_{f,g}(n) = max_{|S| = n} f(S) / g(S)` (Section 2.2). -/
noncomputable def worstCaseRatio (f g : List α → ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ S : List α, S.length = n ∧ r = f S / g S }

/-- Multiplicative sensitivity to prefix deletion `DPre_f(n)` (Section 2.3). -/
noncomputable def dPre (f : List α → ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ S T : List α, (S ++ T).length = n ∧ r = f T / f (S ++ T) }

/-- Multiplicative sensitivity to substring deletion `DSub_f(n)` (Section 2.3). -/
noncomputable def dSub (f : List α → ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ A B C : List α, (A ++ B ++ C).length = n ∧ r = f (A ++ C) / f (A ++ B ++ C) }

/-- Multiplicative sensitivity to string reversal `Rev_f(n)` (Section 2.3). -/
noncomputable def revSens (f : List α → ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ T : List α, T.length = n ∧ r = f T.reverse / f T }

/-- Multiplicative sensitivity to cyclic rotation `Rot_f(n)` (Section 2.3). -/
noncomputable def rotSens (f : List α → ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ S T : List α, (S ++ T).length = n ∧ r = f (T ++ S) / f (S ++ T) }

private theorem sSup_le_of_forall_mem {s : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r ∈ s, r ≤ M) : sSup s ≤ M := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hM

private theorem sSup_nonneg_of_forall_mem {s : Set ℝ} (h : ∀ r ∈ s, 0 ≤ r) : 0 ≤ sSup s := by
  by_cases hne : s.Nonempty
  · by_cases hbdd : BddAbove s
    · obtain ⟨r, hr⟩ := hne
      exact (h r hr).trans (le_csSup hbdd hr)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem worstCaseRatio_le {f g : List α → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ S : List α, S.length = n → f S / g S ≤ M) :
    worstCaseRatio f g n ≤ M :=
  sSup_le_of_forall_mem hM (by rintro _ ⟨S, hlen, rfl⟩; exact h S hlen)

theorem worstCaseRatio_nonneg {f g : List α → ℝ} (hf : ∀ S, 0 ≤ f S) (hg : ∀ S, 0 ≤ g S) (n : ℕ) :
    0 ≤ worstCaseRatio f g n :=
  sSup_nonneg_of_forall_mem (by rintro _ ⟨S, _, rfl⟩; exact div_nonneg (hf S) (hg S))

theorem le_worstCaseRatio {f g : List α → ℝ} {n : ℕ} {M : ℝ}
    (hbdd : ∀ S : List α, S.length = n → f S / g S ≤ M)
    {S : List α} (hlen : S.length = n) :
    f S / g S ≤ worstCaseRatio f g n :=
  le_csSup ⟨M, by rintro _ ⟨T, hT, rfl⟩; exact hbdd T hT⟩ ⟨S, hlen, rfl⟩

theorem dPre_le {f : List α → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ S T : List α, (S ++ T).length = n → f T / f (S ++ T) ≤ M) :
    dPre f n ≤ M :=
  sSup_le_of_forall_mem hM (by rintro _ ⟨S, T, hlen, rfl⟩; exact h S T hlen)

theorem dPre_nonneg {f : List α → ℝ} (hf : ∀ S, 0 ≤ f S) (n : ℕ) : 0 ≤ dPre f n :=
  sSup_nonneg_of_forall_mem (by rintro _ ⟨S, T, _, rfl⟩; exact div_nonneg (hf T) (hf _))

theorem le_dPre {f : List α → ℝ} {n : ℕ} {M : ℝ}
    (hbdd : ∀ S T : List α, (S ++ T).length = n → f T / f (S ++ T) ≤ M)
    {S T : List α} (hlen : (S ++ T).length = n) :
    f T / f (S ++ T) ≤ dPre f n :=
  le_csSup ⟨M, by rintro _ ⟨S', T', h', rfl⟩; exact hbdd S' T' h'⟩ ⟨S, T, hlen, rfl⟩

theorem dSub_le {f : List α → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A B C : List α, (A ++ B ++ C).length = n → f (A ++ C) / f (A ++ B ++ C) ≤ M) :
    dSub f n ≤ M :=
  sSup_le_of_forall_mem hM (by rintro _ ⟨A, B, C, hlen, rfl⟩; exact h A B C hlen)

theorem dSub_nonneg {f : List α → ℝ} (hf : ∀ S, 0 ≤ f S) (n : ℕ) : 0 ≤ dSub f n :=
  sSup_nonneg_of_forall_mem (by rintro _ ⟨A, B, C, _, rfl⟩; exact div_nonneg (hf _) (hf _))

theorem le_dSub {f : List α → ℝ} {n : ℕ} {M : ℝ}
    (hbdd : ∀ A B C : List α, (A ++ B ++ C).length = n → f (A ++ C) / f (A ++ B ++ C) ≤ M)
    {A B C : List α} (hlen : (A ++ B ++ C).length = n) :
    f (A ++ C) / f (A ++ B ++ C) ≤ dSub f n :=
  le_csSup ⟨M, by rintro _ ⟨A', B', C', h', rfl⟩; exact hbdd A' B' C' h'⟩ ⟨A, B, C, hlen, rfl⟩

theorem revSens_le {f : List α → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ T : List α, T.length = n → f T.reverse / f T ≤ M) :
    revSens f n ≤ M :=
  sSup_le_of_forall_mem hM (by rintro _ ⟨T, hlen, rfl⟩; exact h T hlen)

theorem revSens_nonneg {f : List α → ℝ} (hf : ∀ S, 0 ≤ f S) (n : ℕ) : 0 ≤ revSens f n :=
  sSup_nonneg_of_forall_mem (by rintro _ ⟨T, _, rfl⟩; exact div_nonneg (hf _) (hf _))

theorem le_revSens {f : List α → ℝ} {n : ℕ} {M : ℝ}
    (hbdd : ∀ T : List α, T.length = n → f T.reverse / f T ≤ M)
    {T : List α} (hlen : T.length = n) :
    f T.reverse / f T ≤ revSens f n :=
  le_csSup ⟨M, by rintro _ ⟨T', h', rfl⟩; exact hbdd T' h'⟩ ⟨T, hlen, rfl⟩

theorem rotSens_le {f : List α → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ S T : List α, (S ++ T).length = n → f (T ++ S) / f (S ++ T) ≤ M) :
    rotSens f n ≤ M :=
  sSup_le_of_forall_mem hM (by rintro _ ⟨S, T, hlen, rfl⟩; exact h S T hlen)

theorem rotSens_nonneg {f : List α → ℝ} (hf : ∀ S, 0 ≤ f S) (n : ℕ) : 0 ≤ rotSens f n :=
  sSup_nonneg_of_forall_mem (by rintro _ ⟨S, T, _, rfl⟩; exact div_nonneg (hf _) (hf _))

theorem le_rotSens {f : List α → ℝ} {n : ℕ} {M : ℝ}
    (hbdd : ∀ S T : List α, (S ++ T).length = n → f (T ++ S) / f (S ++ T) ≤ M)
    {S T : List α} (hlen : (S ++ T).length = n) :
    f (T ++ S) / f (S ++ T) ≤ rotSens f n :=
  le_csSup ⟨M, by rintro _ ⟨S', T', h', rfl⟩; exact hbdd S' T' h'⟩ ⟨S, T, hlen, rfl⟩

end Sensitivities

end Papers.arxiv_2608_03351
