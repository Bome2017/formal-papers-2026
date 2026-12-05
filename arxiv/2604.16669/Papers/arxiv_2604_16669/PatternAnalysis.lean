module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Stringology Based
   Cryptology", arXiv:2604.16669, https://arxiv.org/abs/2604.16669. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16669.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pattern Frequency Analysis and Algorithm 1 Correctness (`arXiv:2604.16669`)

Formal verification of sliding-window substring pattern extraction (`Algorithm 1`,
`main.tex:330–346`), probability-simplex normalization of empirical pattern
frequencies, and exact uniform-distribution expectation identities (§II.B, `main.tex:143–147`).

## Main results

- `algorithm1RawCounts_eq_patternFreq`, `algorithm1PatternExtraction_eq_normalizedPatternFreq`:
  Algorithm 1 computes the exact pattern occurrence count `f(P, S)` (Equations (2) and (5)) and
  normalized empirical frequency distribution.
- `sum_patternFreq_eq`, `isProbDist_normalizedPatternFreq`,
  `isProbDist_algorithm1PatternExtraction`: conservation of total window counts (`n - m + 1`) and
  simplex normalization of Algorithm 1's output.
- `empiricalPatternPMF`, `toReal_empiricalPatternPMF`: canonical `PMF (BitSeq m)` view of the
  normalized pattern frequency table.
- `card_bitSeq_substring_eq`, `uniform_window_match_prob`, `expected_patternFreq_uniform`,
  `expected_normalizedPatternFreq_uniform`: exact uniform expectation `E[f(P, S)] = (n - m + 1) *
  2^{-m}` and `E[f(P, S) / (n - m + 1)] = 2^{-m}` under `U_n` (§II.B, `main.tex:147`).
-/

public section

namespace Papers.arxiv_2604_16669

open scoped BigOperators

/-! ### Correctness of Algorithm 1 (`\label{alg:pattern}`, `main.tex:330–346`) -/

private lemma foldl_update_count {α β : Type*} [DecidableEq β] (f : α → β)
    (L : List α) (t : β → ℕ) (P : β) :
    L.foldl (fun tab i ↦ Function.update tab (f i) (tab (f i) + 1)) t P =
      t P + (L.filter fun i ↦ decide (f i = P)).length := by
  induction L generalizing t with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih]
    by_cases h : f a = P
    · simp only [h, Function.update_self, decide_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [Function.update_of_ne (Ne.symm h), decide_eq_false h, Bool.false_eq_true,
        ↓reduceIte]

/-- The sliding-window loop of Algorithm 1 (`\label{alg:pattern}`, `main.tex:330–340`) computes the
exact pattern occurrence count `f(P, S)` defined in Equations (2) and (5). -/
theorem algorithm1RawCounts_eq_patternFreq {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    algorithm1RawCounts hm S P = patternFreq hm P S := by
  rw [algorithm1RawCounts_eq_foldl, patternFreq_eq_card, foldl_update_count, zero_add]
  have hnodup : ((List.finRange (n - m + 1)).filter fun i ↦ decide (substring hm S i = P)).Nodup :=
    (List.nodup_finRange (n - m + 1)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- Algorithm 1 (`Stringology Pattern Extraction`, `main.tex:330–346`)
returns the exact normalized pattern frequency distribution `f(P, S) / (n - m + 1)`. -/
theorem algorithm1PatternExtraction_eq_normalizedPatternFreq {n m : ℕ} (hm : m ≤ n)
    (S : BitSeq n) :
    algorithm1PatternExtraction hm S = normalizedPatternFreq hm S := by
  funext P
  rw [algorithm1PatternExtraction_apply, normalizedPatternFreq_eq_div,
    algorithm1RawCounts_eq_patternFreq]

/-! ### Conservation of window counts and simplex normalization -/

/-- Summing `f(P, S)` over all `2^m` length-`m` binary patterns yields the total number of
sliding windows `n - m + 1`. -/
theorem sum_patternFreq_eq {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    ∑ P : BitSeq m, patternFreq hm P S = n - m + 1 := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := substring hm S)
    (s := (Finset.univ : Finset (Fin (n - m + 1))))
    (t := (Finset.univ : Finset (BitSeq m)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin, patternFreq_eq_card] using hfib.symm

/-- Every pattern occurs at most `n - m + 1` times in a length-`n` sequence. -/
theorem patternFreq_le_windows {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (S : BitSeq n) :
    patternFreq hm P S ≤ n - m + 1 := by
  rw [← sum_patternFreq_eq hm S]
  exact Finset.single_le_sum (f := fun Q ↦ patternFreq hm Q S) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ P)

/-- Normalized pattern frequencies are nonnegative. -/
theorem normalizedPatternFreq_nonneg {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    0 ≤ normalizedPatternFreq hm S P := by
  rw [normalizedPatternFreq_eq_div]
  positivity

/-- Normalized pattern frequencies are at most `1`. -/
theorem normalizedPatternFreq_le_one {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    normalizedPatternFreq hm S P ≤ 1 := by
  rw [normalizedPatternFreq_eq_div]
  have hpos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast patternFreq_le_windows hm P S

/-- Normalized pattern frequencies sum to `1` over all `P ∈ {0, 1}^m`. -/
theorem sum_normalizedPatternFreq_eq_one {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    ∑ P : BitSeq m, normalizedPatternFreq hm S P = 1 := by
  simp_rw [normalizedPatternFreq_eq_div, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_patternFreq_eq]
  have hne : ((n - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ hne

/-- The normalized pattern frequency table of any sequence `S ∈ {0, 1}^n` (`m ≤ n`) is a valid
probability distribution on `{0, 1}^m`. -/
theorem isProbDist_normalizedPatternFreq {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    IsProbDist (normalizedPatternFreq hm S) :=
  isProbDist_iff.mpr ⟨normalizedPatternFreq_nonneg hm S, sum_normalizedPatternFreq_eq_one hm S⟩

/-- The output of Algorithm 1 is a valid probability distribution on
`{0, 1}^m`. -/
theorem isProbDist_algorithm1PatternExtraction {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    IsProbDist (algorithm1PatternExtraction hm S) := by
  rw [algorithm1PatternExtraction_eq_normalizedPatternFreq]
  exact isProbDist_normalizedPatternFreq hm S

/-- Canonical `PMF (BitSeq m)` induced by the normalized sliding-window pattern frequencies of
a sequence `S ∈ {0, 1}^n` (`m ≤ n`). -/
noncomputable def empiricalPatternPMF {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) : PMF (BitSeq m) :=
  pmfOfFintype (fun P ↦ ENNReal.ofReal (normalizedPatternFreq hm S P)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ ↦ normalizedPatternFreq_nonneg hm S P),
      sum_normalizedPatternFreq_eq_one, ENNReal.ofReal_one]

/-- Real evaluation of `empiricalPatternPMF` recovers `normalizedPatternFreq`. -/
theorem toReal_empiricalPatternPMF {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    (empiricalPatternPMF hm S P).toReal = normalizedPatternFreq hm S P := by
  simp only [empiricalPatternPMF, pmfOfFintype_apply]
  exact ENNReal.toReal_ofReal (normalizedPatternFreq_nonneg hm S P)

/-! ### Exact uniform-distribution pattern expectations (§II.B, `main.tex:147`) -/

private def windowInsideEquiv {n m : ℕ} (hm : m ≤ n) (i : Fin (n - m + 1)) :
    Fin m ≃ { k : Fin n // i.val ≤ k.val ∧ k.val < i.val + m } where
  toFun j := ⟨⟨i.val + j.val, by omega⟩, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩⟩
  invFun k := ⟨k.1.val - i.val, by omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv k := by ext; dsimp; omega

private def substringFiberEquiv {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (i : Fin (n - m + 1)) :
    { S : BitSeq n // substring hm S i = P } ≃
      ({ k : Fin n // ¬ (i.val ≤ k.val ∧ k.val < i.val + m) } → Bool) where
  toFun S k := S.1 k.1
  invFun g :=
    ⟨fun k ↦ if h : i.val ≤ k.val ∧ k.val < i.val + m then P ⟨k.val - i.val, by omega⟩
      else g ⟨k, h⟩, by
      funext j
      rw [substring_apply]
      split_ifs with h
      · congr 1
        ext
        dsimp
        omega
      · exact absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩ h⟩
  left_inv S := by
    rcases S with ⟨S, hS⟩
    ext k
    dsimp only
    split_ifs with h
    · rw [← hS, substring_apply]
      congr 1
      ext
      dsimp
      omega
    · rfl
  right_inv g := by
    funext k
    dsimp only
    split_ifs with h
    · exact absurd h k.2
    · rfl

/-- Exactly `2^(n - m)` binary sequences of length `n` match a fixed pattern `P` of length `m` at
a fixed window position `i : Fin (n - m + 1)`. -/
theorem card_bitSeq_substring_eq {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (i : Fin (n - m + 1)) :
    (Finset.univ.filter fun S : BitSeq n ↦ substring hm S i = P).card = 2 ^ (n - m) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (substringFiberEquiv hm P i),
    Fintype.card_fun, Fintype.card_bool]
  have hinside : Fintype.card { k : Fin n // i.val ≤ k.val ∧ k.val < i.val + m } = m := by
    rw [← Fintype.card_congr (windowInsideEquiv hm i), Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < i.val + m)
  rw [Fintype.card_fin, hinside] at hcompl
  rw [hcompl]

/-- Under the uniform distribution `U_n` on `{0, 1}^n`, the probability that a fixed length-`m`
window `S_{i : i+m-1}` equals a specific pattern `P` is exactly `2^{-m}` (§II.B, `main.tex:147`). -/
theorem uniform_window_match_prob {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (i : Fin (n - m + 1)) :
    ∑ S : BitSeq n, (if substring hm S i = P then (uniformBitSeqPMF n S).toReal else 0) =
      ((2 : ℝ) ^ m)⁻¹ := by
  simp_rw [toReal_uniformBitSeqPMF_apply]
  rw [← Finset.sum_filter, Finset.sum_const, card_bitSeq_substring_eq hm P i, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow]
  field_simp

/-- Under `U_n`, the expected pattern occurrence count `E[f(P, S)]` of any fixed pattern `P` of
length `m` in a length-`n` sequence is exactly `(n - m + 1) * 2^{-m}` (§II.B, `main.tex:147`). -/
theorem expected_patternFreq_uniform {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) :
    ∑ S : BitSeq n, (uniformBitSeqPMF n S).toReal * (patternFreq hm P S : ℝ) =
      ((n - m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
  have hcard : ∀ S : BitSeq n,
      (patternFreq hm P S : ℝ) =
        ∑ i : Fin (n - m + 1), if substring hm S i = P then (1 : ℝ) else 0 := by
    intro S
    rw [patternFreq_eq_card, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n - m + 1),
      ∑ S : BitSeq n, (uniformBitSeqPMF n S).toReal * (if substring hm S i = P then (1 : ℝ) else 0)
        = ((2 : ℝ) ^ m)⁻¹ := by
    intro i
    rw [← uniform_window_match_prob hm P i]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hinner]
  simp

/-- Under `U_n`, the expected normalized pattern frequency `E[f(P, S) / (n - m + 1)]` of any fixed
length-`m` pattern `P` is exactly `2^{-m}` (§II.B, `main.tex:147`). -/
theorem expected_normalizedPatternFreq_uniform {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) :
    ∑ S : BitSeq n, (uniformBitSeqPMF n S).toReal * normalizedPatternFreq hm S P =
      ((2 : ℝ) ^ m)⁻¹ := by
  simp_rw [normalizedPatternFreq_eq_div, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, expected_patternFreq_uniform hm P, mul_right_comm]
  have hne : ((n - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, one_mul]

end Papers.arxiv_2604_16669
