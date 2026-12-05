module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Neural Stringology Based
   Cryptanalysis of EChaCha20", arXiv:2604.13289, https://arxiv.org/abs/2604.13289. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stringology Pattern Frequency Extraction and Uniform Randomness Expectations

Formalizes the stringology pattern occurrence frequency `f(P, S)` (Equation 5, `main.tex:328, 427`),
normalized `m`-gram feature extraction `Φ : {0,1}^n → ℝ^d` (`main.tex:318, 335, 342`), exact
correspondence with Knuth-Morris-Pratt (KMP) substring matching (`main.tex:77, 153, 218`), and the
exact `2 ^ (-m)` uniform pattern observation probability and expectation results
(`main.tex:250, 333, 430`) from `arXiv:2604.13289`.

## Main definitions

- `substringAt`: contiguous length-`m` substring `S_{i..i+m-1}` of a bitstring `S : BitString n`.
- `patternMatches`: the finite set of valid starting indices where pattern `P` occurs in `S`.
- `patternFreq`: the pattern occurrence count `f(P, S) = |{i | S_{i:i+m-1} = P}|` (Eq. 5).
- `normalizedPatternFreq`: normalized occurrence frequency `f(P, S) / (n - m + 1)`.
- `mGramFeatureMap`: the normalized `m`-gram frequency vector `BitString n → (Fin (2 ^ m) → ℝ)`.
- `windowMatchAdversary`: the random-window substring-match distinguisher for pattern `P`.

## Main results

- `patternFreq_eq_kmpMatchesList_length`: exact equality between `patternFreq P S` and the number
  of matches returned by `Cslib.Algorithms.Lean.KMP.kmpMatchesList`.
- `sum_patternFreq_eq`, `sum_normalizedPatternFreq_eq_one`: the `m`-gram frequencies partition all
  `n - m + 1` contiguous windows and normalize to a probability vector when `m ≤ n`.
- `uniform_map_substringAt`: every length-`m` window of a uniform `n`-bit string is uniformly
  distributed over `BitString m`.
- `prob_substringAt_eq_uniform`: under `U_n`, any pattern `P ∈ {0,1}^m` matches a fixed window
  with exact probability `2 ^ (-m)`.
- `expected_patternFreq_uniform`, `expected_normalizedPatternFreq_uniform`: under `U_n` with
  `m ≤ n`, the expected occurrence count is `(n - m + 1) * 2 ^ (-m)` and the expected normalized
  frequency is exactly `2 ^ (-m)`.
- `abs_expected_normalizedPatternFreq_sub_le_dist`, `advantage_windowMatchAdversary`: any deviation
  of a keystream distribution's expected normalized `m`-gram frequency from `2 ^ (-m)` is both
  realized by `windowMatchAdversary` and bounded above by statistical distance from `U_n`.
-/

public section

namespace Papers.arxiv_2604_13289

open Cslib Cslib.Crypto.PRG Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

/-- The contiguous length-`m` substring `S_{i..i+m-1}` of `S : BitString n` starting at index `i`
(`main.tex:328, 427`). -/
def substringAt {m n : ℕ} (S : BitString n) (i : ℕ) (h : i + m ≤ n) : BitString m :=
  fun j => S ⟨i + j.val, by omega⟩

/-- Coordinate evaluation of `substringAt`. -/
@[simp]
theorem substringAt_apply {m n : ℕ} (S : BitString n) (i : ℕ) (h : i + m ≤ n) (j : Fin m) :
    substringAt S i h j = S ⟨i + j.val, by omega⟩ := by
  rfl

/-- The finite set of valid starting positions `i ∈ {0, ..., n}` where `P` occurs as a contiguous
substring of `S` (`main.tex:328`). -/
def patternMatches {m n : ℕ} (P : BitString m) (S : BitString n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => ∃ h : i.val + m ≤ n, substringAt S i.val h = P

/-- The occurrence frequency `f(P, S) = |{ i | S_{i:i+m-1} = P }|` of pattern `P ∈ {0,1}^m` in
keystream `S ∈ {0,1}^n` (Equation 5, `main.tex:328, 427`). -/
def patternFreq {m n : ℕ} (P : BitString m) (S : BitString n) : ℕ :=
  (patternMatches P S).card

/-- Normalized `m`-gram occurrence frequency `f(P, S) / (n - m + 1)` over the `n - m + 1`
contiguous length-`m` windows of `S` (`main.tex:335, 342, 346`). -/
noncomputable def normalizedPatternFreq {m n : ℕ} (P : BitString m) (S : BitString n) : ℝ :=
  (patternFreq P S : ℝ) / ((n - m + 1 : ℕ) : ℝ)

/-- Normalized `m`-gram feature extraction map `Φ : {0,1}^n → ℝ^(2^m)` indexing all `2 ^ m`
length-`m` patterns via `Cslib.BitString.equivFin m` (`main.tex:318, 335, 342`). -/
noncomputable def mGramFeatureMap (m n : ℕ) (S : BitString n) : Fin (2 ^ m) → ℝ :=
  fun idx => normalizedPatternFreq ((BitString.equivFin m).symm idx) S

/-- Coordinate evaluation of `mGramFeatureMap` at a pattern index. -/
theorem mGramFeatureMap_apply (m n : ℕ) (S : BitString n) (idx : Fin (2 ^ m)) :
    mGramFeatureMap m n S idx = normalizedPatternFreq ((BitString.equivFin m).symm idx) S := by
  rfl

/-- Membership characterization for `patternMatches`. -/
theorem mem_patternMatches_iff {m n : ℕ} (P : BitString m) (S : BitString n)
    (i : Fin (n + 1)) :
    i ∈ patternMatches P S ↔ ∃ h : i.val + m ≤ n, substringAt S i.val h = P := by
  simp [patternMatches]

/-- When `m > n`, no pattern of length `m` can match inside a string of length `n`. -/
theorem patternFreq_eq_zero_of_lt {m n : ℕ} (h : n < m) (P : BitString m) (S : BitString n) :
    patternFreq P S = 0 := by
  dsimp only [patternFreq]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_patternMatches_iff] at hi
  rcases hi with ⟨hle, _⟩
  omega

/-- Equivalent window-indexed expression for `patternFreq` when `m ≤ n`. -/
theorem patternFreq_eq_card_fin {m n : ℕ} (hmn : m ≤ n) (P : BitString m) (S : BitString n) :
    patternFreq P S =
      (Finset.univ.filter fun i : Fin (n - m + 1) =>
        substringAt S i.val (by omega) = P).card := by
  dsimp only [patternFreq]
  refine Finset.card_bij (fun i hi => ⟨i.val, by
    rw [mem_patternMatches_iff] at hi
    rcases hi with ⟨hle, _⟩
    omega⟩) ?_ ?_ ?_
  · intro i hi
    rw [mem_patternMatches_iff] at hi
    rcases hi with ⟨hle, hsub⟩
    simpa using hsub
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
    rw [mem_patternMatches_iff]
    exact ⟨by dsimp only; omega, hj⟩

/-- When `m ≤ n`, `patternFreq P S` is bounded above by the number of windows `n - m + 1`. -/
theorem patternFreq_le {m n : ℕ} (hmn : m ≤ n) (P : BitString m) (S : BitString n) :
    patternFreq P S ≤ n - m + 1 := by
  rw [patternFreq_eq_card_fin hmn]
  simpa using Finset.card_le_univ
    (Finset.univ.filter fun i : Fin (n - m + 1) => substringAt S i.val (by omega) = P)

/-- Summing `patternFreq P S` over all patterns `P ∈ {0,1}^m` yields the total number of windows
`n - m + 1` whenever `m ≤ n`. -/
theorem sum_patternFreq_eq {m n : ℕ} (hmn : m ≤ n) (S : BitString n) :
    ∑ P : BitString m, patternFreq P S = n - m + 1 := by
  simp_rw [patternFreq_eq_card_fin hmn, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n - m + 1),
      ∑ P : BitString m, (if substringAt S i.val (by omega) = P then 1 else 0) = 1 := by
    intro i
    simp
  simp [hinner]

/-- Normalized pattern frequency is nonnegative. -/
theorem normalizedPatternFreq_nonneg {m n : ℕ} (P : BitString m) (S : BitString n) :
    0 ≤ normalizedPatternFreq P S := by
  dsimp only [normalizedPatternFreq]
  positivity

/-- Normalized pattern frequency is at most `1` whenever `m ≤ n`. -/
theorem normalizedPatternFreq_le_one {m n : ℕ} (hmn : m ≤ n) (P : BitString m)
    (S : BitString n) :
    normalizedPatternFreq P S ≤ 1 := by
  dsimp only [normalizedPatternFreq]
  have hpos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast patternFreq_le hmn P S

/-- Normalized pattern frequency equals `1` iff every length-`m` window of `S` matches `P`. -/
theorem normalizedPatternFreq_eq_one_iff {m n : ℕ} (hmn : m ≤ n) (P : BitString m)
    (S : BitString n) :
    normalizedPatternFreq P S = 1 ↔
      ∀ i : Fin (n - m + 1), substringAt S i.val (by omega) = P := by
  have hpos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
  rw [normalizedPatternFreq, div_eq_one_iff_eq hpos.ne', Nat.cast_inj,
    patternFreq_eq_card_fin hmn]
  have hcard :
      (Finset.univ.filter fun i : Fin (n - m + 1) => substringAt S i.val (by omega) = P).card =
        (Finset.univ : Finset (Fin (n - m + 1))).card ↔
      ∀ i : Fin (n - m + 1), substringAt S i.val (by omega) = P := by
    rw [Finset.card_filter_eq_iff]
    simp
  simpa using hcard

/-- Normalized `m`-gram frequencies sum to `1` over all `P ∈ {0,1}^m` whenever `m ≤ n`. -/
theorem sum_normalizedPatternFreq_eq_one {m n : ℕ} (hmn : m ≤ n) (S : BitString n) :
    ∑ P : BitString m, normalizedPatternFreq P S = 1 := by
  dsimp only [normalizedPatternFreq]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_patternFreq_eq hmn]
  have hne : ((n - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact div_self hne

/-- The `m`-gram feature vector coordinates sum to `1` whenever `m ≤ n`. -/
theorem sum_mGramFeatureMap_eq_one {m n : ℕ} (hmn : m ≤ n) (S : BitString n) :
    ∑ idx : Fin (2 ^ m), mGramFeatureMap m n S idx = 1 := by
  dsimp only [mGramFeatureMap]
  rw [Equiv.sum_comp (BitString.equivFin m).symm (fun P => normalizedPatternFreq P S)]
  exact sum_normalizedPatternFreq_eq_one hmn S

/-- Exact equivalence between `patternFreq P S` (Equation 5, `main.tex:328`) and the match count
computed by the Knuth-Morris-Pratt algorithm `Cslib.Algorithms.Lean.KMP.kmpMatchesList`
(`main.tex:77, 153, 218`). -/
theorem patternFreq_eq_kmpMatchesList_length {m n : ℕ} (P : BitString m) (S : BitString n) :
    patternFreq P S =
      (Cslib.Algorithms.Lean.KMP.kmpMatchesList (List.ofFn P) (List.ofFn S)).length := by
  classical
  have hnodup := Cslib.Algorithms.Lean.KMP.nodup_kmpMatchesList (List.ofFn P) (List.ofFn S)
  rw [← List.toFinset_card_of_nodup hnodup]
  dsimp only [patternFreq]
  rw [← Finset.card_image_of_injective (patternMatches P S) Fin.val_injective]
  congr 1
  ext s
  simp only [Finset.mem_image, mem_patternMatches_iff, List.mem_toFinset,
    Cslib.Algorithms.Lean.KMP.mem_kmpMatchesList_iff, List.length_ofFn]
  constructor
  · rintro ⟨i, ⟨hle, hsub⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, List.length_drop]
      omega
    · intro j hj1 hj2
      simp only [List.length_ofFn] at hj1
      have hsub_j : S ⟨i.val + j, by omega⟩ = P ⟨j, hj1⟩ := by
        simpa [substringAt] using congrFun hsub ⟨j, hj1⟩
      simp [hsub_j]
  · rintro ⟨hs, hpref⟩
    have hlen : m ≤ n - s := by
      have h := hpref.length_le
      simpa [List.length_ofFn, List.length_drop] using h
    have hle : s + m ≤ n := by omega
    refine ⟨⟨s, by omega⟩, ⟨hle, ?_⟩, rfl⟩
    funext j
    have hget := List.IsPrefix.getElem hpref (i := j.val) (by simp)
    simpa [substringAt] using hget.symm

private def windowIndexEquiv {m n : ℕ} (i : ℕ) (h : i + m ≤ n) :
    Fin n ≃ Fin m ⊕ (Fin i ⊕ Fin (n - (i + m))) where
  toFun k :=
    if hk1 : k.val < i then
      Sum.inr (Sum.inl ⟨k.val, hk1⟩)
    else if hk2 : k.val < i + m then
      Sum.inl ⟨k.val - i, by omega⟩
    else
      Sum.inr (Sum.inr ⟨k.val - (i + m), by omega⟩)
  invFun
    | Sum.inl j => ⟨i + j.val, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨j.val, by omega⟩
    | Sum.inr (Sum.inr j) => ⟨i + m + j.val, by omega⟩
  left_inv k := by
    dsimp only
    split_ifs with hk1 hk2
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    dsimp only
    rcases x with j | (j | j)
    · have h1 : ¬ (i + j.val < i) := by omega
      have h2 : i + j.val < i + m := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · simp only [j.isLt, ↓reduceDIte]
    · have h1 : ¬ (i + m + j.val < i) := by omega
      have h2 : ¬ (i + m + j.val < i + m) := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega))

private def bitStringWindowEquiv {m n : ℕ} (i : ℕ) (h : i + m ≤ n) :
    BitString n ≃ BitString m × (BitString i × BitString (n - (i + m))) where
  toFun S :=
    (substringAt S i h,
      (fun j => S ⟨j.val, by omega⟩, fun j => S ⟨i + m + j.val, by omega⟩))
  invFun p k :=
    match windowIndexEquiv i h k with
    | Sum.inl j => p.1 j
    | Sum.inr (Sum.inl j) => p.2.1 j
    | Sum.inr (Sum.inr j) => p.2.2 j
  left_inv S := by
    funext k
    dsimp only [windowIndexEquiv, substringAt, Equiv.coe_fn_mk]
    split_ifs with hk1 hk2
    · rfl
    · exact congrArg S (Fin.ext (by dsimp only; omega))
    · exact congrArg S (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      have h1 : ¬ (i + j.val < i) := by omega
      have h2 : i + j.val < i + m := by omega
      dsimp only [substringAt, windowIndexEquiv, Equiv.coe_fn_mk]
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg a (Fin.ext (by dsimp only; omega))
    · funext j
      dsimp only [windowIndexEquiv, Equiv.coe_fn_mk]
      simp only [j.isLt, ↓reduceDIte]
    · funext j
      have h1 : ¬ (i + m + j.val < i) := by omega
      have h2 : ¬ (i + m + j.val < i + m) := by omega
      dsimp only [windowIndexEquiv, Equiv.coe_fn_mk]
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg c (Fin.ext (by dsimp only; omega))

/-- Every contiguous length-`m` window of a uniformly random `n`-bit string `S ← U_n` is uniformly
distributed over `BitString m` (`main.tex:250, 333, 430`). -/
theorem uniform_map_substringAt {m n : ℕ} (i : ℕ) (h : i + m ≤ n) :
    (uniformOfFintype (BitString n)).map (fun S => substringAt S i h) =
      uniformOfFintype (BitString m) := by
  have hcomp :
      (fun S : BitString n => substringAt S i h) =
        Prod.fst ∘ (bitStringWindowEquiv i h) := rfl
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv]
  rw [← uniformOfFintype_prod (BitString m) (BitString i × BitString (n - (i + m)))]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ a : BitString m,
      (uniformOfFintype (BitString i × BitString (n - (i + m)))).map (fun _ => a) =
        PMF.pure a := fun a => by
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hba : b = a
    · subst hba
      simpa using (uniformOfFintype (BitString i × BitString (n - (i + m)))).tsum_coe
    · simp [hba]
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- For a uniformly random `n`-bit sequence `S ← U_n`, any fixed pattern `P ∈ {0,1}^m` occurs at
valid window position `i` with exact probability `2 ^ (-m)` (`main.tex:250, 333, 430`). -/
theorem prob_substringAt_eq_uniform {m n : ℕ} (P : BitString m) (i : ℕ) (h : i + m ≤ n) :
    ((uniformOfFintype (BitString n)).map
      (fun S => decide (substringAt S i h = P)) true).toReal =
      ((2 : ℝ) ^ m)⁻¹ := by
  have hcomp :
      (fun S : BitString n => decide (substringAt S i h = P)) =
        (fun Q : BitString m => decide (Q = P)) ∘ (fun S => substringAt S i h) := rfl
  rw [hcomp, ← PMF.map_comp, uniform_map_substringAt i h, PMF.map_apply]
  rw [tsum_eq_single P]
  · simp [uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
  · intro Q hQ
    simp [hQ]

/-- Expected pattern occurrence count under `U_n`: for every `m ≤ n` and every pattern
`P ∈ {0,1}^m`, `E_{S ← U_n}[f(P, S)] = (n - m + 1) * 2 ^ (-m)` (`main.tex:250, 328-335`). -/
theorem expected_patternFreq_uniform {m n : ℕ} (hmn : m ≤ n) (P : BitString m) :
    ∑ S : BitString n, (uniformOfFintype (BitString n) S).toReal * (patternFreq P S : ℝ) =
      ((n - m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
  have hfreq : ∀ S : BitString n,
      (patternFreq P S : ℝ) =
        ∑ i : Fin (n - m + 1), if substringAt S i.val (by omega) = P then (1 : ℝ) else 0 := by
    intro S
    rw [patternFreq_eq_card_fin hmn, Finset.card_filter]
    simp
  simp_rw [hfreq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hwindow : ∀ i : Fin (n - m + 1),
      ∑ S : BitString n,
        (uniformOfFintype (BitString n) S).toReal *
          (if substringAt S i.val (by omega) = P then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ m)⁻¹ := by
    intro i
    have hprob := prob_substringAt_eq_uniform P i.val (by omega : i.val + m ≤ n)
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun S _ => by split_ifs <;> simp] at hprob
    rw [← hprob]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases heq : substringAt S i.val (by omega) = P <;> simp [heq]
  simp_rw [hwindow]
  simp

/-- Expected normalized pattern frequency under `U_n`: for every `m ≤ n` and every pattern
`P ∈ {0,1}^m`, `E_{S ← U_n}[f(P, S) / (n - m + 1)] = 2 ^ (-m)` (`main.tex:250, 333, 430`). -/
theorem expected_normalizedPatternFreq_uniform {m n : ℕ} (hmn : m ≤ n) (P : BitString m) :
    ∑ S : BitString n,
      (uniformOfFintype (BitString n) S).toReal * normalizedPatternFreq P S =
      ((2 : ℝ) ^ m)⁻¹ := by
  dsimp only [normalizedPatternFreq]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, expected_patternFreq_uniform hmn P]
  have hne : ((n - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hne]

/-- Any deviation of a keystream distribution's expected normalized `m`-gram frequency from
`2 ^ (-m)` is bounded above by its statistical distance from `U_n` (`main.tex:250, 333`). -/
theorem abs_expected_normalizedPatternFreq_sub_le_dist {m n : ℕ} (hmn : m ≤ n)
    (P : BitString m) (D : PMF (BitString n)) :
    |(∑ S : BitString n, (D S).toReal * normalizedPatternFreq P S) - ((2 : ℝ) ^ m)⁻¹| ≤
      dist D (uniformOfFintype (BitString n)) := by
  have hscore : ∀ S : BitString n, |normalizedPatternFreq P S - 1 / 2| ≤ 1 / 2 := by
    intro S
    have h0 := normalizedPatternFreq_nonneg P S
    have h1 := normalizedPatternFreq_le_one hmn P S
    rw [abs_le]
    constructor <;> linarith
  have hbound := Cslib.Probability.PMF.abs_sum_mul_sub_le D (uniformOfFintype (BitString n))
    (fun S => normalizedPatternFreq P S - 1 / 2) hscore
  have hsumD : ∑ S : BitString n, (D S).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← D.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun S _ => D.apply_ne_top S]
  have hsumU : ∑ S : BitString n, (uniformOfFintype (BitString n) S).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← (uniformOfFintype (BitString n)).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun S _ => (uniformOfFintype (BitString n)).apply_ne_top S]
  have hlhs :
      (∑ S : BitString n, (D S).toReal * (normalizedPatternFreq P S - 1 / 2)) -
        (∑ S : BitString n,
          (uniformOfFintype (BitString n) S).toReal * (normalizedPatternFreq P S - 1 / 2)) =
      (∑ S : BitString n, (D S).toReal * normalizedPatternFreq P S) - ((2 : ℝ) ^ m)⁻¹ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumD, hsumU]
    rw [expected_normalizedPatternFreq_uniform hmn P]
    ring
  rw [hlhs] at hbound
  linarith

/-- Concrete stringology adversary that samples a uniform length-`m` window of `S` and tests
whether it matches pattern `P`. -/
noncomputable def windowMatchAdversary {m n : ℕ} (hmn : m ≤ n) (P : BitString m) :
    Adversary (BitString n) :=
  fun S =>
    (uniformOfFintype (Fin (n - m + 1))).map fun i => decide (substringAt S i.val (by omega) = P)

/-- On any fixed keystream `S`, `windowMatchAdversary hmn P` accepts with probability equal to
`normalizedPatternFreq P S`. -/
theorem windowMatchAdversary_apply_true {m n : ℕ} (hmn : m ≤ n) (P : BitString m)
    (S : BitString n) :
    (windowMatchAdversary hmn P S true).toReal = normalizedPatternFreq P S := by
  dsimp only [windowMatchAdversary, normalizedPatternFreq]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ => by split_ifs <;> simp]
  rw [patternFreq_eq_card_fin hmn, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases heq : substringAt S i.val (by omega) = P
  · simp only [heq, decide_true, ↓reduceIte, uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_one, one_div]
  · simp [heq]

/-- The distinguishing advantage of `windowMatchAdversary hmn P` on any generator `G` equals the
exact deviation of `G`'s expected normalized `m`-gram frequency from `2 ^ (-m)`
(`main.tex:250, 333`). -/
theorem advantage_windowMatchAdversary {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {m n : ℕ} (hmn : m ≤ n) (P : BitString m) (G : Generator Seed (BitString n)) :
    G.advantage (windowMatchAdversary hmn P) =
      |(∑ S : BitString n, (G.outputDist S).toReal * normalizedPatternFreq P S) -
        ((2 : ℝ) ^ m)⁻¹| := by
  have hreal :
      (G.realExperiment (windowMatchAdversary hmn P) true).toReal =
        ∑ S : BitString n, (G.outputDist S).toReal * normalizedPatternFreq P S := by
    change ((G.outputDist.bind (windowMatchAdversary hmn P)) true).toReal = _
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun S _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.toReal_mul, windowMatchAdversary_apply_true hmn P S]
  have hideal :
      (Generator.idealExperiment (windowMatchAdversary hmn P) true).toReal =
        ((2 : ℝ) ^ m)⁻¹ := by
    change (((uniformOfFintype (BitString n)).bind (windowMatchAdversary hmn P)) true).toReal = _
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun S _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, windowMatchAdversary_apply_true hmn P]
    exact expected_normalizedPatternFreq_uniform hmn P
  change |(G.realExperiment (windowMatchAdversary hmn P) true).toReal -
    (Generator.idealExperiment (windowMatchAdversary hmn P) true).toReal| = _
  rw [hreal, hideal]

end Papers.arxiv_2604_13289
