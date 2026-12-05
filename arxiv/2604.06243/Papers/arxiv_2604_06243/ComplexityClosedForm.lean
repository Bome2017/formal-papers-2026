module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06243.Composition
public import Papers.arxiv_2604_06243.Synchronization

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Computability.AutomaticSequence.Kernel

/-!
# The Thue-Morse Transform: Automaticity of Corrections and Closed-Form Complexities

This module formalizes the `2`-automaticity of the correction functions `correctionFn m` (`c_m`,
Section 4) and Section 6.2 of Benoit Cloitre's *The Thue-Morse Transform* (`arXiv:2604.06243`),
establishing the initial seed complexity of `derivWord (2 ^ k)`, the closed-form factor complexity
for primary levels `m = 2 ^ k`, the Layman sequence specialization (`m = 2`), and the complete
complexity description (seed and recurrence) for `m = 3`.

## Main declarations

- `isAutomatic_correctionFn_zero`, `isAutomatic_correctionFn`: `2`-automaticity of `correctionFn m`
  for `m = 0` and every `m ≥ 1` via finiteness of the `2`-kernel.
- `derivComplexity_two_pow_le`, `derivComplexity_two_pow_gt`: exact initial complexity `q_m(L)` of
  `derivWord (2 ^ k)` for `1 ≤ L ≤ B` and `B < L ≤ 2B - 1`, where `B = 2 ^ (2 ^ k)`.
- `derivComplexity_two_pow_first_branch`, `derivComplexity_two_pow_second_branch`: closed-form
  derivative complexity on all dyadic-power regimes `B ^ (i + 1) < L ≤ B ^ (i + 2)`.
- `wordComplexity_two_pow_initial`, `wordComplexity_two_pow_first_branch`,
  `wordComplexity_two_pow_second_branch`, `intCast_wordComplexity_two_pow`: closed-form factor
  complexity `p_m(n)` for `m = 2 ^ k` (in `ℕ` and `ℤ`).
- `wordComplexity_two_initial`, `wordComplexity_two_first_branch`,
  `wordComplexity_two_second_branch`, `wordComplexity_two_first_values`: specialization to the
  Layman sequence (`m = 2`, `B = 4`) and its first `12` values.
- `wordComplexity_three_recurrence_zero`, `wordComplexity_three_recurrence_pos`,
  `wordComplexity_three_seed`, `wordComplexity_three_32`: complete complexity recurrence, exact
  `31`-value seed `p_3(1), ..., p_3(31)`, and `p_3(32) = 94` for `m = 3` (`B = 16`).

## Source correspondence

- Section 4 (`\label{sec:composition}`, line 604): `isAutomatic_correctionFn_zero`,
  `isAutomatic_correctionFn`.
- Section 6.2 (`\label{subsec:initial-values}`, lines 1611–1862):
  - `\label{prop:delta-initial-complexity}`: `derivComplexity_two_pow_le`,
    `derivComplexity_two_pow_gt`.
  - `\label{cor:primary-closed-complexity}`: `derivComplexity_two_pow_first_branch`,
    `derivComplexity_two_pow_second_branch`, `wordComplexity_two_pow_initial`,
    `wordComplexity_two_pow_first_branch`, `wordComplexity_two_pow_second_branch`,
    `intCast_wordComplexity_two_pow`.
  - `\label{ex:complexity-a2}`: `wordComplexity_two_initial`, `wordComplexity_two_first_branch`,
    `wordComplexity_two_second_branch`, `wordComplexity_two_first_values`.
  - `\label{ex:m3-complete}`: `wordComplexity_three_recurrence_zero`,
    `wordComplexity_three_recurrence_pos`, `wordComplexity_three_seed`, `wordComplexity_three_32`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### 2-Automaticity of the correction functions -/

/-- The trivial correction function `correctionFn 0` is `2`-automatic. -/
theorem isAutomatic_correctionFn_zero : TauCeti.IsAutomatic 2 (correctionFn 0) := by
  rw [TauCeti.isAutomatic_iff_finite_kernel le_rfl]
  have heq : correctionFn 0 = fun _ ↦ false := funext correctionFn_zero_left
  rw [heq, TauCeti.kernel_const]
  exact Set.finite_singleton _

/-- Every correction function `correctionFn m` (`1 ≤ m`) is `2`-automatic. -/
theorem isAutomatic_correctionFn {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.IsAutomatic 2 (correctionFn m) := by
  rw [TauCeti.isAutomatic_iff_finite_kernel le_rfl]
  have hK : (TauCeti.kernel 2 (orbit m)).Finite := (isAutomatic_orbit hm).finite_kernel
  rcases Nat.even_or_odd m with heven | hodd
  · refine hK.subset (TauCeti.kernel_subset ?_)
    rw [TauCeti.mem_kernel]
    refine ⟨2, 0, by decide, funext fun n ↦ ?_⟩
    simpa [Nat.mul_comm] using correctionFn_even hm heven n
  · refine ((hK.prod hK).image fun p n ↦ xor (p.1 n) (p.2 n)).subset ?_
    intro b hb
    rw [TauCeti.mem_kernel] at hb
    rcases hb with ⟨e, r, hr, rfl⟩
    have hf : (fun n ↦ orbit m (2 ^ (e + 2) * n + 4 * r)) ∈ TauCeti.kernel 2 (orbit m) := by
      rw [TauCeti.mem_kernel]
      refine ⟨e + 2, 4 * r, ?_, rfl⟩
      rw [pow_add]
      omega
    have hg : (fun n ↦ orbit m (2 ^ (e + 1) * n + 2 * r)) ∈ TauCeti.kernel 2 (orbit m) := by
      rw [TauCeti.mem_kernel]
      refine ⟨e + 1, 2 * r, ?_, rfl⟩
      rw [pow_succ']
      omega
    refine ⟨(_, _), ⟨hf, hg⟩, funext fun n ↦ ?_⟩
    rw [correctionFn_odd hm hodd,
      show 4 * (2 ^ e * n + r) = 2 ^ (e + 2) * n + 4 * r by rw [pow_add]; ring,
      show 2 * (2 ^ e * n + r) = 2 ^ (e + 1) * n + 2 * r by rw [pow_succ']; ring]

/-! ### Initial complexity of the primary derivative word `derivWord (2 ^ k)` -/

private def allTrueWord (L : ℕ) : List Bool :=
  List.replicate L true

private def oneZeroWord (L t : ℕ) : List Bool :=
  List.replicate t true ++ [false] ++ List.replicate (L - 1 - t) true

private def twoZeroWord (k L t : ℕ) : List Bool :=
  List.replicate t true ++ [false] ++ List.replicate (blockLen (2 ^ k) - 1) true ++
    [false] ++ List.replicate (L - blockLen (2 ^ k) - 1 - t) true

private lemma length_allTrueWord (L : ℕ) : (allTrueWord L).length = L := by
  simp [allTrueWord]

private lemma getElem_allTrueWord {L s : ℕ} (hs : s < (allTrueWord L).length) :
    (allTrueWord L)[s] = true := by
  simp [allTrueWord]

private lemma length_oneZeroWord {L t : ℕ} (ht : t < L) : (oneZeroWord L t).length = L := by
  simp only [oneZeroWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma getElem_oneZeroWord_self {L t : ℕ} (ht : t < L) :
    (oneZeroWord L t)[t]'(by rw [length_oneZeroWord ht]; exact ht) = false := by
  have hlen : (List.replicate t true ++ [false]).length = t + 1 := by simp
  change (List.replicate t true ++ [false] ++ List.replicate (L - 1 - t) true)[t]'(by
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega) = false
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp)]
  simp

private lemma getElem_oneZeroWord_ne {L t s : ℕ} (ht : t < L) (hs : s < L) (hne : s ≠ t) :
    (oneZeroWord L t)[s]'(by rw [length_oneZeroWord ht]; exact hs) = true := by
  change (List.replicate t true ++ [false] ++ List.replicate (L - 1 - t) true)[s]'(by
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega) = true
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : s < (List.replicate t true ++ [false]).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_append_left (by simp [hlt])]
    simp
  · have h1 : (List.replicate t true ++ [false]).length ≤ s := by simp; omega
    rw [List.getElem_append_right h1]
    simp

private lemma length_twoZeroWord {k L t : ℕ} (ht : t < L - blockLen (2 ^ k)) :
    (twoZeroWord k L t).length = L := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  simp only [twoZeroWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma getElem_twoZeroWord {k L t s : ℕ} (ht : t < L - blockLen (2 ^ k)) (hs : s < L) :
    (twoZeroWord k L t)[s]'(by rw [length_twoZeroWord ht]; exact hs) =
      decide (s ≠ t ∧ s ≠ t + blockLen (2 ^ k)) := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  let p1 := List.replicate t true ++ [false]
  let p2 := p1 ++ List.replicate (blockLen (2 ^ k) - 1) true
  let p3 := p2 ++ [false]
  have hp1 : p1.length = t + 1 := by simp [p1]
  have hp2 : p2.length = t + blockLen (2 ^ k) := by
    dsimp [p2]; rw [List.length_append, hp1, List.length_replicate]; omega
  have hp3 : p3.length = t + blockLen (2 ^ k) + 1 := by
    dsimp [p3]; rw [List.length_append, hp2, List.length_singleton]
  change (p3 ++ List.replicate (L - blockLen (2 ^ k) - 1 - t) true)[s]'(by
    rw [List.length_append, hp3, List.length_replicate]; omega) =
      decide (s ≠ t ∧ s ≠ t + blockLen (2 ^ k))
  rcases lt_trichotomy s t with hlt1 | rfl | hgt1
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
    dsimp [p1]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate, eq_comm,
      decide_eq_true_eq]
    omega
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
    dsimp [p1]
    rw [List.getElem_append_right (by simp)]
    simp
  · rcases lt_trichotomy s (t + blockLen (2 ^ k)) with hlt2 | rfl | hgt2
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      dsimp [p2]
      rw [List.getElem_append_right (by omega), List.getElem_replicate, eq_comm,
        decide_eq_true_eq]
      omega
    · rw [List.getElem_append_left (by omega)]
      dsimp [p3]
      rw [List.getElem_append_right (by omega)]
      simp only [hp2, tsub_self, List.getElem_singleton, Bool.false_eq, decide_eq_false_iff_not,
        not_and, not_not]
      intro _; trivial
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, eq_comm,
        decide_eq_true_eq]
      omega

private lemma getElem_twoZeroWord_fst {k L t : ℕ} (ht : t < L - blockLen (2 ^ k)) :
    (twoZeroWord k L t)[t]'(by rw [length_twoZeroWord ht]; omega) = false := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  rw [getElem_twoZeroWord ht (by omega)]
  simp

private lemma getElem_twoZeroWord_snd {k L t : ℕ} (ht : t < L - blockLen (2 ^ k)) :
    (twoZeroWord k L t)[t + blockLen (2 ^ k)]'(by rw [length_twoZeroWord ht]; omega) = false := by
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  rw [getElem_twoZeroWord ht (by omega)]
  simp

private lemma getElem_twoZeroWord_ne {k L t s : ℕ} (ht : t < L - blockLen (2 ^ k)) (hs : s < L)
    (hne1 : s ≠ t) (hne2 : s ≠ t + blockLen (2 ^ k)) :
    (twoZeroWord k L t)[s]'(by rw [length_twoZeroWord ht]; exact hs) = true := by
  rw [getElem_twoZeroWord ht hs]
  simp only [decide_eq_true_eq, ne_eq]
  exact ⟨hne1, hne2⟩

private lemma oneZeroWord_ne_allTrueWord {L t : ℕ} (ht : t < L) :
    oneZeroWord L t ≠ allTrueWord L := by
  intro h
  have hget := congrArg (·[t]?) h
  have hlen1 : t < (oneZeroWord L t).length := by rw [length_oneZeroWord ht]; exact ht
  have hlen2 : t < (allTrueWord L).length := by rw [length_allTrueWord]; exact ht
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, getElem_oneZeroWord_self ht,
    getElem_allTrueWord hlen2] at hget
  exact absurd (Option.some.inj hget) (by decide)

private lemma oneZeroWord_injective (L : ℕ) :
    Set.InjOn (oneZeroWord L) (Finset.range L : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' : t₁ < L := Finset.mem_range.mp ht₁
  have ht₂' : t₂ < L := Finset.mem_range.mp ht₂
  by_contra hne
  have hget := congrArg (·[t₁]?) heq
  have hlen1 : t₁ < (oneZeroWord L t₁).length := by rw [length_oneZeroWord ht₁']; exact ht₁'
  have hlen2 : t₁ < (oneZeroWord L t₂).length := by rw [length_oneZeroWord ht₂']; exact ht₁'
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
    getElem_oneZeroWord_self ht₁', getElem_oneZeroWord_ne ht₂' ht₁' hne] at hget
  exact absurd (Option.some.inj hget) (by decide)

private lemma twoZeroWord_ne_allTrueWord {k L t : ℕ} (ht : t < L - blockLen (2 ^ k)) :
    twoZeroWord k L t ≠ allTrueWord L := by
  intro h
  have hget := congrArg (·[t]?) h
  have hlen1 : t < (twoZeroWord k L t).length := by rw [length_twoZeroWord ht]; omega
  have hlen2 : t < (allTrueWord L).length := by rw [length_allTrueWord]; omega
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
    getElem_twoZeroWord_fst ht, getElem_allTrueWord hlen2] at hget
  exact absurd (Option.some.inj hget) (by decide)

private lemma twoZeroWord_ne_oneZeroWord {k L t₁ t₂ : ℕ}
    (ht₁ : t₁ < L - blockLen (2 ^ k)) (ht₂ : t₂ < L) :
    twoZeroWord k L t₁ ≠ oneZeroWord L t₂ := by
  intro h
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  by_cases h12 : t₁ = t₂
  · have hne : t₁ + blockLen (2 ^ k) ≠ t₂ := by omega
    have hget := congrArg (·[t₁ + blockLen (2 ^ k)]?) h
    have hlen1 : t₁ + blockLen (2 ^ k) < (twoZeroWord k L t₁).length := by
      rw [length_twoZeroWord ht₁]; omega
    have hlen2 : t₁ + blockLen (2 ^ k) < (oneZeroWord L t₂).length := by
      rw [length_oneZeroWord ht₂]; omega
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      getElem_twoZeroWord_snd ht₁, getElem_oneZeroWord_ne ht₂ (by omega) hne] at hget
    exact absurd (Option.some.inj hget) (by decide)
  · have hget := congrArg (·[t₁]?) h
    have hlen1 : t₁ < (twoZeroWord k L t₁).length := by rw [length_twoZeroWord ht₁]; omega
    have hlen2 : t₁ < (oneZeroWord L t₂).length := by rw [length_oneZeroWord ht₂]; omega
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      getElem_twoZeroWord_fst ht₁, getElem_oneZeroWord_ne ht₂ (by omega) h12] at hget
    exact absurd (Option.some.inj hget) (by decide)

private lemma twoZeroWord_injective (k L : ℕ) :
    Set.InjOn (twoZeroWord k L) (Finset.range (L - blockLen (2 ^ k)) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' : t₁ < L - blockLen (2 ^ k) := Finset.mem_range.mp ht₁
  have ht₂' : t₂ < L - blockLen (2 ^ k) := Finset.mem_range.mp ht₂
  have hB : 2 ≤ blockLen (2 ^ k) := two_le_blockLen (2 ^ k)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hne1 : t₁ ≠ t₂ := hlt.ne
    have hne2 : t₁ ≠ t₂ + blockLen (2 ^ k) := by omega
    have hget := congrArg (·[t₁]?) heq
    have hlen1 : t₁ < (twoZeroWord k L t₁).length := by rw [length_twoZeroWord ht₁']; omega
    have hlen2 : t₁ < (twoZeroWord k L t₂).length := by rw [length_twoZeroWord ht₂']; omega
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      getElem_twoZeroWord_fst ht₁', getElem_twoZeroWord_ne ht₂' (by omega) hne1 hne2] at hget
    exact absurd (Option.some.inj hget) (by decide)
  · have hne1 : t₂ ≠ t₁ := hgt.ne
    have hne2 : t₂ ≠ t₁ + blockLen (2 ^ k) := by omega
    have hget := congrArg (·[t₂]?) heq.symm
    have hlen1 : t₂ < (twoZeroWord k L t₂).length := by rw [length_twoZeroWord ht₂']; omega
    have hlen2 : t₂ < (twoZeroWord k L t₁).length := by rw [length_twoZeroWord ht₁']; omega
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      getElem_twoZeroWord_fst ht₂', getElem_twoZeroWord_ne ht₁' (by omega) hne1 hne2] at hget
    exact absurd (Option.some.inj hget) (by decide)

private lemma sub_eq_blockLen_of_derivWord_two_pow_eq_false {k x y : ℕ}
    (hx : derivWord (2 ^ k) x = false) (hy : derivWord (2 ^ k) y = false)
    (hxy : x < y) (hy_lt : y < x + 2 * blockLen (2 ^ k)) :
    y = x + blockLen (2 ^ k) := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hxmod : x % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hx
  have hymod : y % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hy
  have hx_eq : x = B * (x / B) + (B - 1) := by rw [← hxmod, Nat.div_add_mod]
  have hy_eq : y = B * (y / B) + (B - 1) := by rw [← hymod, Nat.div_add_mod]
  have hdiv_lt : x / B < y / B := by
    by_contra! hle
    have := Nat.mul_le_mul_left B hle
    omega
  have hdiv_le : y / B ≤ x / B + 1 := by
    by_contra! hgt
    have : B * (x / B + 2) ≤ B * (y / B) := Nat.mul_le_mul_left B hgt
    rw [mul_add] at this
    omega
  have hdiv_eq : y / B = x / B + 1 := by omega
  rw [hy_eq, hdiv_eq, mul_add, mul_one]
  omega

private lemma derivWord_two_pow_eq_true_of_mod_ne {k x : ℕ}
    (hx : x % blockLen (2 ^ k) ≠ blockLen (2 ^ k) - 1) :
    derivWord (2 ^ k) x = true := by
  by_contra hfalse
  exact hx (mod_eq_of_derivWord_two_pow_eq_false (Bool.eq_false_iff.mpr hfalse))

private lemma derivWord_two_pow_true_around_zero {k i d : ℕ}
    (hi : derivWord (2 ^ k) i = false) (hd1 : 1 ≤ d) (hd2 : d ≤ blockLen (2 ^ k) - 1) :
    derivWord (2 ^ k) (i - d) = true ∧ derivWord (2 ^ k) (i + d) = true := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have himod : i % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hi
  have hi_eq : i = B * (i / B) + (B - 1) := by rw [← himod, Nat.div_add_mod]
  refine ⟨derivWord_two_pow_eq_true_of_mod_ne ?_, derivWord_two_pow_eq_true_of_mod_ne ?_⟩
  · have hsub : i - d = B * (i / B) + (B - 1 - d) := by omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hadd : i + d = B * (i / B + 1) + (d - 1) := by rw [mul_add, mul_one]; omega
    rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma allTrueWord_mem_language {k L : ℕ} (hL : L ≤ 2 * blockLen (2 ^ k) - 1) :
    allTrueWord L ∈ InfiniteWord.oneSidedLanguageOfLength (derivWord (2 ^ k)) L := by
  obtain ⟨i₀, _, _, hmid⟩ := exists_derivWord_two_pow_gap_two_mul_blockLen k
  refine ⟨i₀ + 1, List.ext_getElem (by simp [length_allTrueWord]) fun s hs₁ hs₂ ↦ ?_⟩
  have hs : s < L := by simpa using hs₁
  rw [InfiniteWord.getElem_infSlice, getElem_allTrueWord hs₂]
  exact hmid (i₀ + 1 + s) (by omega) (by omega)

private lemma oneZeroWord_mem_language_of_le {k L t : ℕ}
    (hLB : L ≤ blockLen (2 ^ k)) (ht : t < L) :
    oneZeroWord L t ∈ InfiniteWord.oneSidedLanguageOfLength (derivWord (2 ^ k)) L := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have h0 : derivWord (2 ^ k) (B - 1) = false := derivWord_two_pow_blockLen_sub_one k
  refine ⟨B - 1 - t, List.ext_getElem (by simp [length_oneZeroWord ht]) fun s hs₁ hs₂ ↦ ?_⟩
  have hs : s < L := by simpa using hs₁
  rw [InfiniteWord.getElem_infSlice]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [getElem_oneZeroWord_ne ht hs hlt.ne]
    have hidx : B - 1 - t + s = (B - 1) - (t - s) := by omega
    rw [hidx]
    exact (derivWord_two_pow_true_around_zero h0 (by omega) (by omega)).1
  · rw [getElem_oneZeroWord_self ht, show B - 1 - s + s = B - 1 by omega, h0]
  · rw [getElem_oneZeroWord_ne ht hs hgt.ne']
    have hidx : B - 1 - t + s = (B - 1) + (s - t) := by omega
    rw [hidx]
    exact (derivWord_two_pow_true_around_zero h0 (by omega) (by omega)).2

private lemma oneZeroWord_mem_language_of_gt {k L t : ℕ}
    (hL2B : L ≤ 2 * blockLen (2 ^ k) - 1) (ht : t < L) :
    oneZeroWord L t ∈ InfiniteWord.oneSidedLanguageOfLength (derivWord (2 ^ k)) L := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  obtain ⟨i₀, hi₀, hi₀2B, hmid⟩ := exists_derivWord_two_pow_gap_two_mul_blockLen k
  have hi₀_mod : i₀ % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hi₀
  have hi₀_ge : B - 1 ≤ i₀ := by
    have : i₀ = B * (i₀ / B) + (B - 1) := by rw [← hi₀_mod, Nat.div_add_mod]
    omega
  by_cases htB : t ≤ B - 1
  · refine ⟨i₀ - t, List.ext_getElem (by simp [length_oneZeroWord ht]) fun s hs₁ hs₂ ↦ ?_⟩
    have hs : s < L := by simpa using hs₁
    rw [InfiniteWord.getElem_infSlice]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [getElem_oneZeroWord_ne ht hs hlt.ne, show i₀ - t + s = i₀ - (t - s) by omega]
      exact (derivWord_two_pow_true_around_zero hi₀ (by omega) (by omega)).1
    · rw [getElem_oneZeroWord_self ht, show i₀ - s + s = i₀ by omega, hi₀]
    · rw [getElem_oneZeroWord_ne ht hs hgt.ne']
      exact hmid (i₀ - t + s) (by omega) (by omega)
  · refine ⟨i₀ + 2 * B - t, List.ext_getElem (by simp [length_oneZeroWord ht]) fun s hs₁ hs₂ ↦ ?_⟩
    have hs : s < L := by simpa using hs₁
    rw [InfiniteWord.getElem_infSlice]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [getElem_oneZeroWord_ne ht hs hlt.ne]
      exact hmid (i₀ + 2 * B - t + s) (by omega) (by omega)
    · rw [getElem_oneZeroWord_self ht, show i₀ + 2 * B - s + s = i₀ + 2 * B by omega, hi₀2B]
    · rw [getElem_oneZeroWord_ne ht hs hgt.ne',
        show i₀ + 2 * B - t + s = (i₀ + 2 * B) + (s - t) by omega]
      exact (derivWord_two_pow_true_around_zero hi₀2B (by omega) (by omega)).2

private lemma twoZeroWord_mem_language {k L t : ℕ}
    (hL2B : L ≤ 2 * blockLen (2 ^ k) - 1) (ht : t < L - blockLen (2 ^ k)) :
    twoZeroWord k L t ∈ InfiniteWord.oneSidedLanguageOfLength (derivWord (2 ^ k)) L := by
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  obtain ⟨i₁, hi₁, hi₁B, hmid⟩ := exists_derivWord_two_pow_gap_blockLen k
  have hi₁_mod : i₁ % B = B - 1 := mod_eq_of_derivWord_two_pow_eq_false hi₁
  have hi₁_ge : B - 1 ≤ i₁ := by
    have : i₁ = B * (i₁ / B) + (B - 1) := by rw [← hi₁_mod, Nat.div_add_mod]
    omega
  refine ⟨i₁ - t, List.ext_getElem (by simp [length_twoZeroWord ht]) fun s hs₁ hs₂ ↦ ?_⟩
  have hs : s < L := by simpa using hs₁
  rw [InfiniteWord.getElem_infSlice]
  by_cases hs1 : s = t
  · subst hs1
    rw [getElem_twoZeroWord_fst ht, show i₁ - s + s = i₁ by omega, hi₁]
  · by_cases hs2 : s = t + B
    · subst hs2
      rw [getElem_twoZeroWord_snd ht, show i₁ - t + (t + B) = i₁ + B by omega, hi₁B]
    · rw [getElem_twoZeroWord_ne ht hs hs1 hs2]
      rcases lt_or_gt_of_ne hs1 with hlt1 | hgt1
      · rw [show i₁ - t + s = i₁ - (t - s) by omega]
        exact (derivWord_two_pow_true_around_zero hi₁ (by omega) (by omega)).1
      · rcases lt_or_gt_of_ne hs2 with hlt2 | hgt2
        · exact hmid (i₁ - t + s) (by omega) (by omega)
        · rw [show i₁ - t + s = (i₁ + B) + (s - (t + B)) by omega]
          exact (derivWord_two_pow_true_around_zero hi₁B (by omega) (by omega)).2

/-- Initial derivative complexity for primary levels `m = 2 ^ k` on `1 ≤ L ≤ B`:
`derivComplexity (2 ^ k) L = L + 1`. -/
theorem derivComplexity_two_pow_le {k L : ℕ} (hL1 : 1 ≤ L) (hLB : L ≤ blockLen (2 ^ k)) :
    derivComplexity (2 ^ k) L = L + 1 := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL1
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord (2 ^ k)) (L' + 1)
  rw [derivComplexity_def, InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin]
  let S : Finset (List Bool) :=
    insert (allTrueWord (L' + 1)) ((Finset.range (L' + 1)).image (oneZeroWord (L' + 1)))
  have hset : hfin.toFinset = S := by
    ext u
    simp only [Set.Finite.mem_toFinset, S, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hex : ∃ t < L' + 1, derivWord (2 ^ k) (i + t) = false
      · obtain ⟨t, ht, hit⟩ := hex
        right
        refine ⟨t, ht, List.ext_getElem (by rw [length_oneZeroWord ht]; simp) fun s hs₁ hs₂ ↦ ?_⟩
        have hs : s < L' + 1 := by simpa [length_oneZeroWord ht] using hs₁
        rw [InfiniteWord.getElem_infSlice]
        by_cases hst : s = t
        · subst hst; rw [getElem_oneZeroWord_self ht, hit]
        · rw [getElem_oneZeroWord_ne ht hs hst]
          by_contra hfalse
          have his : derivWord (2 ^ k) (i + s) = false := Bool.eq_false_iff.mpr (Ne.symm hfalse)
          rcases lt_or_gt_of_ne hst with hlt | hgt
          · have heq := sub_eq_blockLen_of_derivWord_two_pow_eq_false his hit (by omega) (by omega)
            omega
          · have heq := sub_eq_blockLen_of_derivWord_two_pow_eq_false hit his (by omega) (by omega)
            omega
      · push Not at hex
        left
        refine List.ext_getElem (by simp [length_allTrueWord]) fun s hs₁ hs₂ ↦ ?_
        have hs : s < L' + 1 := by simpa using hs₁
        rw [InfiniteWord.getElem_infSlice, getElem_allTrueWord hs₂]
        exact Bool.eq_true_of_not_eq_false (hex s hs)
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact allTrueWord_mem_language (by omega)
      · exact oneZeroWord_mem_language_of_le hLB ht
  have hnotmem : allTrueWord (L' + 1) ∉ (Finset.range (L' + 1)).image (oneZeroWord (L' + 1)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro t ht heq
    exact oneZeroWord_ne_allTrueWord ht heq
  rw [hset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injOn (oneZeroWord_injective (L' + 1)), Finset.card_range, add_comm]

/-- Extension of `derivComplexity_two_pow_le` to `0 ≤ L ≤ B`, including `L = 0`. -/
theorem derivComplexity_two_pow_le_of_le {k L : ℕ} (hLB : L ≤ blockLen (2 ^ k)) :
    derivComplexity (2 ^ k) L = L + 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL1
  · simp [derivComplexity_zero]
  · exact derivComplexity_two_pow_le hL1 hLB

/-- Initial derivative complexity for primary levels `m = 2 ^ k` on `B < L ≤ 2B - 1`:
`derivComplexity (2 ^ k) L = 2 * L - B + 1`. -/
theorem derivComplexity_two_pow_gt {k L : ℕ} (hBL : blockLen (2 ^ k) < L)
    (hL2B : L ≤ 2 * blockLen (2 ^ k) - 1) :
    derivComplexity (2 ^ k) L = 2 * L - blockLen (2 ^ k) + 1 := by
  classical
  let B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord (2 ^ k)) L
  rw [derivComplexity_def, InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin]
  let S₁ : Finset (List Bool) := (Finset.range L).image (oneZeroWord L)
  let S₂ : Finset (List Bool) := (Finset.range (L - B)).image (twoZeroWord k L)
  let S : Finset (List Bool) := insert (allTrueWord L) (S₁ ∪ S₂)
  have hset : hfin.toFinset = S := by
    ext u
    simp only [Set.Finite.mem_toFinset, S, S₁, S₂, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hex1 : ∃ t < L, derivWord (2 ^ k) (i + t) = false
      · obtain ⟨t₁, ht₁, hit₁⟩ := hex1
        by_cases hex2 : ∃ t < L, t ≠ t₁ ∧ derivWord (2 ^ k) (i + t) = false
        · obtain ⟨t₂, ht₂, hne, hit₂⟩ := hex2
          let tmin := min t₁ t₂
          let tmax := max t₁ t₂
          have ht_lt : tmin < tmax := by dsimp [tmin, tmax]; omega
          have hmin : derivWord (2 ^ k) (i + tmin) = false := by
            dsimp [tmin]; cases min_cases t₁ t₂ with
            | inl h => rw [h.1]; exact hit₁
            | inr h => rw [h.1]; exact hit₂
          have hmax : derivWord (2 ^ k) (i + tmax) = false := by
            dsimp [tmax]; cases max_cases t₁ t₂ with
            | inl h => rw [h.1]; exact hit₁
            | inr h => rw [h.1]; exact hit₂
          have hgap : i + tmax = (i + tmin) + B :=
            sub_eq_blockLen_of_derivWord_two_pow_eq_false hmin hmax (by omega) (by omega)
          have htmin_lt : tmin < L - B := by
            have : tmax < L := by dsimp [tmax]; omega
            omega
          right; right
          refine ⟨tmin, htmin_lt,
            List.ext_getElem (by rw [length_twoZeroWord htmin_lt]; simp) fun s hs₁ hs₂ ↦ ?_⟩
          have hs : s < L := by simpa [length_twoZeroWord htmin_lt] using hs₁
          rw [InfiniteWord.getElem_infSlice]
          by_cases hs_min : s = tmin
          · subst hs_min; rw [getElem_twoZeroWord_fst htmin_lt, hmin]
          · by_cases hs_max : s = tmin + B
            · subst hs_max
              rw [getElem_twoZeroWord_snd htmin_lt, show i + (tmin + B) = i + tmax by omega, hmax]
            · rw [getElem_twoZeroWord_ne htmin_lt hs hs_min hs_max]
              by_contra hfalse
              have his : derivWord (2 ^ k) (i + s) = false :=
                Bool.eq_false_iff.mpr (Ne.symm hfalse)
              rcases lt_or_gt_of_ne hs_min with hlt1 | hgt1
              · have h1 := sub_eq_blockLen_of_derivWord_two_pow_eq_false his hmin
                  (by omega) (by omega)
                omega
              · rcases lt_or_gt_of_ne hs_max with hlt2 | hgt2
                · have h1 := sub_eq_blockLen_of_derivWord_two_pow_eq_false hmin his
                    (by omega) (by omega)
                  omega
                · have h1 := sub_eq_blockLen_of_derivWord_two_pow_eq_false hmax his
                    (by omega) (by omega)
                  omega
        · push Not at hex2
          right; left
          refine ⟨t₁, ht₁,
            List.ext_getElem (by rw [length_oneZeroWord ht₁]; simp) fun s hs₁ hs₂ ↦ ?_⟩
          have hs : s < L := by simpa [length_oneZeroWord ht₁] using hs₁
          rw [InfiniteWord.getElem_infSlice]
          by_cases hst : s = t₁
          · subst hst; rw [getElem_oneZeroWord_self ht₁, hit₁]
          · rw [getElem_oneZeroWord_ne ht₁ hs hst]
            exact (Bool.eq_true_of_not_eq_false (hex2 s hs hst)).symm
      · push Not at hex1
        left
        refine List.ext_getElem (by simp [length_allTrueWord]) fun s hs₁ hs₂ ↦ ?_
        have hs : s < L := by simpa using hs₁
        rw [InfiniteWord.getElem_infSlice, getElem_allTrueWord hs₂]
        exact Bool.eq_true_of_not_eq_false (hex1 s hs)
    · rintro (rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact allTrueWord_mem_language hL2B
      · exact oneZeroWord_mem_language_of_gt hL2B ht
      · exact twoZeroWord_mem_language hL2B ht
  have hnotmem : allTrueWord L ∉ S₁ ∪ S₂ := by
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and]
    exact ⟨fun t ht heq ↦ oneZeroWord_ne_allTrueWord ht heq,
      fun t ht heq ↦ twoZeroWord_ne_allTrueWord ht heq⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [S₁, Finset.mem_image, Finset.mem_range] at hu₁
    simp only [S₂, Finset.mem_image, Finset.mem_range] at hu₂
    rcases hu₁ with ⟨t₁, ht₁, rfl⟩
    rcases hu₂ with ⟨t₂, ht₂, heq⟩
    exact twoZeroWord_ne_oneZeroWord ht₂ ht₁ heq
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (oneZeroWord_injective L), Finset.card_range,
    Finset.card_image_of_injOn (twoZeroWord_injective k L), Finset.card_range]
  omega

/-! ### Closed-form complexity for primary levels `m = 2 ^ k` -/

private lemma derivComplexity_two_pow_closed_aux (k i : ℕ) :
    (∀ L, blockLen (2 ^ k) ^ (i + 1) ≤ L → L ≤ (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i →
      derivComplexity (2 ^ k) L = 2 * L - (blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i) ∧
    (∀ L, (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i ≤ L → L ≤ blockLen (2 ^ k) ^ (i + 2) →
      derivComplexity (2 ^ k) L = blockLen (2 ^ k) ^ (i + 1) + L) := by
  set B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  have hBpos : 0 < B := by omega
  have hdes : ∀ L ≥ 2 * B - 1, derivComplexity (2 ^ k) L =
      (B - L % B) * derivComplexity (2 ^ k) (L / B) +
        (L % B) * derivComplexity (2 ^ k) (L / B + 1) :=
    derivComplexity_desubstitution (m := 2 ^ k) Nat.one_le_two_pow (synchronizesAt_two_pow k)
  induction i with
  | zero =>
    have hfirst : ∀ L, B ^ 1 ≤ L → L ≤ (2 * B - 1) * B ^ 0 →
        derivComplexity (2 ^ k) L = 2 * L - (B - 1) * B ^ 0 := by
      intro L hlo hhi
      simp only [pow_one, pow_zero, mul_one] at hlo hhi ⊢
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · rw [derivComplexity_two_pow_le (by omega) le_rfl]
        omega
      · rw [derivComplexity_two_pow_gt hlt hhi]
        omega
    refine ⟨hfirst, ?_⟩
    intro L hlo hhi
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlo hhi ⊢
    rw [pow_two] at hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · rw [hfirst (2 * B - 1) (by rw [pow_one]; omega) (by simp)]
      simp only [pow_zero, mul_one]
      omega
    · have hL_des := hdes L (by omega)
      set a := L / B
      set r := L % B
      have hL_eq : L = a * B + r := by
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod L B).symm
      have hr_lt : r < B := Nat.mod_lt L hBpos
      have ha1 : 1 ≤ a := by
        have hlt_mul : 1 * B < (a + 1) * B := by
          rw [one_mul, Nat.add_one_mul]
          omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_mul)
      have haB : a ≤ B := Nat.le_of_mul_le_mul_right (by omega : a * B ≤ B * B) hBpos
      have hqa : derivComplexity (2 ^ k) a = a + 1 := derivComplexity_two_pow_le ha1 haB
      have hqa1 : r * derivComplexity (2 ^ k) (a + 1) = r * (a + 2) := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · simp [hr0]
        · have ha_lt : a < B := Nat.lt_of_mul_lt_mul_right (by omega : a * B < B * B)
          rw [derivComplexity_two_pow_le (by omega) (by omega)]
      rw [hL_des, hqa, hqa1]
      zify [show r ≤ B by omega]
      rw [hL_eq]
      push_cast
      ring
  | succ i ih =>
    rcases ih with ⟨ih1, ih2⟩
    set P := B ^ i
    have hPpos : 1 ≤ P := Nat.one_le_pow i B hBpos
    have hB1 : B ^ (i + 1) = B * P := pow_succ' B i
    have hB2 : B ^ (i + 2) = B * (B * P) := by rw [pow_succ', hB1]
    have hB1' : B ^ (i + 1 + 1) = B * (B * P) := hB2
    have hB2' : B ^ (i + 1 + 2) = B * (B * (B * P)) := by rw [pow_succ', hB1']
    rw [hB1] at ih1 ih2
    rw [hB2] at ih2
    have hfirst : ∀ L, B ^ (i + 2) ≤ L → L ≤ (2 * B - 1) * B ^ (i + 1) →
        derivComplexity (2 ^ k) L = 2 * L - (B - 1) * B ^ (i + 1) := by
      intro L hlo hhi
      rw [hB2] at hlo
      rw [hB1] at hhi ⊢
      have h2B_le_BB : 2 * B - 1 ≤ B * B := by
        have h1 : 2 * B ≤ B * B := Nat.mul_le_mul_right B hB
        omega
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · have hlo2 : (2 * B - 1) * P ≤ B * (B * P) := by
          calc (2 * B - 1) * P ≤ (B * B) * P := Nat.mul_le_mul_right P h2B_le_BB
            _ = B * (B * P) := mul_assoc B B P
        rw [ih2 (B * (B * P)) hlo2 le_rfl]
        have hle : (B - 1) * (B * P) ≤ 2 * (B * (B * P)) := by
          calc (B - 1) * (B * P) ≤ (2 * B) * (B * P) := Nat.mul_le_mul_right (B * P) (by omega)
            _ = 2 * (B * (B * P)) := mul_assoc 2 B (B * P)
        zify [hle, show 1 ≤ B by omega]
        ring
      · have h2B_le : 2 * B - 1 ≤ B * (B * P) := by
          calc 2 * B - 1 ≤ B * B := h2B_le_BB
            _ = B * (B * 1) := by ring
            _ ≤ B * (B * P) := Nat.mul_le_mul_left B (Nat.mul_le_mul_left B hPpos)
        have hL_des := hdes L (by omega)
        set a := L / B
        set r := L % B
        have hL_eq : L = a * B + r := by
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod L B).symm
        have hr_lt : r < B := Nat.mod_lt L hBpos
        have ha_lo : B * P ≤ a := by
          have hlt_mul : (B * P) * B < (a + 1) * B := by
            rw [Nat.add_one_mul]
            calc (B * P) * B = B * (B * P) := mul_comm _ _
              _ < L := hlt
              _ = a * B + r := hL_eq
              _ < a * B + B := by omega
          exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_mul)
        have ha_hi : a ≤ (2 * B - 1) * P := by
          have hmul : a * B ≤ ((2 * B - 1) * P) * B := by
            calc a * B ≤ a * B + r := Nat.le_add_right _ _
              _ = L := hL_eq.symm
              _ ≤ (2 * B - 1) * (B * P) := hhi
              _ = ((2 * B - 1) * P) * B := by ring
          exact Nat.le_of_mul_le_mul_right hmul hBpos
        have hqa : derivComplexity (2 ^ k) a = 2 * a - (B - 1) * P := ih1 a ha_lo ha_hi
        have hqa1 : r * derivComplexity (2 ^ k) (a + 1) =
            r * (2 * (a + 1) - (B - 1) * P) := by
          rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
          · simp [hr0]
          · have ha_lt : a < (2 * B - 1) * P := by
              have hmul : a * B < ((2 * B - 1) * P) * B := by
                calc a * B < a * B + r := Nat.lt_add_of_pos_right hr_pos
                  _ = L := hL_eq.symm
                  _ ≤ (2 * B - 1) * (B * P) := hhi
                  _ = ((2 * B - 1) * P) * B := by ring
              exact Nat.lt_of_mul_lt_mul_right hmul
            rw [ih1 (a + 1) (by omega) ha_lt]
        have hsub_a : (B - 1) * P ≤ 2 * a := by
          calc (B - 1) * P ≤ (2 * B) * P := Nat.mul_le_mul_right P (by omega)
            _ = 2 * (B * P) := mul_assoc 2 B P
            _ ≤ 2 * a := Nat.mul_le_mul_left 2 ha_lo
        have hsub_a1 : (B - 1) * P ≤ 2 * (a + 1) := by omega
        have hsub_L : (B - 1) * (B * P) ≤ 2 * L := by
          calc (B - 1) * (B * P) ≤ (2 * B) * (B * P) := Nat.mul_le_mul_right (B * P) (by omega)
            _ = 2 * (B * (B * P)) := mul_assoc 2 B (B * P)
            _ ≤ 2 * L := Nat.mul_le_mul_left 2 hlo
        rw [hL_des, hqa, hqa1]
        zify [show r ≤ B by omega, hsub_a, hsub_a1, hsub_L, show 1 ≤ B by omega]
        rw [hL_eq]
        push_cast
        ring
    refine ⟨hfirst, ?_⟩
    intro L hlo hhi
    rw [hB1] at hlo
    rw [hB1'] at ⊢
    rw [hB2'] at hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have hlo_fst : B ^ (i + 2) ≤ (2 * B - 1) * (B * P) := by
        rw [hB2]
        exact Nat.mul_le_mul_right (B * P) (by omega)
      rw [hfirst ((2 * B - 1) * (B * P)) hlo_fst (by rw [hB1]), hB1]
      have hle : (B - 1) * (B * P) ≤ 2 * ((2 * B - 1) * (B * P)) := by
        calc (B - 1) * (B * P) ≤ (2 * (2 * B - 1)) * (B * P) :=
              Nat.mul_le_mul_right (B * P) (by omega)
          _ = 2 * ((2 * B - 1) * (B * P)) := mul_assoc 2 (2 * B - 1) (B * P)
      zify [hle, show 1 ≤ B by omega, show 1 ≤ 2 * B by omega]
      ring
    · have h2B_le : 2 * B - 1 ≤ (2 * B - 1) * (B * P) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos hBpos hPpos)
      have hL_des := hdes L (by omega)
      set a := L / B
      set r := L % B
      have hL_eq : L = a * B + r := by
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod L B).symm
      have hr_lt : r < B := Nat.mod_lt L hBpos
      have ha_lo : (2 * B - 1) * P ≤ a := by
        have hlt_mul : ((2 * B - 1) * P) * B < (a + 1) * B := by
          calc ((2 * B - 1) * P) * B = (2 * B - 1) * (B * P) := by ring
            _ < L := hlt
            _ = a * B + r := hL_eq
            _ < a * B + B := by omega
            _ = (a + 1) * B := (Nat.add_one_mul a B).symm
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt_mul)
      have ha_hi : a ≤ B * (B * P) := by
        have hmul : a * B ≤ (B * (B * P)) * B := by
          calc a * B ≤ a * B + r := Nat.le_add_right _ _
            _ = L := hL_eq.symm
            _ ≤ B * (B * (B * P)) := hhi
            _ = (B * (B * P)) * B := mul_comm _ _
        exact Nat.le_of_mul_le_mul_right hmul hBpos
      have hqa : derivComplexity (2 ^ k) a = B * P + a := ih2 a ha_lo ha_hi
      have hqa1 : r * derivComplexity (2 ^ k) (a + 1) = r * (B * P + (a + 1)) := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · simp [hr0]
        · have ha_lt : a < B * (B * P) := by
            have hmul : a * B < (B * (B * P)) * B := by
              calc a * B < a * B + r := Nat.lt_add_of_pos_right hr_pos
                _ = L := hL_eq.symm
                _ ≤ B * (B * (B * P)) := hhi
                _ = (B * (B * P)) * B := mul_comm _ _
            exact Nat.lt_of_mul_lt_mul_right hmul
          rw [ih2 (a + 1) (by omega) ha_lt]
      rw [hL_des, hqa, hqa1]
      zify [show r ≤ B by omega]
      rw [hL_eq]
      push_cast
      ring

/-- Closed-form derivative complexity on the first dyadic branch
`B ^ (i + 1) < L ≤ (2 * B - 1) * B ^ i`. -/
theorem derivComplexity_two_pow_first_branch (k i : ℕ) {L : ℕ}
    (hlo : blockLen (2 ^ k) ^ (i + 1) < L)
    (hhi : L ≤ (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i) :
    derivComplexity (2 ^ k) L = 2 * L - (blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i :=
  (derivComplexity_two_pow_closed_aux k i).1 L hlo.le hhi

/-- Closed-form derivative complexity on the second dyadic branch
`(2 * B - 1) * B ^ i < L ≤ B ^ (i + 2)`. -/
theorem derivComplexity_two_pow_second_branch (k i : ℕ) {L : ℕ}
    (hlo : (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i < L)
    (hhi : L ≤ blockLen (2 ^ k) ^ (i + 2)) :
    derivComplexity (2 ^ k) L = blockLen (2 ^ k) ^ (i + 1) + L :=
  (derivComplexity_two_pow_closed_aux k i).2 L hlo.le hhi

/-- Initial closed-form factor complexity for primary levels `m = 2 ^ k`:
`wordComplexity (2 ^ k) n = 2 * n` for `1 ≤ n ≤ B + 1`. -/
theorem wordComplexity_two_pow_initial (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hnB : n ≤ blockLen (2 ^ k) + 1) :
    wordComplexity (2 ^ k) n = 2 * n := by
  rw [wordComplexity_eq_two_mul_derivComplexity Nat.one_le_two_pow hn1]
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt
  · simp [derivComplexity_zero]
  · rw [derivComplexity_two_pow_le (by omega) (by omega)]
    omega

/-- Closed-form factor complexity for primary levels `m = 2 ^ k` on the first dyadic branch
`B ^ (i + 1) + 1 < n ≤ (2 * B - 1) * B ^ i + 1`. -/
theorem wordComplexity_two_pow_first_branch (k i : ℕ) {n : ℕ}
    (hlo : blockLen (2 ^ k) ^ (i + 1) + 1 < n)
    (hhi : n ≤ (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i + 1) :
    wordComplexity (2 ^ k) n =
      4 * (n - 1) - 2 * (blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i := by
  rw [wordComplexity_eq_two_mul_derivComplexity Nat.one_le_two_pow (by omega),
    derivComplexity_two_pow_first_branch k i (by omega) (by omega), Nat.mul_sub]
  congr 1 <;> ring

/-- Closed-form factor complexity for primary levels `m = 2 ^ k` on the second dyadic branch
`(2 * B - 1) * B ^ i + 1 < n ≤ B ^ (i + 2) + 1`. -/
theorem wordComplexity_two_pow_second_branch (k i : ℕ) {n : ℕ}
    (hlo : (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i + 1 < n)
    (hhi : n ≤ blockLen (2 ^ k) ^ (i + 2) + 1) :
    wordComplexity (2 ^ k) n =
      2 * blockLen (2 ^ k) ^ (i + 1) + 2 * (n - 1) := by
  rw [wordComplexity_eq_two_mul_derivComplexity Nat.one_le_two_pow (by omega),
    derivComplexity_two_pow_second_branch k i (by omega) (by omega)]
  ring

/-- Integer-cast closed-form complexity for primary levels `m = 2 ^ k` on
`B ^ (i + 1) + 1 < n ≤ B ^ (i + 2) + 1`, splitting into the two piecewise-linear branches. -/
theorem intCast_wordComplexity_two_pow (k i : ℕ) {n : ℕ}
    (hlo : blockLen (2 ^ k) ^ (i + 1) + 1 < n)
    (hhi : n ≤ blockLen (2 ^ k) ^ (i + 2) + 1) :
    (wordComplexity (2 ^ k) n : ℤ) =
      if n ≤ (2 * blockLen (2 ^ k) - 1) * blockLen (2 ^ k) ^ i + 1 then
        -2 * ((blockLen (2 ^ k) : ℤ) - 1) * (blockLen (2 ^ k) : ℤ) ^ i + 4 * ((n : ℤ) - 1)
      else
        2 * (blockLen (2 ^ k) : ℤ) ^ (i + 1) + 2 * ((n : ℤ) - 1) := by
  set B := blockLen (2 ^ k)
  have hB : 2 ≤ B := two_le_blockLen (2 ^ k)
  split_ifs with hbr
  · rw [wordComplexity_two_pow_first_branch k i hlo hbr]
    have hsub1 : 2 * (B - 1) * B ^ i ≤ 4 * (n - 1) := by
      have h1 : B ^ (i + 1) ≤ n - 1 := by omega
      have h2 : 2 * (B - 1) * B ^ i ≤ 4 * B ^ (i + 1) := by
        rw [pow_succ B i, mul_comm (B ^ i) B, ← mul_assoc]
        exact Nat.mul_le_mul_right (B ^ i) (by omega)
      omega
    dsimp only [B] at hB hsub1
    zify [hsub1, show 1 ≤ blockLen (2 ^ k) by omega, show 1 ≤ n by omega]
    ring
  · have hlo2 : (2 * B - 1) * B ^ i + 1 < n := Nat.lt_of_not_le hbr
    rw [wordComplexity_two_pow_second_branch k i hlo2 hhi]
    zify [show 1 ≤ n by omega]
    ring

/-! ### Specialization to the Layman sequence (`m = 2`) -/

/-- Initial complexity values for the Layman sequence `orbit 2`:
`wordComplexity 2 n = 2 * n` for `1 ≤ n ≤ 5`. -/
theorem wordComplexity_two_initial {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    wordComplexity 2 n = 2 * n := by
  have h := wordComplexity_two_pow_initial 1 hn1 (by simpa [blockLen_two] using hn5)
  simpa using h

/-- First dyadic branch for `wordComplexity 2`: on `4 ^ (i + 1) + 1 < n ≤ 7 * 4 ^ i + 1`,
`wordComplexity 2 n = 4 * (n - 1) - 6 * 4 ^ i`. -/
theorem wordComplexity_two_first_branch (i : ℕ) {n : ℕ} (hlo : 4 ^ (i + 1) + 1 < n)
    (hhi : n ≤ 7 * 4 ^ i + 1) :
    wordComplexity 2 n = 4 * (n - 1) - 6 * 4 ^ i := by
  have hB2 : blockLen (2 ^ 1) = 4 := by simpa using blockLen_two
  have h := wordComplexity_two_pow_first_branch 1 i (hB2 ▸ hlo)
    (by rw [hB2]; exact hhi)
  rw [hB2] at h
  simpa [mul_assoc] using h

/-- Second dyadic branch for `wordComplexity 2`: on `7 * 4 ^ i + 1 < n ≤ 16 * 4 ^ i + 1`,
`wordComplexity 2 n = 8 * 4 ^ i + 2 * (n - 1)`. -/
theorem wordComplexity_two_second_branch (i : ℕ) {n : ℕ} (hlo : 7 * 4 ^ i + 1 < n)
    (hhi : n ≤ 16 * 4 ^ i + 1) :
    wordComplexity 2 n = 8 * 4 ^ i + 2 * (n - 1) := by
  have hB2 : blockLen (2 ^ 1) = 4 := by simpa using blockLen_two
  have hhi' : n ≤ 4 ^ (i + 2) + 1 := by
    rw [show 4 ^ (i + 2) = 16 * 4 ^ i by rw [pow_succ, pow_succ]; ring]
    exact hhi
  have h := wordComplexity_two_pow_second_branch 1 i (by rw [hB2]; exact hlo)
    (by rw [hB2]; exact hhi')
  rw [hB2] at h
  simpa [pow_succ, mul_assoc, show 2 * (4 ^ i * 4) = 8 * 4 ^ i by ring] using h

/-- First twelve values `wordComplexity 2 1` through `wordComplexity 2 12`. -/
theorem wordComplexity_two_first_values :
    (List.range 12).map (fun i ↦ wordComplexity 2 (i + 1)) =
      [2, 4, 6, 8, 10, 14, 18, 22, 24, 26, 28, 30] := by
  have h1 : wordComplexity 2 1 = 2 := wordComplexity_two_initial (by decide) (by decide)
  have h2 : wordComplexity 2 2 = 4 := wordComplexity_two_initial (by decide) (by decide)
  have h3 : wordComplexity 2 3 = 6 := wordComplexity_two_initial (by decide) (by decide)
  have h4 : wordComplexity 2 4 = 8 := wordComplexity_two_initial (by decide) (by decide)
  have h5 : wordComplexity 2 5 = 10 := wordComplexity_two_initial (by decide) (by decide)
  have h6 : wordComplexity 2 6 = 14 := wordComplexity_two_first_branch 0 (by decide) (by decide)
  have h7 : wordComplexity 2 7 = 18 := wordComplexity_two_first_branch 0 (by decide) (by decide)
  have h8 : wordComplexity 2 8 = 22 := wordComplexity_two_first_branch 0 (by decide) (by decide)
  have h9 : wordComplexity 2 9 = 24 := wordComplexity_two_second_branch 0 (by decide) (by decide)
  have h10 : wordComplexity 2 10 = 26 := wordComplexity_two_second_branch 0 (by decide) (by decide)
  have h11 : wordComplexity 2 11 = 28 := wordComplexity_two_second_branch 0 (by decide) (by decide)
  have h12 : wordComplexity 2 12 = 30 := wordComplexity_two_second_branch 0 (by decide) (by decide)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  norm_num [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-! ### Complete complexity description for `m = 3` -/

/-- Recurrence for `wordComplexity 3` at multiples of `16`:
`wordComplexity 3 (16 * q) = wordComplexity 3 q + 15 * wordComplexity 3 (q + 1)` for `q ≥ 2`. -/
theorem wordComplexity_three_recurrence_zero {q : ℕ} (hq : 2 ≤ q) :
    wordComplexity 3 (16 * q) = wordComplexity 3 q + 15 * wordComplexity 3 (q + 1) := by
  have h := wordComplexity_recurrence_zero (m := 3) (by decide) q hq
  simpa [blockLen_three] using h

/-- Recurrence for `wordComplexity 3` at nonzero residues `1 ≤ r ≤ 15` modulo `16`:
`wordComplexity 3 (16 * q + r) = (17 - r) * wordComplexity 3 (q + 1) +
(r - 1) * wordComplexity 3 (q + 2)` for `q ≥ 2`. -/
theorem wordComplexity_three_recurrence_pos {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (hr1 : 1 ≤ r)
    (hr15 : r ≤ 15) :
    wordComplexity 3 (16 * q + r) =
      (17 - r) * wordComplexity 3 (q + 1) + (r - 1) * wordComplexity 3 (q + 2) := by
  have h := wordComplexity_recurrence_pos (m := 3) (by decide) q hq r hr1
    (by simpa [blockLen_three] using hr15)
  simpa [blockLen_three] using h

private lemma etaBit_three : etaBit 3 = false := by decide

private lemma thetaPattern_three {r : ℕ} (hr : r ≤ 14) :
    thetaPattern 3 r = decide (r % 2 = 0) := by
  have hr1 : r + 1 < 16 := by omega
  have hlt : padicValNat 2 (r + 1) < 4 := by
    have hdvd : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 (r + 1)
    have hle : 2 ^ padicValNat 2 (r + 1) ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hdvd
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hle.trans_lt hr1)
  rw [thetaPattern_def]
  rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
  · have hndvd : ¬ 2 ∣ r + 1 := by omega
    have hv : padicValNat 2 (r + 1) = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd
    rw [hv, gammaFn_zero, hmod]
    rfl
  · have hdvd : 2 ∣ r + 1 := by omega
    have hvpos : 1 ≤ padicValNat 2 (r + 1) := by
      rw [Nat.padicValNat_def]
      exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        pow_succ_multiplicity_not_dvd (p := 2) (Nat.succ_ne_zero r) (by simpa [h0] using hdvd)
    have hg1 : gammaFn 3 1 = false := by decide
    have hg2 : gammaFn 3 2 = false := by decide
    have hg3 : gammaFn 3 3 = false := by decide
    rw [hmod]
    rcases (show padicValNat 2 (r + 1) = 1 ∨ padicValNat 2 (r + 1) = 2 ∨
        padicValNat 2 (r + 1) = 3 by omega) with h | h | h <;> rw [h] <;> simp [hg1, hg2, hg3]

private lemma derivWord_three_internal {q r : ℕ} (hr : r ≤ 14) :
    derivWord 3 (16 * q + r) = decide (r % 2 = 0) := by
  have h := derivWord_block_internal (m := 3) (q := q) (r := r) (by decide)
    (by simpa [blockLen_three] using hr)
  rw [blockLen_three, mul_comm q 16, thetaPattern_three hr] at h
  exact h

private lemma derivWord_three_end (q : ℕ) :
    derivWord 3 (16 * q + 15) = derivWord 3 q := by
  rw [mul_comm 16 q]
  have h := derivWord_block_end (m := 3) (by decide) q
  simpa [blockLen_three, etaBit_three] using h

private def letter3 (a b : Bool) (k : ℕ) : Bool :=
  if k = 15 then a else if k = 31 then b else decide (k % 2 = 0)

private def slice3 (a b : Bool) (s L : ℕ) : List Bool :=
  (List.range L).map fun t ↦ letter3 a b (s + t)

private def seedFactors3 (L : ℕ) : Finset (List Bool) :=
  ([(true, false), (false, true), (true, true)].flatMap fun p ↦
    (List.range 16).map fun s ↦ slice3 p.1 p.2 s L).toFinset

private lemma derivWord_three_add_eq_letter3 {q s t : ℕ} (hs : s < 16) (ht : t < 30) :
    derivWord 3 (16 * q + s + t) = letter3 (derivWord 3 q) (derivWord 3 (q + 1)) (s + t) := by
  have hst : s + t ≤ 44 := by omega
  dsimp [letter3]
  by_cases h15 : s + t = 15
  · rw [ite_eq_left h15, Nat.add_assoc, h15, derivWord_three_end]
  · rw [ite_eq_right h15]
    by_cases h31 : s + t = 31
    · rw [ite_eq_left h31, show 16 * q + s + t = 16 * (q + 1) + 15 by omega,
        derivWord_three_end]
    · rw [ite_eq_right h31]
      rcases (show s + t ≤ 14 ∨ (16 ≤ s + t ∧ s + t ≤ 30) ∨ 32 ≤ s + t by omega) with
        h | ⟨h1, h2⟩ | h
      · rw [Nat.add_assoc, derivWord_three_internal h]
      · have hidx : 16 * q + s + t = 16 * (q + 1) + (s + t - 16) := by omega
        rw [hidx, derivWord_three_internal (by omega),
          show (s + t - 16) % 2 = (s + t) % 2 by omega]
      · have hidx : 16 * q + s + t = 16 * (q + 2) + (s + t - 32) := by omega
        rw [hidx, derivWord_three_internal (by omega),
          show (s + t - 32) % 2 = (s + t) % 2 by omega]

private lemma infSlice_derivWord_three_eq_slice3 {q s L : ℕ} (hs : s < 16) (hL : L ≤ 30) :
    InfiniteWord.infSlice (derivWord 3) (16 * q + s) L =
      slice3 (derivWord 3 q) (derivWord 3 (q + 1)) s L := by
  refine List.ext_getElem (by simp [slice3]) fun t ht₁ ht₂ ↦ ?_
  have ht : t < L := by simpa using ht₁
  rw [InfiniteWord.getElem_infSlice]
  change derivWord 3 (16 * q + s + t) =
    ((List.range L).map fun t ↦ letter3 (derivWord 3 q) (derivWord 3 (q + 1)) (s + t))[t]'(by
      simp only [List.length_map, List.length_range]; exact ht)
  rw [List.getElem_map, List.getElem_range]
  exact derivWord_three_add_eq_letter3 hs (by omega)

private lemma derivWord_three_values :
    derivWord 3 0 = true ∧ derivWord 3 1 = false ∧ derivWord 3 2 = true ∧
      derivWord 3 14 = true ∧ derivWord 3 15 = true := by
  have h0 : derivWord 3 0 = true := by
    simpa using derivWord_three_internal (q := 0) (r := 0) (by decide)
  have h1 : derivWord 3 1 = false := by
    simpa using derivWord_three_internal (q := 0) (r := 1) (by decide)
  have h2 : derivWord 3 2 = true := by
    simpa using derivWord_three_internal (q := 0) (r := 2) (by decide)
  have h14 : derivWord 3 14 = true := by
    simpa using derivWord_three_internal (q := 0) (r := 14) (by decide)
  have h15 : derivWord 3 15 = true := by
    have := derivWord_three_end 0
    simpa [h0] using this
  exact ⟨h0, h1, h2, h14, h15⟩

private lemma derivComplexity_three_eq_card_seedFactors3 {L : ℕ} (hL : L ≤ 30) :
    derivComplexity 3 L = (seedFactors3 L).card := by
  classical
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord 3) L
  rw [derivComplexity_def, InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext u
  rw [Set.Finite.mem_toFinset, InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  simp only [seedFactors3, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  obtain ⟨h0, h1, h2, h14, h15⟩ := derivWord_three_values
  constructor
  · rintro ⟨i, rfl⟩
    let q := i / 16
    let s := i % 16
    have hs : s < 16 := Nat.mod_lt i (by decide)
    have hi : i = 16 * q + s := (Nat.div_add_mod i 16).symm
    have hnot00 : ¬ (derivWord 3 q = false ∧ derivWord 3 (q + 1) = false) := by
      rintro ⟨hq0, hq1⟩
      refine not_mem_oneSidedWordFactors_false_false_derivWord (m := 3) (by decide) ⟨q, ?_⟩
      refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      have hj : j < 2 := by simpa using hj₁
      rw [InfiniteWord.getElem_infSlice]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [hq0, hq1]
    have hmem_pair : (derivWord 3 q, derivWord 3 (q + 1)) = (true, false) ∨
        (derivWord 3 q, derivWord 3 (q + 1)) = (false, true) ∨
        (derivWord 3 q, derivWord 3 (q + 1)) = (true, true) := by
      cases ha : derivWord 3 q <;> cases hb : derivWord 3 (q + 1)
      · exact absurd ⟨ha, hb⟩ hnot00
      · right; left; rfl
      · left; rfl
      · right; right; rfl
    refine ⟨(derivWord 3 q, derivWord 3 (q + 1)), hmem_pair, s, hs, ?_⟩
    rw [hi, infSlice_derivWord_three_eq_slice3 hs hL]
  · rintro ⟨p, rfl | rfl | rfl, s, hs, rfl⟩
    · refine ⟨16 * 0 + s, ?_⟩
      rw [infSlice_derivWord_three_eq_slice3 hs hL, h0, h1]
    · refine ⟨16 * 1 + s, ?_⟩
      rw [infSlice_derivWord_three_eq_slice3 hs hL, h1, h2]
    · refine ⟨16 * 14 + s, ?_⟩
      rw [infSlice_derivWord_three_eq_slice3 hs hL, h14, h15]

private lemma wordComplexity_three_seed_list :
    (List.range 31).map (fun L ↦ 2 * (seedFactors3 L).card) =
      [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40,
       44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92] := by
  decide

/-- Finite seed `wordComplexity 3 1` through `wordComplexity 3 31` for `m = 3` (`B = 16`). -/
theorem wordComplexity_three_seed :
    (List.range 31).map (fun i ↦ wordComplexity 3 (i + 1)) =
      [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40,
       44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92] := by
  rw [← wordComplexity_three_seed_list]
  refine List.map_congr_left fun L hL ↦ ?_
  have hL_lt : L < 31 := List.mem_range.mp hL
  rw [wordComplexity_eq_two_mul_derivComplexity (by decide) (by omega), Nat.add_sub_cancel,
    derivComplexity_three_eq_card_seedFactors3 (by omega)]

/-- Explicit recurrence application at `m = 3` and `n = 32`: `wordComplexity 3 32 = 94`. -/
theorem wordComplexity_three_32 : wordComplexity 3 32 = 94 := by
  have hrec : wordComplexity 3 32 = wordComplexity 3 2 + 15 * wordComplexity 3 3 := by
    simpa using wordComplexity_three_recurrence_zero (q := 2) le_rfl
  have hget1 : ((List.range 31).map (fun i ↦ wordComplexity 3 (i + 1)))[1]? = some 4 := by
    rw [wordComplexity_three_seed]
    rfl
  have hget2 : ((List.range 31).map (fun i ↦ wordComplexity 3 (i + 1)))[2]? = some 6 := by
    rw [wordComplexity_three_seed]
    rfl
  have hw2 : wordComplexity 3 2 = 4 := by
    simpa [List.getElem?_map, List.getElem?_range] using hget1
  have hw3 : wordComplexity 3 3 = 6 := by
    simpa [List.getElem?_map, List.getElem?_range] using hget2
  rw [hrec, hw2, hw3]

end Papers.arxiv_2604_06243
