module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Covering Sequences and
   Covering-Sequences Codes", arXiv:2607.14840 (v1), https://arxiv.org/abs/2607.14840. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14840.NonBinaryHamming
public import Papers.arxiv_2607_14840.InterleavingExamples

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2607.14840v1`

This module provides compiling counterexamples on the paper's genuine coding-theoretic carriers
for the two statement discrepancies recorded in `README.md#formalization-notes`:

1. **Repunit-prime Construction MC length bound (`CoverCyclic.tex:563`)**: for the repunit-prime
   parameters `(q, r) = (2, 2)` (`n = 3`) realized on `nonBinaryHammingCode (ZMod 2) 2 α` over
   `GaloisField 2 2` (as well as `(2, 3)` and `(4, 2)`), the Construction MC extended-orbit
   length sum `M * (q^r - 1 + n - 1) + q + 2 * (n - 1)` exceeds `q^(n - r) * (q / (q - 1))`
   (`6 > 4` at `(2, 2)`).
2. **Double binary Hamming tuple length (`CoverCyclic.tex:668-674`, Example 1)**: for `r = 2` on
   `doubleBinaryHammingCode 2 α` over `GaloisField 2 2`, the Construction MC sequence of length
   `≤ 44` is a `(2^(r+1) - 2, 2)_2 = (6, 2)_2`-covering sequence rather than a
   `(2^(r+2) - 2, 2)_2 = (14, 2)_2`-covering sequence, since any `(14, 2)_2`-covering sequence
   must have length at least `⌈2^14 / V_2(14, 2)⌉ = 155 > 44`.

## Main declarations

* `Papers.«arxiv-2607.14840».repunitPrime_length_bound_counterexample_q_two_r_two`
* `Papers.«arxiv-2607.14840».repunitPrime_length_bound_counterexample_small_cases`
* `Papers.«arxiv-2607.14840».doubleBinaryHamming_tuple_length_counterexample_r_two`

## Source correspondence

* `CoverCyclic.tex`: lines 561–564 (`\label{sec:nonbinary}`) and
  lines 668–674 (`\label{ex:doubHamm}`).

-/

public section

open Finset Function InformationTheory Set TauCeti

namespace Papers.arxiv_2607_14840

local instance instFactPrimeTwoErrata : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Counterexample to `CoverCyclic.tex:563` at `(q, r) = (2, 2)` (`n = 3`)**: on the genuine
repunit-prime Hamming code `nonBinaryHammingCode (ZMod 2) 2 α` over `K = GaloisField 2 2`,
`n = 3` is prime and the code is a `1`-perfect `(3, 3, 1)_2`-CSC of dimension `1`, yet the
Construction MC extended-orbit length sum `M * (q^r - 1 + n - 1) + q + 2 * (n - 1)` equals `6`,
exceeding the claimed upper bound `q^(n - r) * (q / (q - 1)) = 4`. -/
theorem repunitPrime_length_bound_counterexample_q_two_r_two :
    ∃ (α : (GaloisField 2 2)ˣ),
      orderOf α = Fintype.card (ZMod 2) ^ 2 - 1 ∧
      let q := Fintype.card (ZMod 2)
      let n := (q ^ 2 - 1) / (q - 1)
      let M : ℕ := (q ^ (n - 2) - q) / (n * (q - 1))
      n = 3 ∧ Nat.Prime n ∧
        Module.finrank (ZMod 2) (nonBinaryHammingCode (ZMod 2) 2 α) = 1 ∧
        coveringRadius (nonBinaryHammingCode (ZMod 2) 2 α :
          Set (Fin n → ZMod 2)) = 1 ∧
        ¬ ((M : ℝ) * ((q : ℝ) ^ 2 - 1 + (n : ℝ) - 1) + (q : ℝ) + 2 * ((n : ℝ) - 1) ≤
            (q : ℝ) ^ (n - 2) * ((q : ℝ) / ((q : ℝ) - 1))) := by
  have hcardK : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    rw [hcardK, Nat.card_eq_fintype_card, ZMod.card] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hα : orderOf α = Fintype.card (ZMod 2) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units, hcardK, ZMod.card]
    decide
  refine ⟨α, hα, ?_⟩
  dsimp only
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hn3 : (Fintype.card (ZMod 2) ^ 2 - 1) / (Fintype.card (ZMod 2) - 1) = 3 := by
    rw [hq2]; decide
  refine ⟨hn3, hn3.symm ▸ (by decide : Nat.Prime 3), ?_, ?_, ?_⟩
  · rw [finrank_nonBinaryHammingCode α hr hα, hq2]; decide
  · exact coveringRadius_nonBinaryHammingCode (by decide) α hr hα
  · rw [hq2]
    norm_num

/-- Verification of the arithmetic failure of `CoverCyclic.tex:563` for all three small repunit
primes `(q, r) ∈ {(2, 2), (2, 3), (4, 2)}` (`n ∈ {3, 7, 5}`). -/
theorem repunitPrime_length_bound_counterexample_small_cases :
    (∀ q r : ℕ, (q = 2 ∧ r = 2) ∨ (q = 2 ∧ r = 3) ∨ (q = 4 ∧ r = 2) →
      let n := (q ^ r - 1) / (q - 1)
      let M := (q ^ (n - r) - q) / (n * (q - 1))
      Nat.Prime n ∧
        ¬ ((M : ℝ) * ((q : ℝ) ^ r - 1 + (n : ℝ) - 1) + (q : ℝ) + 2 * ((n : ℝ) - 1) ≤
            (q : ℝ) ^ (n - r) * ((q : ℝ) / ((q : ℝ) - 1)))) := by
  intro q r hqr
  rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by decide, ?_⟩; norm_num
  · refine ⟨by decide, ?_⟩; norm_num
  · refine ⟨by decide, ?_⟩; norm_num

/-- **Counterexample to `CoverCyclic.tex:668-674` (Example 1) at `r = 2`**: on the genuine
double binary Hamming code `doubleBinaryHammingCode 2 α` over `GaloisField 2 2`, the code has
length `2^(2 + 1) - 2 = 6` and dimension `2`, so Construction MC produces a `(6, 2)_2`-covering
sequence of length `≤ 44`, whereas no binary sequence of length `≤ 44` can be a
`(2^(2 + 2) - 2, 2)_2 = (14, 2)_2`-covering sequence. -/
theorem doubleBinaryHamming_tuple_length_counterexample_r_two :
    ∃ (α : (GaloisField 2 2)ˣ) (S : List (ZMod 2)),
      orderOf α = 2 ^ 2 - 1 ∧
      S.length ≤ 44 ∧
      IsCoveringSequence S (2 ^ (2 + 1) - 2) 2 ∧
      ¬ IsCoveringSequence S (2 ^ (2 + 2) - 2) 2 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hα : orderOf α = 2 ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units,
      GaloisField.card 2 2 (by decide)]
  let C₂ := doubleBinaryHammingCode 2 α
  let _ : Fintype C₂ := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) C₂ = 2 :=
    finrank_doubleBinaryHammingCode (by decide) hcardK hα
  have hcardC : Fintype.card C₂ = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin]; decide
  let e : Fin 4 ≃ C₂ := (Fintype.equivFinOfCardEq hcardC).symm
  let ext : Fin 4 → List (ZMod 2) := fun i ↦
    extendedWord (List.ofFn (e i).1) ((2 ^ 2 - 1) * 2) ((2 ^ 2 - 1) * 2)
      (by decide) (by simp)
  let chain : CycleMergeChain (ZMod 2) 4 := trivialMergeChain ext
  have hS_len : (mergedSequence chain).length = 44 := by
    rw [length_mergedSequence_eq_sum]
    have hterm : ∀ i : Fin 4, (chain.leftPart i).length = 11 := fun i ↦ by
      simp [chain, ext, length_extendedWord]
    simp [hterm]
  have hS_ne : mergedSequence chain ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hS_len; omega
  have hS_cov6 : IsCoveringSequence (mergedSequence chain) 6 2 := by
    have hcsc := isCoveringSequenceCode_doubleBinaryHammingCode (by decide : 2 ≤ 2) hcardK hα
    have hcov_ext : ∀ c ∈ List.ofFn '' (C₂ : Set (Fin ((2 ^ 2 - 1) * 2) → ZMod 2)),
        ∃ (i : Fin 4) (ℓ : ℕ) (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length),
          chain.extWord i = extendedWord c ℓ ((2 ^ 2 - 1) * 2) hper.1 hℓc := by
      rintro c ⟨v, hv, rfl⟩
      refine ⟨e.symm ⟨v, hv⟩, ((2 ^ 2 - 1) * 2), hasPeriod_length (by simp), by simp, ?_⟩
      simp [chain, ext]
    exact mergedSequence_isCoveringSequence chain hcsc (by decide) hS_ne hcov_ext
  have hS_not_cov14 : ¬ IsCoveringSequence (mergedSequence chain) 14 2 := by
    rw [isCoveringSequence_def]
    rintro ⟨_, hrad⟩
    have hbound := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
      (cyclicTuples_nonempty_iff.mpr hS_ne) hrad
    have hcard_tup : Nat.card (cyclicTuples (mergedSequence chain) 14) ≤ 44 := by
      have himg : cyclicTuples (mergedSequence chain) 14 =
          ((Finset.univ.image (cyclicTuple (mergedSequence chain) 14) :
            Finset (Fin 14 → ZMod 2)) : Set (Fin 14 → ZMod 2)) := by
        ext w; simp [eq_comm]
      rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp [hS_len])
    rw [Fintype.card_fin, ZMod.card, hammingBallVolume_def] at hbound
    have hvol : ∑ j ∈ Finset.range 3, Nat.choose 14 j * (2 - 1) ^ j = 106 := by decide
    rw [hvol] at hbound
    omega
  exact ⟨α, mergedSequence chain, hα, hS_len.le, hS_cov6, hS_not_cov14⟩

end Papers.arxiv_2607_14840
