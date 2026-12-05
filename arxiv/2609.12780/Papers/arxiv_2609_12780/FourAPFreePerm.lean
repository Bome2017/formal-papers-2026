module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho,
"A 4AP-free permutation of the positive integers", arXiv:2609.12780 (v1),
https://arxiv.org/abs/2609.12780v1. Original paper copyright (c) 2026 Boon Suan Ho,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_12780/README.md.
-/

public import Papers.arxiv_2609_12780.SafeExtension

/-!
# Explicit 4AP-Free Permutations of the Natural and Positive Integers

This file completes the formalization of Boon Suan Ho, *A 4AP-free permutation of the positive
integers* (`arXiv:2609.12780v1`), constructing the explicit computable 4AP-free permutations of `ℕ`
and `ℕ+` and proving the main existence theorem.

Starting from the empty word `Nat.fourAPFreePrefix 0 = []`, each stage
`Nat.fourAPFreePrefix (n + 1)` applies the recursive safe-word extension `Nat.extendBitsWord` with
singleton target set `{n}`. Because every finite stage is duplicate-free and safe, forms a prefix of
the next stage, and places `n` by stage `n + 1`, the growing chain determines a computable
permutation `Nat.fourAPFreePerm : Equiv.Perm ℕ` avoiding all four-term arithmetic progressions with
nonzero integer common difference. Conjugating by `Nat.succPNatEquiv` (shifting indices and values
by `+ 1`) yields the explicit computable 4AP-free permutation `PNat.fourAPFreePerm : Equiv.Perm ℕ+`
beginning `1, 2, 4, 3, 12, 8, 16, 10, 6, 7, 5, ...`.

## Main declarations

* `Nat.fourAPFreePrefix`, `Nat.isSafeBitsWord_fourAPFreePrefix`, `Nat.nodup_fourAPFreePrefix`,
  `Nat.isFourAPFreeOrder_bitsCompletionLt_fourAPFreePrefix`, `Nat.prefix_fourAPFreePrefix`,
  `Nat.prefix_fourAPFreePrefix_of_le`, `Nat.mem_fourAPFreePrefix_succ`,
  `Nat.lt_length_fourAPFreePrefix_succ`: iterated safe prefixes `P^(n)` and their safety,
  monotonicity, and exhaustion properties.
* `Nat.fourAPFreePerm`, `Nat.fourAPFreePerm_eq_getElem_of_lt`, `Nat.isFourAPFreeNat_fourAPFreePerm`,
  `Nat.exists_isFourAPFreeNat`: explicit computable 4AP-free permutation of `ℕ`, finite-stage
  evaluation, and existence of a 4AP-free permutation of `ℕ`.
* `Nat.fourAPFreePrefix_one`, `Nat.fourAPFreePrefix_two`, `Nat.fourAPFreePrefix_three`,
  `Nat.fourAPFreePrefix_four`, `Nat.fourAPFreePrefix_five`, `Nat.map_fourAPFreePerm_range_eleven`:
  explicit finite-stage evaluations and the 11-term initial prefix
  `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]`.
* `PNat.fourAPFreePerm`, `PNat.fourAPFreePerm_succPNatEquiv`,
  `PNat.fourAPFreePerm_succPNatEquiv_eq_of_lt`, `PNat.fourAPFreePerm_eq_getElem_of_lt`,
  `PNat.isFourAPFreePNat_fourAPFreePerm`, `PNat.map_val_fourAPFreePerm_range_eleven`: explicit
  computable 4AP-free permutation of `ℕ+`, finite-stage evaluation, and the 11-term initial prefix
  `[1, 2, 4, 3, 12, 8, 16, 10, 6, 7, 5]`.
* `PNat.exists_isFourAPFreePNat`, `PNat.exists_perm_no_fourAP_subsequence`,
  `PNat.exists_perm_no_fourAP_strictMono`: main existence theorem for a 4AP-free permutation of the
  positive integers.

## Source correspondence

* Main theorem statement (`4ap.tex`, lines 71–78):
  `PNat.exists_isFourAPFreePNat`, `PNat.exists_perm_no_fourAP_subsequence`,
  `PNat.exists_perm_no_fourAP_strictMono`.
* Reduction from `ℕ+` to `ℕ` by adding `1` (`4ap.tex`, lines 79–80, 329–331):
  `PNat.fourAPFreePerm`, `PNat.fourAPFreePerm_succPNatEquiv`,
  `PNat.isFourAPFreePNat_fourAPFreePerm`.
* Iterated safe prefixes $P^{(n)}$ and union construction of the 4AP-free permutation of
  $\mathbb{N}_0$ (`4ap.tex`, lines 318–329, 335–343):
  `Nat.fourAPFreePrefix`, `Nat.isSafeBitsWord_fourAPFreePrefix`, `Nat.nodup_fourAPFreePrefix`,
  `Nat.isFourAPFreeOrder_bitsCompletionLt_fourAPFreePrefix`, `Nat.prefix_fourAPFreePrefix`,
  `Nat.prefix_fourAPFreePrefix_of_le`, `Nat.mem_fourAPFreePrefix_succ`,
  `Nat.lt_length_fourAPFreePrefix_succ`, `Nat.fourAPFreePerm`,
  `Nat.isFourAPFreeNat_fourAPFreePerm`, `Nat.exists_isFourAPFreeNat`.
* Explicit initial prefixes on $\mathbb{N}_0$ and $\mathbb{N}$ (`4ap.tex`, lines 341–350):
  `Nat.fourAPFreePrefix_five`, `Nat.map_fourAPFreePerm_range_eleven`,
  `PNat.map_val_fourAPFreePerm_range_eleven`.
* Finite-stage computation of the $j$-th entry (`4ap.tex`, lines 351–354):
  `Nat.fourAPFreePerm_eq_getElem_of_lt`, `PNat.fourAPFreePerm_succPNatEquiv_eq_of_lt`,
  `PNat.fourAPFreePerm_eq_getElem_of_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12780

namespace Nat

/-! ### Iterated safe prefix words `Nat.fourAPFreePrefix` -/

/-- Growing chain of safe duplicate-free prefix words obtained by starting with the empty word `[]`
at stage `0` and iteratively extending stage `n` by `{n}` via `Nat.extendBitsWord`. -/
def fourAPFreePrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 => extendBitsWord (fourAPFreePrefix n) {n}

/-- Propositional unfolding equality for `Nat.fourAPFreePrefix`. -/
theorem fourAPFreePrefix_def (n : ℕ) :
    fourAPFreePrefix n =
      match n with
      | 0 => []
      | m + 1 => extendBitsWord (fourAPFreePrefix m) {m} := by
  cases n <;> rfl

/-- Stage `0` of `Nat.fourAPFreePrefix` is the empty word `[]`. -/
@[simp, grind =]
theorem fourAPFreePrefix_zero : fourAPFreePrefix 0 = [] :=
  rfl

/-- Stage `n + 1` of `Nat.fourAPFreePrefix` extends stage `n` by `{n}` via `Nat.extendBitsWord`. -/
@[simp, grind =]
theorem fourAPFreePrefix_succ (n : ℕ) :
    fourAPFreePrefix (n + 1) = extendBitsWord (fourAPFreePrefix n) {n} :=
  rfl

/-- Every finite stage `Nat.fourAPFreePrefix n` is a safe word. -/
theorem isSafeBitsWord_fourAPFreePrefix (n : ℕ) : IsSafeBitsWord (fourAPFreePrefix n) := by
  induction n with
  | zero => exact isSafeBitsWord_nil
  | succ m ih => exact isSafeBitsWord_extendBitsWord ih {m}

/-- Every finite stage `Nat.fourAPFreePrefix n` has no duplicate entries. -/
@[simp]
theorem nodup_fourAPFreePrefix (n : ℕ) : (fourAPFreePrefix n).Nodup :=
  (isSafeBitsWord_fourAPFreePrefix n).nodup

/-- For every `n : ℕ`, the completion order `Nat.bitsCompletionLt (Nat.fourAPFreePrefix n)` is
4AP-free. -/
theorem isFourAPFreeOrder_bitsCompletionLt_fourAPFreePrefix (n : ℕ) :
    IsFourAPFreeOrder (bitsCompletionLt (fourAPFreePrefix n)) :=
  (isSafeBitsWord_fourAPFreePrefix n).isFourAPFreeOrder

/-- Each stage `Nat.fourAPFreePrefix n` is a prefix of `Nat.fourAPFreePrefix (n + 1)`. -/
theorem prefix_fourAPFreePrefix (n : ℕ) :
    fourAPFreePrefix n <+: fourAPFreePrefix (n + 1) :=
  prefix_extendBitsWord (isSafeBitsWord_fourAPFreePrefix n) {n}

/-- Monotonicity of `Nat.fourAPFreePrefix`: whenever `m ≤ n`, `Nat.fourAPFreePrefix m` is a prefix
of `Nat.fourAPFreePrefix n`. -/
theorem prefix_fourAPFreePrefix_of_le {m n : ℕ} (hmn : m ≤ n) :
    fourAPFreePrefix m <+: fourAPFreePrefix n := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (prefix_fourAPFreePrefix _)

/-- Every natural number `n` belongs to `Nat.fourAPFreePrefix (n + 1)`. -/
theorem mem_fourAPFreePrefix_succ (n : ℕ) : n ∈ fourAPFreePrefix (n + 1) :=
  mem_extendBitsWord_of_mem (isSafeBitsWord_fourAPFreePrefix n) (Finset.mem_singleton_self n)

/-- Every natural number `m < n` belongs to `Nat.fourAPFreePrefix n`. -/
theorem mem_fourAPFreePrefix_of_lt {m n : ℕ} (hmn : m < n) : m ∈ fourAPFreePrefix n :=
  (prefix_fourAPFreePrefix_of_le hmn).subset (mem_fourAPFreePrefix_succ m)

/-- Stage `Nat.fourAPFreePrefix (j + 1)` has length strictly greater than `j`. -/
theorem lt_length_fourAPFreePrefix_succ (j : ℕ) :
    j < (fourAPFreePrefix (j + 1)).length :=
  lt_length_of_prefixChain prefix_fourAPFreePrefix mem_fourAPFreePrefix_succ j

/-! ### Explicit computable 4AP-free permutation of `ℕ` -/

/-- Explicit computable 4AP-free permutation of `ℕ`, obtained as the limit of the nested safe
prefixes `Nat.fourAPFreePrefix n`. -/
def fourAPFreePerm : Equiv.Perm ℕ :=
  permOfPrefixChain fourAPFreePrefix nodup_fourAPFreePrefix
    prefix_fourAPFreePrefix mem_fourAPFreePrefix_succ

/-- Propositional unfolding equality for `Nat.fourAPFreePerm`. -/
theorem fourAPFreePerm_def :
    fourAPFreePerm =
      permOfPrefixChain fourAPFreePrefix nodup_fourAPFreePrefix
        prefix_fourAPFreePrefix mem_fourAPFreePrefix_succ :=
  rfl

/-- The `j`-th term of `Nat.fourAPFreePerm` is the `j`-th entry of
`Nat.fourAPFreePrefix (j + 1)`. -/
@[simp, grind =]
theorem fourAPFreePerm_apply (j : ℕ) :
    fourAPFreePerm j = (fourAPFreePrefix (j + 1))[j]'(lt_length_fourAPFreePrefix_succ j) := by
  rw [fourAPFreePerm_def, permOfPrefixChain_apply]

/-- The inverse index `Nat.fourAPFreePerm.symm x` is the position of `x` in
`Nat.fourAPFreePrefix (x + 1)`. -/
@[simp, grind =]
theorem fourAPFreePerm_symm_apply (x : ℕ) :
    fourAPFreePerm.symm x = (fourAPFreePrefix (x + 1)).idxOf x := by
  rw [fourAPFreePerm_def, permOfPrefixChain_symm_apply]

/-- Finite-stage evaluation of `Nat.fourAPFreePerm`: whenever `Nat.fourAPFreePrefix n` has length
strictly greater than `j`, its `j`-th entry equals `Nat.fourAPFreePerm j`. -/
theorem fourAPFreePerm_eq_getElem_of_lt {n j : ℕ}
    (hj : j < (fourAPFreePrefix n).length) :
    fourAPFreePerm j = (fourAPFreePrefix n)[j]'hj := by
  rw [fourAPFreePerm_def]
  exact permOfPrefixChain_eq_getElem_of_lt hj

/-- The explicit computable permutation `Nat.fourAPFreePerm` of `ℕ` is 4AP-free. -/
theorem isFourAPFreeNat_fourAPFreePerm : Equiv.Perm.IsFourAPFreeNat fourAPFreePerm := by
  rw [fourAPFreePerm_def]
  refine isFourAPFreeNat_permOfPrefixChain (baseLt := bitsLt)
    nodup_fourAPFreePrefix prefix_fourAPFreePrefix mem_fourAPFreePrefix_succ fun n ↦ ?_
  exact (isFourAPFreeOrder_bitsCompletionLt_fourAPFreePrefix n).congr
    fun x y ↦ iff_of_eq (bitsCompletionLt_def (fourAPFreePrefix n) x y).symm

/-- Existence of a 4AP-free permutation of `ℕ`. -/
theorem exists_isFourAPFreeNat : ∃ σ : Equiv.Perm ℕ, Equiv.Perm.IsFourAPFreeNat σ :=
  ⟨fourAPFreePerm, isFourAPFreeNat_fourAPFreePerm⟩

/-! ### Explicit finite-stage evaluations and 11-term initial-prefix benchmark on `ℕ` -/

private theorem reverseBitsWord_eq_of_pairwise {S : Finset ℕ} {L : List ℕ}
    (hto : L.toFinset = S) (hnodup : L.Nodup) (hpair : L.Pairwise (fun a b ↦ bitsLt b a)) :
    Finset.reverseBitsWord S = L := by
  have hperm : (Finset.reverseBitsWord S).Perm L := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_reverseBitsWord S) hnodup]
    intro x
    rw [Finset.mem_reverseBitsWord, ← hto, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₂ (bitsLt_asymm h₁))
    (Finset.pairwise_reverseBitsWord S) hpair

/-- Stage `1` of `Nat.fourAPFreePrefix` is `[0]`. -/
theorem fourAPFreePrefix_one : fourAPFreePrefix 1 = [0] :=
  extendBitsWord_benchmark_two.1

/-- Stage `2` of `Nat.fourAPFreePrefix` is `[0, 1]`. -/
theorem fourAPFreePrefix_two : fourAPFreePrefix 2 = [0, 1] := by
  rw [fourAPFreePrefix_succ, fourAPFreePrefix_one]
  exact extendBitsWord_benchmark_two.2.1

/-- Stage `3` of `Nat.fourAPFreePrefix` is `[0, 1, 3, 2]`. -/
theorem fourAPFreePrefix_three : fourAPFreePrefix 3 = [0, 1, 3, 2] := by
  rw [fourAPFreePrefix_succ, fourAPFreePrefix_two]
  exact extendBitsWord_benchmark_two.2.2

private theorem extendBitsWord_zero_singleton_empty : extendBitsWord [0] ∅ = [0] := by
  rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
  have hunion : ([0] : List ℕ).toFinset ∪ ∅ = {0} := by decide
  rw [hunion, Finset.reverseBitsWord_singleton]

private theorem extendBitsWord_zero_one_empty : extendBitsWord [0, 1] ∅ = [0, 1] := by
  rw [extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1] = [0] := by decide
  have ho : oddSubword [0, 1] = [0] := by decide
  rw [he, ho, Finset.evenHalfPreimage_empty, extendBitsWord_zero_singleton_empty]
  have hT₁ : Finset.oddHalfPreimage (∅ : Finset ℕ) ∪
      Finset.range (maxWordEntry (([0].drop [0].length).map (2 * ·))) = ∅ := by decide
  rw [hT₁, extendBitsWord_zero_singleton_empty]
  rfl

private theorem extendBitsWord_zero_one_singleton_one : extendBitsWord [0, 1] {1} = [0, 1] := by
  rw [extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1] = [0] := by decide
  have ho : oddSubword [0, 1] = [0] := by decide
  have hT₀ : Finset.evenHalfPreimage ({1} : Finset ℕ) = ∅ := by decide
  rw [he, ho, hT₀, extendBitsWord_zero_singleton_empty]
  have hT₁ : Finset.oddHalfPreimage ({1} : Finset ℕ) ∪
      Finset.range (maxWordEntry (([0].drop [0].length).map (2 * ·))) = {0} := by decide
  have hR₁ : extendBitsWord [0] {0} = [0] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
    have hunion : ([0] : List ℕ).toFinset ∪ {0} = {0} := by decide
    rw [hunion, Finset.reverseBitsWord_singleton]
  rw [hT₁, hR₁]
  rfl

/-- Stage `4` of `Nat.fourAPFreePrefix` is `[0, 1, 3, 2]` (since `3` is already present at stage
`3`). -/
theorem fourAPFreePrefix_four : fourAPFreePrefix 4 = [0, 1, 3, 2] := by
  rw [fourAPFreePrefix_succ, fourAPFreePrefix_three, extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1, 3, 2] = [0, 1] := by decide
  have ho : oddSubword [0, 1, 3, 2] = [0, 1] := by decide
  have hT₀ : Finset.evenHalfPreimage ({3} : Finset ℕ) = ∅ := by decide
  rw [he, ho, hT₀, extendBitsWord_zero_one_empty]
  have hT₁ : Finset.oddHalfPreimage ({3} : Finset ℕ) ∪
      Finset.range (maxWordEntry (([0, 1].drop [0, 1].length).map (2 * ·))) = {1} := by decide
  rw [hT₁, extendBitsWord_zero_one_singleton_one]
  rfl

private theorem extendBitsWord_zero_one_range_six :
    extendBitsWord [0, 1] (Finset.range 6) = [0, 1, 5, 3, 7, 4, 2] := by
  rw [extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1] = [0] := by decide
  have ho : oddSubword [0, 1] = [0] := by decide
  have hT₀ : Finset.evenHalfPreimage (Finset.range 6) = {0, 1, 2} := by decide
  have hR₀ : extendBitsWord [0] {0, 1, 2} = [0, 2, 1] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
    have hunion : ([0] : List ℕ).toFinset ∪ {0, 1, 2} = {0, 1, 2} := by decide
    rw [hunion]
    exact reverseBitsWord_eq_of_pairwise (by decide) (by decide) (by decide)
  rw [he, ho, hT₀, hR₀]
  have hT₁ : Finset.oddHalfPreimage (Finset.range 6) ∪
      Finset.range (maxWordEntry (([0, 2, 1].drop [0].length).map (2 * ·))) = {0, 1, 2, 3} := by
    decide
  have hR₁ : extendBitsWord [0] {0, 1, 2, 3} = [0, 2, 1, 3] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
    have hunion : ([0] : List ℕ).toFinset ∪ {0, 1, 2, 3} = {0, 1, 2, 3} := by decide
    rw [hunion]
    exact reverseBitsWord_eq_of_pairwise (by decide) (by decide) (by decide)
  rw [hT₁, hR₁]
  rfl

/-- Stage `5` of `Nat.fourAPFreePrefix` equals `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]`. -/
theorem fourAPFreePrefix_five :
    fourAPFreePrefix 5 = [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4] := by
  rw [fourAPFreePrefix_succ, fourAPFreePrefix_four, extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1, 3, 2] = [0, 1] := by decide
  have ho : oddSubword [0, 1, 3, 2] = [0, 1] := by decide
  have hT₀ : Finset.evenHalfPreimage ({4} : Finset ℕ) = {2} := by decide
  rw [he, ho, hT₀, extendBitsWord_benchmark_two.2.2]
  have hT₁ : Finset.oddHalfPreimage ({4} : Finset ℕ) ∪
      Finset.range (maxWordEntry (([0, 1, 3, 2].drop [0, 1].length).map (2 * ·))) =
        Finset.range 6 := by decide
  rw [hT₁, extendBitsWord_zero_one_range_six]
  rfl

/-- The first eleven values of `Nat.fourAPFreePerm` are `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]`. -/
theorem map_fourAPFreePerm_range_eleven :
    (List.range 11).map fourAPFreePerm = [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4] := by
  let L : List ℕ := [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]
  change (List.range 11).map fourAPFreePerm = L
  have hlen5 : (fourAPFreePrefix 5).length = 11 := by
    rw [fourAPFreePrefix_five]
    rfl
  refine List.ext_getElem (by simp [L]) fun j h₁ h₂ ↦ ?_
  have hj11 : j < 11 := by simpa using h₁
  have hj5 : j < (fourAPFreePrefix 5).length := hlen5.symm ▸ hj11
  simp only [List.getElem_map, List.getElem_range]
  rw [fourAPFreePerm_eq_getElem_of_lt hj5]
  simp only [fourAPFreePrefix_five, L]

end Nat

/-! ### Explicit computable 4AP-free permutation of `ℕ+` and main theorem -/

namespace PNat

/-- Explicit computable 4AP-free permutation of the positive integers `ℕ+`, obtained by lifting
`Nat.fourAPFreePerm` along `Nat.succPNatEquiv` (shifting both indices and values by `+ 1`). -/
def fourAPFreePerm : Equiv.Perm ℕ+ :=
  Equiv.Perm.liftPNat Nat.fourAPFreePerm

/-- Propositional unfolding equality for `PNat.fourAPFreePerm`. -/
theorem fourAPFreePerm_def :
    fourAPFreePerm = Equiv.Perm.liftPNat Nat.fourAPFreePerm :=
  rfl

/-- Explicit evaluation formula for `PNat.fourAPFreePerm` in terms of `Nat.fourAPFreePerm`. -/
@[simp, grind =]
theorem fourAPFreePerm_apply (x : ℕ+) :
    fourAPFreePerm x = ⟨Nat.fourAPFreePerm (x.val - 1) + 1, Nat.succ_pos _⟩ := by
  rw [fourAPFreePerm_def, Equiv.Perm.liftPNat_apply]

/-- Explicit evaluation formula for `PNat.fourAPFreePerm.symm` in terms of
`Nat.fourAPFreePerm.symm`. -/
@[simp, grind =]
theorem fourAPFreePerm_symm_apply (x : ℕ+) :
    fourAPFreePerm.symm x = ⟨Nat.fourAPFreePerm.symm (x.val - 1) + 1, Nat.succ_pos _⟩ := by
  rw [fourAPFreePerm_def, Equiv.Perm.liftPNat_symm, Equiv.Perm.liftPNat_apply]

/-- Evaluating `PNat.fourAPFreePerm` at `Nat.succPNatEquiv j` shifts `Nat.fourAPFreePerm j` by
`+ 1`. -/
@[grind =]
theorem fourAPFreePerm_succPNatEquiv (j : ℕ) :
    fourAPFreePerm (Nat.succPNatEquiv j) = Nat.succPNatEquiv (Nat.fourAPFreePerm j) := by
  rw [fourAPFreePerm_def, Equiv.Perm.liftPNat_succPNatEquiv]

/-- Finite-stage evaluation of `PNat.fourAPFreePerm` at `Nat.succPNatEquiv j`: whenever stage `n`
of `Nat.fourAPFreePrefix` has length strictly greater than `j`, the `(j + 1)`-st positive-integer
entry is `(Nat.fourAPFreePrefix n)[j] + 1`. -/
theorem fourAPFreePerm_succPNatEquiv_eq_of_lt {n j : ℕ}
    (hj : j < (Nat.fourAPFreePrefix n).length) :
    fourAPFreePerm (Nat.succPNatEquiv j) =
      ⟨(Nat.fourAPFreePrefix n)[j]'hj + 1, Nat.succ_pos _⟩ := by
  rw [fourAPFreePerm_succPNatEquiv, Nat.fourAPFreePerm_eq_getElem_of_lt hj,
    Nat.succPNatEquiv_apply]

/-- Finite-stage evaluation of `PNat.fourAPFreePerm` at `x : ℕ+`: whenever stage `n` of
`Nat.fourAPFreePrefix` has length strictly greater than `x.val - 1`, `PNat.fourAPFreePerm x` equals
`(Nat.fourAPFreePrefix n)[x.val - 1] + 1`. -/
theorem fourAPFreePerm_eq_getElem_of_lt {n : ℕ} {x : ℕ+}
    (hx : x.val - 1 < (Nat.fourAPFreePrefix n).length) :
    fourAPFreePerm x = ⟨(Nat.fourAPFreePrefix n)[x.val - 1]'hx + 1, Nat.succ_pos _⟩ := by
  rw [fourAPFreePerm_apply]
  congr 1
  rw [Nat.fourAPFreePerm_eq_getElem_of_lt hx]

/-- The explicit computable permutation `PNat.fourAPFreePerm` of `ℕ+` is 4AP-free. -/
theorem isFourAPFreePNat_fourAPFreePerm : Equiv.Perm.IsFourAPFreePNat fourAPFreePerm := by
  rw [fourAPFreePerm_def, Equiv.Perm.isFourAPFreePNat_liftPNat_iff]
  exact Nat.isFourAPFreeNat_fourAPFreePerm

/-- The first eleven values of `PNat.fourAPFreePerm` are `[1, 2, 4, 3, 12, 8, 16, 10, 6, 7, 5]`. -/
theorem map_val_fourAPFreePerm_range_eleven :
    (List.range 11).map (fun j ↦ (fourAPFreePerm (Nat.succPNatEquiv j)).val) =
      [1, 2, 4, 3, 12, 8, 16, 10, 6, 7, 5] := by
  have hfun : (fun j ↦ (fourAPFreePerm (Nat.succPNatEquiv j)).val) =
      (fun x ↦ x + 1) ∘ Nat.fourAPFreePerm := by
    ext j
    rw [Function.comp_apply, fourAPFreePerm_succPNatEquiv, Nat.succPNatEquiv_apply]
    rfl
  rw [hfun, ← List.map_map, Nat.map_fourAPFreePerm_range_eleven]
  rfl

/-- There exists a 4AP-free permutation of the positive integers `ℕ+`. -/
theorem exists_isFourAPFreePNat : ∃ σ : Equiv.Perm ℕ+, Equiv.Perm.IsFourAPFreePNat σ :=
  ⟨fourAPFreePerm, isFourAPFreePNat_fourAPFreePerm⟩

/-- There exists a permutation of the positive integers `ℕ+` containing no subsequence of the form
`a, a + r, a + 2 * r, a + 3 * r` with nonzero integer common difference `r` at strictly increasing
indices `i < j < k < l`. -/
theorem exists_perm_no_fourAP_subsequence :
    ∃ σ : Equiv.Perm ℕ+,
      ¬ ∃ (i j k l : ℕ+) (a r : ℤ),
        i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
          (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧ (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r :=
  ⟨fourAPFreePerm, (Equiv.Perm.isFourAPFreePNat_iff _).mp isFourAPFreePNat_fourAPFreePerm⟩

/-- There exists a permutation of the positive integers `ℕ+` admitting no strictly monotone
four-element subsequence `idx : Fin 4 → ℕ+` with `(σ (idx m) : ℤ) = a + m * r` for a nonzero
integer `r`. -/
theorem exists_perm_no_fourAP_strictMono :
    ∃ σ : Equiv.Perm ℕ+,
      ¬ ∃ (idx : Fin 4 → ℕ+) (a r : ℤ),
        StrictMono idx ∧ r ≠ 0 ∧ ∀ m : Fin 4, (σ (idx m) : ℤ) = a + (m : ℤ) * r :=
  ⟨fourAPFreePerm,
    (Equiv.Perm.isFourAPFreePNat_iff_strictMono _).mp isFourAPFreePNat_fourAPFreePerm⟩

end PNat

end Papers.arxiv_2609_12780

end
