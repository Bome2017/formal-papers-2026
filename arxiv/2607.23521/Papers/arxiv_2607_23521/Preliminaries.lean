module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Preliminaries: Dyck Words, Primitive Dyck Numbers, and Bounded Sumsets

This module formalizes the foundational language-theoretic and additive-combinatorial definitions
and preliminary lemmas for the study of additive representations by integers whose canonical binary
expansions are primitive Dyck words (`arXiv:2607.23521v1`). All declarations live in
`namespace Papers.arxiv_2607_23521`.

## Main declarations

- `DyckStep.toNat`, `DyckStep.toNat_U`, `DyckStep.toNat_D`, `DyckStep.toNat_injective`,
  `DyckStep.toNat_lt_two`: numeric digit encoding `U ↦ 1`, `D ↦ 0` of `DyckStep`.
- `wordVal`, `wordVal_def`, `wordVal_nil`, `wordVal_singleton`, `wordVal_append_singleton`,
  `wordVal_cons`, `wordVal_append`, `wordVal_replicate_one`, `mul_sub_one_wordVal_replicate_one`,
  `wordVal_two_replicate_one`, `wordVal_replicate_zero`: big-endian positional base-`b` evaluation
  `[w]_b` on digit lists.
- `binVal`, `binVal_def`, `binVal_nil`, `binVal_singleton`, `binVal_append_singleton`,
  `binVal_cons`, `binVal_append`, `binVal_lt_two_pow`, `binVal_inj_of_length_eq`, `binLangVal`,
  `binLangVal_def`, `mem_binLangVal_iff`: positional binary word value `[w]_2` and language image
  `val_2(L)`.
- `dyckLanguage`, `dyckLanguage_def`, `mem_dyckLanguage_iff`, `nil_mem_dyckLanguage`,
  `append_mem_dyckLanguage`, `even_length_of_mem_dyckLanguage`: the Dyck language `D` over
  `DyckStep`.
- `primitiveDyckLanguage`, `primitiveDyckLanguage_def`, `mem_primitiveDyckLanguage_iff`,
  `mem_primitiveDyckLanguage_iff_no_proper_balanced_prefix`,
  `mem_primitiveDyckLanguage_iff_existsUnique_nest`, `primitiveDyckLanguage_eq_mul`,
  `primitiveDyckLanguage_le_dyckLanguage`, `nil_notMem_primitiveDyckLanguage`,
  `two_le_length_of_mem_primitiveDyckLanguage`: the primitive Dyck language `D_P` and its
  characterization `D_P = {U} * D * {D}`.
- `primitiveDyckLanguage_inter_oneStarZeroStar`, `not_isRegular_primitiveDyckLanguage`:
  intersection identity `D_P ⊓ (U∗ * D∗) = {U^(n+1) D^(n+1) : n ≥ 0}` and non-regularity of `D_P`
  via `DFA.pumping_lemma`.
- `NpDPos`, `NpDPos_def`, `mem_NpDPos_iff`, `pos_of_mem_NpDPos`, `two_mem_NpDPos`,
  `twelve_mem_NpDPos`, `NpD`, `NpD_def`, `mem_NpD_iff`, `zero_mem_NpD`, `NpDPos_subset_NpD`,
  `mem_NpDPos_of_mem_NpD_of_pos`, `even_of_mem_NpD`: positive primitive Dyck numbers `val_2(D_P)`
  and the full set `N_pD = {0} ∪ val_2(D_P)`.
- `eq_two_or_dvd_four_of_mem_NpDPos`, `mod_four_eq_two_iff_of_mem_NpDPos`,
  `dvd_four_of_mem_NpDPos_of_ne_two`, `twelve_le_of_mem_NpDPos_of_ne_two`: modulo-`4`
  classification showing `2` is the unique positive primitive Dyck number congruent to `2` modulo
  `4`, while every other positive primitive Dyck number is divisible by `4` and at least `12`.
- `boundedSumset`, `boundedSumset_def`, `mem_boundedSumset_iff`, `zero_mem_boundedSumset`,
  `nsmul_subset_boundedSumset`, `boundedSumset_mono`, `boundedSumset_subset_of_subset`,
  `boundedSumset_zero`, `boundedSumset_one`, `boundedSumset_succ`,
  `mem_nsmul_insert_zero_iff_mem_boundedSumset`, `nsmul_insert_zero_eq_boundedSumset`,
  `boundedSumset_NpDPos_eq_nsmul_NpD`, `mem_boundedSumset_iff_exists_fin_sum`,
  `add_mem_boundedSumset`, `mem_boundedSumset_of_mem`: bounded sumsets `F_k(X) = ⋃ j ≤ k, j • X`.
- `Pset`, `Pset_def`, `mem_Pset_iff`, `Pset_eq_div_four`, `three_le_of_mem_Pset`,
  `zero_notMem_Pset`, `three_mem_Pset`, `NpD_eq_decomp`: halved positive family
  `P = {p : 4 * p ∈ N_pD ∧ 12 ≤ 4 * p}` and decomposition `N_pD = {0, 2} ∪ (4 * ·) '' P`.
- `repCount`, `repCount_def`, `exists_nsmul_NpDPos_of_even_pos`, `repCount_pos`,
  `mem_repCount_nsmul_NpDPos`, `repCount_le`, `le_repCount`, `repCount_le_iff_mem_boundedSumset`,
  `repCount_le_iff_mem_nsmul_NpD`, `repCount_eq_iff`, `repCount_eq_succ_iff_mem_nsmul_NpD`,
  `repCount_eq_iff_of_pos`, `repCount_eq_one_iff`: minimum number `r(N)` of positive primitive
  Dyck summands summing to `N`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 1 (, lines 107–118, 158–161):
    `dyckLanguage`, `primitiveDyckLanguage`, `primitiveDyckLanguage_eq_mul`,
    `primitiveDyckLanguage_inter_oneStarZeroStar`, `not_isRegular_primitiveDyckLanguage`, `NpD`,
    `repCount`.
  - Section 2 (, lines 203–271):
    `mem_dyckLanguage_iff`, `mem_primitiveDyckLanguage_iff`,
    `mem_primitiveDyckLanguage_iff_existsUnique_nest`, `wordVal`, `binVal`, `binLangVal`,
    `NpDPos`, `NpD`, `even_of_mem_NpD`,  (`eq_two_or_dvd_four_of_mem_NpDPos`,
    `mod_four_eq_two_iff_of_mem_NpDPos`, `dvd_four_of_mem_NpDPos_of_ne_two`), `boundedSumset`,
    `boundedSumset_NpDPos_eq_nsmul_NpD`, `\eqref{eq:P-def}` (`Pset`, `Pset_eq_div_four`), and
    `\eqref{eq:NpD-decomp}` (`NpD_eq_decomp`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise Computability

/-! ### 1. Dyck Steps and Positional Word Evaluation -/

/-- Numeric digit associated with a `DyckStep`: `1` for `DyckStep.U` and `0` for `DyckStep.D`. -/
def DyckStep.toNat : DyckStep → ℕ
  | .U => 1
  | .D => 0

/-- Evaluation of `DyckStep.toNat` on `DyckStep.U`. -/
@[simp, grind =]
theorem DyckStep.toNat_U : DyckStep.toNat DyckStep.U = 1 :=
  rfl

/-- Evaluation of `DyckStep.toNat` on `DyckStep.D`. -/
@[simp, grind =]
theorem DyckStep.toNat_D : DyckStep.toNat DyckStep.D = 0 :=
  rfl

/-- `DyckStep.toNat` is injective. -/
theorem DyckStep.toNat_injective : Function.Injective DyckStep.toNat := by
  intro a b hab
  cases a <;> cases b <;> simp_all

/-- Every `DyckStep` maps to a binary digit strictly less than `2`. -/
theorem DyckStep.toNat_lt_two (s : DyckStep) : DyckStep.toNat s < 2 := by
  cases s <;> decide

/-- Big-endian positional base-`b` value `[w]_b` of a list `w` of natural-number digits. -/
def wordVal (b : ℕ) (w : List ℕ) : ℕ :=
  Nat.ofDigits b w.reverse

/-- Definitional equality for `wordVal`. -/
theorem wordVal_def (b : ℕ) (w : List ℕ) : wordVal b w = Nat.ofDigits b w.reverse :=
  rfl

/-- The empty word has positional value `0` in every base. -/
@[simp]
theorem wordVal_nil (b : ℕ) : wordVal b [] = 0 :=
  rfl

/-- A single-digit word `[d]` has positional value `d` in every base. -/
@[simp]
theorem wordVal_singleton (b d : ℕ) : wordVal b [d] = d := by
  simp [wordVal]

/-- Appending a single least-significant digit `d` shifts the base-`b` value by `b` and adds `d`. -/
@[simp]
theorem wordVal_append_singleton (b : ℕ) (w : List ℕ) (d : ℕ) :
    wordVal b (w ++ [d]) = wordVal b w * b + d := by
  simp [wordVal, Nat.ofDigits_cons]
  ring

/-- Prepending a most-significant digit `d` adds `d * b ^ w.length` to `wordVal b w`. -/
theorem wordVal_cons (b d : ℕ) (w : List ℕ) :
    wordVal b (d :: w) = d * b ^ w.length + wordVal b w := by
  rw [wordVal_def, wordVal_def, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_reverse]
  ring

/-- Concatenation formula for big-endian base-`b` word values. -/
theorem wordVal_append (b : ℕ) (u v : List ℕ) :
    wordVal b (u ++ v) = wordVal b u * b ^ v.length + wordVal b v := by
  simp [wordVal, Nat.ofDigits_append]
  ring

/-- The base-`b` value of `n` ones is `∑ i ∈ Finset.range n, b ^ i`. -/
theorem wordVal_replicate_one (b n : ℕ) :
    wordVal b (List.replicate n 1) = ∑ i ∈ Finset.range n, b ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', wordVal_append_singleton, ih, Finset.sum_range_succ']
    simp [Finset.sum_mul, pow_succ, add_comm]

/-- Scaled geometric-sum identity `(b - 1) * wordVal b (List.replicate n 1) = b ^ n - 1`. -/
theorem mul_sub_one_wordVal_replicate_one (b n : ℕ) :
    (b - 1) * wordVal b (List.replicate n 1) = b ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', wordVal_append_singleton]
    have hstep :
        (b - 1) * (wordVal b (List.replicate n 1) * b + 1) = (b ^ n - 1) * b + (b - 1) := by
      calc
        (b - 1) * (wordVal b (List.replicate n 1) * b + 1)
            = ((b - 1) * wordVal b (List.replicate n 1)) * b + (b - 1) := by ring
        _ = (b ^ n - 1) * b + (b - 1) := by rw [ih]
    rw [hstep]
    rcases b with _ | b
    · simp
    · have hb : 1 ≤ b + 1 := Nat.succ_pos b
      have h1 : 1 ≤ (b + 1) ^ n := Nat.one_le_pow n (b + 1) hb
      have h2 : 1 ≤ (b + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (b + 1) hb
      zify [hb, h1, h2]
      ring

/-- In base `2`, the all-ones word of length `n` evaluates to `2 ^ n - 1`. -/
@[simp]
theorem wordVal_two_replicate_one (n : ℕ) :
    wordVal 2 (List.replicate n 1) = 2 ^ n - 1 := by
  simpa using mul_sub_one_wordVal_replicate_one 2 n

/-- A block of `n` zeros has positional value `0` in every base. -/
@[simp]
theorem wordVal_replicate_zero (b n : ℕ) : wordVal b (List.replicate n 0) = 0 := by
  simp [wordVal]

/-- Positional binary value `[w]_2` of a word `w` over `DyckStep`. -/
def binVal (w : List DyckStep) : ℕ :=
  wordVal 2 (w.map DyckStep.toNat)

/-- Definitional equality for `binVal`. -/
theorem binVal_def (w : List DyckStep) : binVal w = wordVal 2 (w.map DyckStep.toNat) :=
  rfl

/-- The empty `DyckStep` word has binary value `0`. -/
@[simp]
theorem binVal_nil : binVal [] = 0 :=
  rfl

/-- A singleton `DyckStep` word `[s]` has binary value `DyckStep.toNat s`. -/
@[simp]
theorem binVal_singleton (s : DyckStep) : binVal [s] = DyckStep.toNat s := by
  simp [binVal]

/-- Appending a single step `s` doubles `binVal w` and adds `DyckStep.toNat s`. -/
@[simp]
theorem binVal_append_singleton (w : List DyckStep) (s : DyckStep) :
    binVal (w ++ [s]) = binVal w * 2 + DyckStep.toNat s := by
  simp [binVal]

/-- Prepending a step `s` adds `DyckStep.toNat s * 2 ^ w.length` to `binVal w`. -/
theorem binVal_cons (s : DyckStep) (w : List DyckStep) :
    binVal (s :: w) = DyckStep.toNat s * 2 ^ w.length + binVal w := by
  simp [binVal, wordVal_cons]

/-- Concatenation formula for positional binary values on `List DyckStep`. -/
theorem binVal_append (u v : List DyckStep) :
    binVal (u ++ v) = binVal u * 2 ^ v.length + binVal v := by
  simp [binVal, wordVal_append]

/-- Any word `w : List DyckStep` satisfies `binVal w < 2 ^ w.length`. -/
theorem binVal_lt_two_pow (w : List DyckStep) : binVal w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    rw [binVal_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have hs : DyckStep.toNat s < 2 := DyckStep.toNat_lt_two s
    omega

/-- Equal-length words over `DyckStep` with the same binary value are identical. -/
theorem binVal_inj_of_length_eq {u v : List DyckStep} (hlen : u.length = v.length)
    (hval : binVal u = binVal v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    symm
    exact List.length_eq_zero_iff.mp hlen.symm
  | append_singleton u a ih =>
    rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hval ⊢
      simp only [List.length_append, List.length_singleton] at hlen
      rw [binVal_append_singleton, binVal_append_singleton] at hval
      have ha : DyckStep.toNat a < 2 := DyckStep.toNat_lt_two a
      have hb : DyckStep.toNat b < 2 := DyckStep.toNat_lt_two b
      have hab : DyckStep.toNat a = DyckStep.toNat b := by omega
      have huv : binVal u = binVal v' := by omega
      rw [ih (by omega) huv, DyckStep.toNat_injective hab]

/-- Image `val_2(L) = {[w]_2 : w ∈ L}` of a language `L` over `DyckStep` under `binVal`. -/
def binLangVal (L : Language DyckStep) : Set ℕ :=
  binVal '' L

/-- Definitional equality for `binLangVal`. -/
theorem binLangVal_def (L : Language DyckStep) : binLangVal L = binVal '' L :=
  rfl

/-- Membership characterization for `binLangVal`. -/
@[simp, grind =]
theorem mem_binLangVal_iff {L : Language DyckStep} {n : ℕ} :
    n ∈ binLangVal L ↔ ∃ w ∈ L, binVal w = n :=
  Iff.rfl

/-! ### 2. Dyck Language and Primitive Dyck Language -/

/-- The Dyck language `D` over `DyckStep`, consisting of underlying lists of `DyckWord`s. -/
def dyckLanguage : Language DyckStep :=
  {w | ∃ p : DyckWord, p.toList = w}

/-- Definitional equality for `dyckLanguage`. -/
theorem dyckLanguage_def : dyckLanguage = {w | ∃ p : DyckWord, p.toList = w} :=
  rfl

/-- A word `w : List DyckStep` belongs to `dyckLanguage` if and only if it has equally many
`U`s and `D`s and every prefix has at least as many `U`s as `D`s. -/
theorem mem_dyckLanguage_iff {w : List DyckStep} :
    w ∈ dyckLanguage ↔
      w.count DyckStep.U = w.count DyckStep.D ∧
        ∀ i : ℕ, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.count_U_eq_count_D, p.count_D_le_count_U⟩
  · rintro ⟨hbal, hpref⟩
    exact ⟨⟨w, hbal, hpref⟩, rfl⟩

/-- The empty word belongs to `dyckLanguage`. -/
@[simp]
theorem nil_mem_dyckLanguage : [] ∈ dyckLanguage :=
  ⟨0, rfl⟩

/-- `dyckLanguage` is closed under concatenation. -/
theorem append_mem_dyckLanguage {u v : List DyckStep}
    (hu : u ∈ dyckLanguage) (hv : v ∈ dyckLanguage) : u ++ v ∈ dyckLanguage := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  exact ⟨p + q, rfl⟩

/-- Every word in `dyckLanguage` has even length. -/
theorem even_length_of_mem_dyckLanguage {w : List DyckStep} (hw : w ∈ dyckLanguage) :
    Even w.length := by
  obtain ⟨p, rfl⟩ := hw
  exact ⟨p.semilength, by rw [← p.two_mul_semilength_eq_length, two_mul]⟩

/-- The primitive Dyck language `D_P`, consisting of underlying lists of nested `DyckWord`s. -/
def primitiveDyckLanguage : Language DyckStep :=
  {w | ∃ p : DyckWord, p.IsNested ∧ p.toList = w}

/-- Definitional equality for `primitiveDyckLanguage`. -/
theorem primitiveDyckLanguage_def :
    primitiveDyckLanguage = {w | ∃ p : DyckWord, p.IsNested ∧ p.toList = w} :=
  rfl

/-- A word `w : List DyckStep` is a primitive Dyck word if and only if it is nonempty, balanced,
and every proper nonempty prefix has strictly more `U`s than `D`s. -/
theorem mem_primitiveDyckLanguage_iff {w : List DyckStep} :
    w ∈ primitiveDyckLanguage ↔
      w ≠ [] ∧
        w.count DyckStep.U = w.count DyckStep.D ∧
          ∀ i : ℕ, 0 < i → i < w.length →
            (w.take i).count DyckStep.D < (w.take i).count DyckStep.U := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨DyckWord.toList_ne_nil.mpr hp.1, p.count_U_eq_count_D, hp.2⟩
  · rintro ⟨hne, hbal, hstrict⟩
    have hpref : ∀ i : ℕ, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U := by
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · by_cases hil : i < w.length
        · exact (hstrict i hi0 hil).le
        · rw [List.take_of_length_le (Nat.le_of_not_lt hil), hbal]
    exact ⟨⟨w, hbal, hpref⟩, ⟨DyckWord.toList_ne_nil.mp hne, fun i hi0 hil ↦ hstrict i hi0 hil⟩,
      rfl⟩

/-- Equivalent characterization of `primitiveDyckLanguage`: a nonempty Dyck word with no proper
nonempty balanced prefix. -/
theorem mem_primitiveDyckLanguage_iff_no_proper_balanced_prefix {w : List DyckStep} :
    w ∈ primitiveDyckLanguage ↔
      w ≠ [] ∧ w ∈ dyckLanguage ∧
        ∀ i : ℕ, 0 < i → i < w.length →
          (w.take i).count DyckStep.U ≠ (w.take i).count DyckStep.D := by
  rw [mem_primitiveDyckLanguage_iff, mem_dyckLanguage_iff]
  constructor
  · rintro ⟨hne, hbal, hstrict⟩
    have hmem : w ∈ primitiveDyckLanguage :=
      mem_primitiveDyckLanguage_iff.mpr ⟨hne, hbal, hstrict⟩
    obtain ⟨p, _, rfl⟩ := hmem
    refine ⟨hne, ⟨p.count_U_eq_count_D, p.count_D_le_count_U⟩,
      fun i hi0 hil heq ↦ (hstrict i hi0 hil).ne heq.symm⟩
  · rintro ⟨hne, ⟨hbal, hpref⟩, hne_bal⟩
    exact ⟨hne, hbal, fun i hi0 hil ↦ lt_of_le_of_ne (hpref i) (hne_bal i hi0 hil).symm⟩

private lemma nest_toList_inj : Function.Injective (fun u : DyckWord ↦ u.nest.toList) := by
  intro u v huv
  have hcons : DyckStep.U :: (u.toList ++ [DyckStep.D]) =
      DyckStep.U :: (v.toList ++ [DyckStep.D]) := huv
  exact DyckWord.ext (List.append_cancel_right (List.cons.inj hcons).2)

/-- Every primitive Dyck word is uniquely of the form `[U] ++ u ++ [D]` with `u` a `DyckWord`. -/
theorem mem_primitiveDyckLanguage_iff_existsUnique_nest {w : List DyckStep} :
    w ∈ primitiveDyckLanguage ↔ ∃! u : DyckWord, u.nest.toList = w := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.denest hp, congrArg DyckWord.toList (p.nest_denest hp), fun v hv ↦ ?_⟩
    exact nest_toList_inj (hv.trans (congrArg DyckWord.toList (p.nest_denest hp)).symm)
  · rintro ⟨u, rfl, -⟩
    exact ⟨u.nest, .nest, rfl⟩

/-- Language identity `D_P = {[U]} * D * {[D]}`. -/
theorem primitiveDyckLanguage_eq_mul :
    primitiveDyckLanguage =
      ({[DyckStep.U]} : Language DyckStep) * dyckLanguage * {[DyckStep.D]} := by
  ext w
  rw [mem_primitiveDyckLanguage_iff_existsUnique_nest, Language.mem_mul]
  constructor
  · rintro ⟨u, rfl, -⟩
    refine ⟨[DyckStep.U] ++ u.toList, ?_, [DyckStep.D], rfl, rfl⟩
    exact Language.append_mem_mul rfl ⟨u, rfl⟩
  · rintro ⟨ab, hab, d, hd, rfl⟩
    obtain rfl : d = [DyckStep.D] := hd
    rw [Language.mem_mul] at hab
    rcases hab with ⟨a, ha, b, ⟨u, rfl⟩, rfl⟩
    obtain rfl : a = [DyckStep.U] := ha
    exact ⟨u, rfl, fun v hv ↦ nest_toList_inj hv⟩

/-- Every primitive Dyck word is a Dyck word. -/
theorem primitiveDyckLanguage_le_dyckLanguage : primitiveDyckLanguage ≤ dyckLanguage :=
  fun _ ⟨p, _, hp⟩ ↦ ⟨p, hp⟩

/-- The empty word is not a primitive Dyck word. -/
@[simp]
theorem nil_notMem_primitiveDyckLanguage : [] ∉ primitiveDyckLanguage :=
  fun h ↦ (mem_primitiveDyckLanguage_iff.mp h).1 rfl

/-- Every primitive Dyck word has length at least `2`. -/
theorem two_le_length_of_mem_primitiveDyckLanguage {w : List DyckStep}
    (hw : w ∈ primitiveDyckLanguage) : 2 ≤ w.length := by
  obtain ⟨u, rfl, -⟩ := mem_primitiveDyckLanguage_iff_existsUnique_nest.mp hw
  simp [DyckWord.nest]

/-! ### 3. Non-Regularity of the Primitive Dyck Language -/

private lemma mem_kstar_singleton {α : Type*} (a : α) (w : List α) :
    w ∈ ({[a]} : Language α)∗ ↔ ∃ n : ℕ, w = List.replicate n a := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => exact ⟨0, rfl⟩
    | cons x L ih =>
      obtain ⟨n, hn⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
      have hx : x = [a] := hL x List.mem_cons_self
      exact ⟨n + 1, by rw [List.flatten_cons, hx, hn, List.singleton_append, List.replicate_succ]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [a], ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      change a :: List.replicate n a = ([a] :: List.replicate n [a]).flatten
      rw [List.flatten_cons, ← ih, List.singleton_append]

/-- Intersecting `primitiveDyckLanguage` with `U∗ * D∗` yields `{U^(n + 1) ++ D^(n + 1) : n ≥ 0}`.
-/
theorem primitiveDyckLanguage_inter_oneStarZeroStar :
    primitiveDyckLanguage ⊓ ({[DyckStep.U]}∗ * {[DyckStep.D]}∗) =
      {w : List DyckStep |
        ∃ n : ℕ, w = List.replicate (n + 1) DyckStep.U ++ List.replicate (n + 1) DyckStep.D} := by
  ext w
  simp only [Language.mem_inf, Language.mem_mul, mem_kstar_singleton]
  constructor
  · rintro ⟨hwP, u, ⟨m, rfl⟩, v, ⟨k, rfl⟩, rfl⟩
    obtain ⟨hne, hbal, _⟩ := mem_primitiveDyckLanguage_iff.mp hwP
    have hmk : m = k := by
      simpa [List.count_replicate] using hbal
    subst hmk
    rcases m with _ | n
    · exact (hne rfl).elim
    · exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨mem_primitiveDyckLanguage_iff.mpr ⟨by simp, by simp [List.count_replicate],
      fun i hi0 hil ↦ ?_⟩, _, ⟨n + 1, rfl⟩, _, ⟨n + 1, rfl⟩, rfl⟩
    simp only [List.length_append, List.length_replicate] at hil
    by_cases hin : i ≤ n + 1
    · rw [List.take_append_of_le_length (by simpa using hin), List.take_replicate,
        min_eq_left hin]
      simp [List.count_replicate, hi0]
    · have hlt : n + 1 < i := Nat.lt_of_not_ge hin
      have hUD : (DyckStep.U == DyckStep.D) = false := rfl
      have hDU : (DyckStep.D == DyckStep.U) = false := rfl
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.take_replicate]
      simp only [List.length_replicate, List.count_append, List.count_replicate, beq_self_eq_true,
        ↓reduceIte, hUD, hDU, Bool.false_eq_true, add_zero, zero_add]
      omega

private lemma length_eq_count_U_add_count_D (w : List DyckStep) :
    w.length = w.count DyckStep.U + w.count DyckStep.D := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp [ih] <;> omega

/-- The primitive Dyck language `primitiveDyckLanguage` is not regular. -/
theorem not_isRegular_primitiveDyckLanguage : ¬ primitiveDyckLanguage.IsRegular := by
  rintro ⟨σ, _, M, hM⟩
  set p := Fintype.card σ
  let x : List DyckStep :=
    List.replicate (p + 1) DyckStep.U ++ List.replicate (p + 1) DyckStep.D
  have hx_inter : x ∈ primitiveDyckLanguage ⊓ ({[DyckStep.U]}∗ * {[DyckStep.D]}∗) := by
    rw [primitiveDyckLanguage_inter_oneStarZeroStar]
    exact ⟨p, rfl⟩
  have hxP : x ∈ primitiveDyckLanguage := hx_inter.1
  have hxM : x ∈ M.accepts := hM ▸ hxP
  have hlen : Fintype.card σ ≤ x.length := by
    simp only [x, List.length_append, List.length_replicate]
    omega
  obtain ⟨a, b, c, hx_eq, hab_len, hb_ne, hpump⟩ := M.pumping_lemma hxM hlen
  have hab_prefix : a ++ b = List.replicate (a.length + b.length) DyckStep.U := by
    have htake : a ++ b = x.take (a.length + b.length) := by
      rw [hx_eq, ← List.length_append, List.take_left]
    rw [htake]
    have hle : a.length + b.length ≤ p + 1 := by omega
    rw [List.take_append_of_le_length (by simpa using hle), List.take_replicate, min_eq_left hle]
  have hb_count_D : b.count DyckStep.D = 0 := by
    have hcount : (a ++ b).count DyckStep.D = 0 := by
      rw [hab_prefix]
      simp [List.count_replicate]
    rw [List.count_append] at hcount
    omega
  have hb_count_U : 0 < b.count DyckStep.U := by
    have hpos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
    have hlen_b := length_eq_count_U_add_count_D b
    omega
  let y : List DyckStep := a ++ (b ++ b) ++ c
  have hy_pump : y ∈ ({a} : Language DyckStep) * {b}∗ * {c} := by
    refine Language.append_mem_mul (Language.append_mem_mul rfl ?_) rfl
    refine Language.mem_kstar.mpr ⟨[b, b], by simp, fun z hz ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> rfl
  have hyP : y ∈ primitiveDyckLanguage := hM ▸ hpump hy_pump
  have hx_bal : x.count DyckStep.U = x.count DyckStep.D :=
    (mem_primitiveDyckLanguage_iff.mp hxP).2.1
  have hy_bal : y.count DyckStep.U = y.count DyckStep.D :=
    (mem_primitiveDyckLanguage_iff.mp hyP).2.1
  have hxU : x.count DyckStep.U = a.count DyckStep.U + b.count DyckStep.U + c.count DyckStep.U := by
    rw [hx_eq, List.count_append, List.count_append]
  have hxD : x.count DyckStep.D = a.count DyckStep.D + b.count DyckStep.D + c.count DyckStep.D := by
    rw [hx_eq, List.count_append, List.count_append]
  have hyU :
      y.count DyckStep.U =
        a.count DyckStep.U + (b.count DyckStep.U + b.count DyckStep.U) + c.count DyckStep.U := by
    simp only [y, List.count_append]
  have hyD :
      y.count DyckStep.D =
        a.count DyckStep.D + (b.count DyckStep.D + b.count DyckStep.D) + c.count DyckStep.D := by
    simp only [y, List.count_append]
  omega

/-! ### 4. Primitive Dyck Numbers and Modulo-4 Classification -/

/-- The set `val_2(D_P)` of positive primitive Dyck numbers. -/
def NpDPos : Set ℕ :=
  binLangVal primitiveDyckLanguage

/-- Definitional equality for `NpDPos`. -/
theorem NpDPos_def : NpDPos = binLangVal primitiveDyckLanguage :=
  rfl

/-- Membership characterization for `NpDPos`. -/
@[simp, grind =]
theorem mem_NpDPos_iff {n : ℕ} : n ∈ NpDPos ↔ ∃ w ∈ primitiveDyckLanguage, binVal w = n :=
  Iff.rfl

/-- Every element of `NpDPos` is strictly positive. -/
theorem pos_of_mem_NpDPos {n : ℕ} (hn : n ∈ NpDPos) : 0 < n := by
  obtain ⟨w, hw, rfl⟩ := hn
  obtain ⟨u, rfl, -⟩ := mem_primitiveDyckLanguage_iff_existsUnique_nest.mp hw
  change 0 < binVal ([DyckStep.U] ++ u.toList ++ [DyckStep.D])
  rw [List.append_assoc, List.singleton_append, binVal_cons, DyckStep.toNat_U, one_mul]
  have hpow : 0 < 2 ^ (u.toList ++ [DyckStep.D]).length := Nat.pow_pos (by omega)
  omega

/-- `2` belongs to `NpDPos`, represented by `[U, D]`. -/
theorem two_mem_NpDPos : 2 ∈ NpDPos := by
  refine ⟨(0 : DyckWord).nest.toList, ⟨(0 : DyckWord).nest, .nest, rfl⟩, ?_⟩
  decide

/-- `12` belongs to `NpDPos`, represented by `[U, U, D, D]`. -/
theorem twelve_mem_NpDPos : 12 ∈ NpDPos := by
  refine ⟨(0 : DyckWord).nest.nest.toList, ⟨(0 : DyckWord).nest.nest, .nest, rfl⟩, ?_⟩
  decide

/-- The set `N_pD = {0} ∪ val_2(D_P)` of primitive Dyck numbers. -/
def NpD : Set ℕ :=
  insert 0 NpDPos

/-- Definitional equality for `NpD`. -/
theorem NpD_def : NpD = insert 0 NpDPos :=
  rfl

/-- Membership characterization for `NpD`. -/
@[simp, grind =]
theorem mem_NpD_iff {n : ℕ} : n ∈ NpD ↔ n = 0 ∨ n ∈ NpDPos :=
  Set.mem_insert_iff

/-- `0` belongs to `NpD`. -/
theorem zero_mem_NpD : 0 ∈ NpD :=
  Set.mem_insert 0 NpDPos

/-- Every positive primitive Dyck number belongs to `NpD`. -/
theorem NpDPos_subset_NpD : NpDPos ⊆ NpD :=
  Set.subset_insert 0 NpDPos

/-- A positive member of `NpD` belongs to `NpDPos`. -/
theorem mem_NpDPos_of_mem_NpD_of_pos {n : ℕ} (hn : n ∈ NpD) (hpos : 0 < n) : n ∈ NpDPos :=
  (mem_NpD_iff.mp hn).resolve_left hpos.ne'

/-- Every element of `NpD` is even. -/
theorem even_of_mem_NpD {n : ℕ} (hn : n ∈ NpD) : Even n := by
  rcases mem_NpD_iff.mp hn with rfl | ⟨w, hw, rfl⟩
  · exact Even.zero
  · obtain ⟨u, rfl, -⟩ := mem_primitiveDyckLanguage_iff_existsUnique_nest.mp hw
    change Even (binVal ([DyckStep.U] ++ u.toList ++ [DyckStep.D]))
    rw [binVal_append_singleton, DyckStep.toNat_D, add_zero]
    exact ⟨binVal ([DyckStep.U] ++ u.toList), by ring⟩

private lemma twelve_le_and_dvd_four_of_mem_NpDPos_of_ne_two {n : ℕ}
    (hn : n ∈ NpDPos) (hne : n ≠ 2) : 12 ≤ n ∧ 4 ∣ n := by
  obtain ⟨w, hw, rfl⟩ := hn
  obtain ⟨u, rfl, -⟩ := mem_primitiveDyckLanguage_iff_existsUnique_nest.mp hw
  rcases eq_or_ne u 0 with rfl | hu
  · exact (hne (by decide)).elim
  · have hdecomp := u.cons_tail_dropLast_concat hu
    set m := u.toList.dropLast.tail
    have hlist1 :
        u.nest.toList = DyckStep.U :: DyckStep.U :: (m ++ [DyckStep.D, DyckStep.D]) := by
      change [DyckStep.U] ++ u.toList ++ [DyckStep.D] = _
      rw [← hdecomp]
      simp [m]
    have hlist2 :
        u.nest.toList = (([DyckStep.U, DyckStep.U] ++ m) ++ [DyckStep.D]) ++ [DyckStep.D] := by
      rw [hlist1]
      simp
    have hge12 : 12 ≤ binVal u.nest.toList := by
      have hlen_tail : (m ++ [DyckStep.D, DyckStep.D]).length = m.length + 2 := by simp
      rw [hlist1, binVal_cons, binVal_cons, List.length_cons, hlen_tail, DyckStep.toNat_U,
        one_mul, one_mul, pow_succ]
      have h1 : 4 ≤ 2 ^ (m.length + 2) :=
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m.length + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdvd4 : 4 ∣ binVal u.nest.toList := by
      rw [hlist2, binVal_append_singleton, binVal_append_singleton]
      simp only [DyckStep.toNat_D, add_zero]
      exact ⟨binVal ([DyckStep.U, DyckStep.U] ++ m), by ring⟩
    exact ⟨hge12, hdvd4⟩

/-- Every positive primitive Dyck number is either `2` or divisible by `4`. -/
theorem eq_two_or_dvd_four_of_mem_NpDPos {n : ℕ} (hn : n ∈ NpDPos) : n = 2 ∨ 4 ∣ n := by
  by_cases hne : n = 2
  · exact Or.inl hne
  · exact Or.inr (twelve_le_and_dvd_four_of_mem_NpDPos_of_ne_two hn hne).2

/-- Among positive primitive Dyck numbers, `2` is the unique element congruent to `2` modulo `4`.
-/
theorem mod_four_eq_two_iff_of_mem_NpDPos {n : ℕ} (hn : n ∈ NpDPos) : n % 4 = 2 ↔ n = 2 := by
  constructor
  · intro hmod
    rcases eq_two_or_dvd_four_of_mem_NpDPos hn with rfl | hdvd
    · rfl
    · omega
  · rintro rfl
    decide

/-- Every positive primitive Dyck number other than `2` is divisible by `4`. -/
theorem dvd_four_of_mem_NpDPos_of_ne_two {n : ℕ} (hn : n ∈ NpDPos) (hne : n ≠ 2) : 4 ∣ n :=
  (twelve_le_and_dvd_four_of_mem_NpDPos_of_ne_two hn hne).2

/-- Every positive primitive Dyck number other than `2` is at least `12`. -/
theorem twelve_le_of_mem_NpDPos_of_ne_two {n : ℕ} (hn : n ∈ NpDPos) (hne : n ≠ 2) : 12 ≤ n :=
  (twelve_le_and_dvd_four_of_mem_NpDPos_of_ne_two hn hne).1

/-! ### 5. Bounded Sumsets -/

/-- Bounded sumset `F_k(X) = ⋃ j ≤ k, j • X`, the set of sums of at most `k` elements of `X`. -/
def boundedSumset (k : ℕ) (X : Set ℕ) : Set ℕ :=
  ⋃ j ≤ k, j • X

/-- Definitional equality for `boundedSumset`. -/
theorem boundedSumset_def (k : ℕ) (X : Set ℕ) : boundedSumset k X = ⋃ j ≤ k, j • X :=
  rfl

/-- Membership characterization for `boundedSumset`. -/
@[simp, grind =]
theorem mem_boundedSumset_iff {k : ℕ} {X : Set ℕ} {n : ℕ} :
    n ∈ boundedSumset k X ↔ ∃ j ≤ k, n ∈ j • X := by
  simp only [boundedSumset, Set.mem_iUnion, exists_prop]

/-- `0` belongs to `boundedSumset k X` for every `k` and `X` (via the empty sum `j = 0`). -/
theorem zero_mem_boundedSumset (k : ℕ) (X : Set ℕ) : 0 ∈ boundedSumset k X :=
  mem_boundedSumset_iff.mpr ⟨0, Nat.zero_le k, by simp⟩

/-- For `j ≤ k`, the exact `j`-fold sumset `j • X` is contained in `boundedSumset k X`. -/
theorem nsmul_subset_boundedSumset {j k : ℕ} (hjk : j ≤ k) (X : Set ℕ) :
    j • X ⊆ boundedSumset k X :=
  fun _ hn ↦ mem_boundedSumset_iff.mpr ⟨j, hjk, hn⟩

/-- `boundedSumset k X` is monotone in `k`. -/
theorem boundedSumset_mono {j k : ℕ} (hjk : j ≤ k) (X : Set ℕ) :
    boundedSumset j X ⊆ boundedSumset k X := by
  intro n hn
  obtain ⟨i, hij, hi⟩ := mem_boundedSumset_iff.mp hn
  exact mem_boundedSumset_iff.mpr ⟨i, hij.trans hjk, hi⟩

/-- `boundedSumset k X` is monotone in `X`. -/
theorem boundedSumset_subset_of_subset (k : ℕ) {X Y : Set ℕ} (hXY : X ⊆ Y) :
    boundedSumset k X ⊆ boundedSumset k Y := by
  intro n hn
  obtain ⟨j, hjk, hj⟩ := mem_boundedSumset_iff.mp hn
  exact mem_boundedSumset_iff.mpr ⟨j, hjk, Set.nsmul_subset_nsmul_left hXY hj⟩

/-- `boundedSumset 0 X = {0}`. -/
@[simp]
theorem boundedSumset_zero (X : Set ℕ) : boundedSumset 0 X = {0} := by
  ext n
  simp [mem_boundedSumset_iff]

/-- `boundedSumset 1 X = insert 0 X`. -/
theorem boundedSumset_one (X : Set ℕ) : boundedSumset 1 X = insert 0 X := by
  ext n
  rw [mem_boundedSumset_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, hn⟩
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact Or.inl (by simpa using hn)
    · exact Or.inr (by simpa using hn)
  · rintro (rfl | hn)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, le_rfl, by simpa using hn⟩

/-- Step recurrence `boundedSumset (k + 1) X = boundedSumset k X ∪ (k + 1) • X`. -/
theorem boundedSumset_succ (k : ℕ) (X : Set ℕ) :
    boundedSumset (k + 1) X = boundedSumset k X ∪ (k + 1) • X := by
  ext n
  simp only [mem_boundedSumset_iff, Set.mem_union, Nat.le_succ_iff]
  constructor
  · rintro ⟨j, hj | rfl, hn⟩
    · exact Or.inl ⟨j, hj, hn⟩
    · exact Or.inr hn
  · rintro (⟨j, hj, hn⟩ | hn)
    · exact ⟨j, Or.inl hj, hn⟩
    · exact ⟨k + 1, Or.inr rfl, hn⟩

/-- Adjoining `0` to `X` turns the exact `k`-fold sumset `k • insert 0 X` into
`boundedSumset k X`. -/
theorem mem_nsmul_insert_zero_iff_mem_boundedSumset (k : ℕ) (X : Set ℕ) (n : ℕ) :
    n ∈ k • insert 0 X ↔ n ∈ boundedSumset k X := by
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    rw [succ_nsmul, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [ih] at ha
      rcases Set.mem_insert_iff.mp hb with rfl | hbX
      · rw [add_zero]
        exact boundedSumset_mono (Nat.le_succ k) X ha
      · obtain ⟨j, hjk, hj⟩ := mem_boundedSumset_iff.mp ha
        refine mem_boundedSumset_iff.mpr ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
        rw [succ_nsmul]
        exact Set.add_mem_add hj hbX
    · intro hn
      obtain ⟨j, hj, hjn⟩ := mem_boundedSumset_iff.mp hn
      rcases Nat.le_succ_iff.mp hj with hjk | rfl
      · have ha : n ∈ k • insert 0 X := (ih n).mpr (mem_boundedSumset_iff.mpr ⟨j, hjk, hjn⟩)
        exact ⟨n, ha, 0, Set.mem_insert 0 X, add_zero n⟩
      · rw [succ_nsmul] at hjn
        exact Set.add_subset_add (Set.nsmul_subset_nsmul_left (Set.subset_insert 0 X))
          (Set.subset_insert 0 X) hjn

/-- Set equality `k • insert 0 X = boundedSumset k X`. -/
theorem nsmul_insert_zero_eq_boundedSumset (k : ℕ) (X : Set ℕ) :
    k • insert 0 X = boundedSumset k X :=
  Set.ext (mem_nsmul_insert_zero_iff_mem_boundedSumset k X)

/-- Sums of at most `k` positive primitive Dyck numbers coincide with `k`-fold sums of `NpD`. -/
theorem boundedSumset_NpDPos_eq_nsmul_NpD (k : ℕ) : boundedSumset k NpDPos = k • NpD := by
  rw [NpD, nsmul_insert_zero_eq_boundedSumset]

/-- Membership in `boundedSumset k X` in terms of finite sums `∑ p : Fin j, x p` with `j ≤ k`. -/
theorem mem_boundedSumset_iff_exists_fin_sum {k : ℕ} {X : Set ℕ} {n : ℕ} :
    n ∈ boundedSumset k X ↔
      ∃ j ≤ k, ∃ x : Fin j → ℕ, (∀ p, x p ∈ X) ∧ ∑ p, x p = n := by
  simp only [mem_boundedSumset_iff, Set.mem_nsmul_iff_exists_fin_sum]

/-- Sumset additivity for `boundedSumset`: if `a ∈ boundedSumset j X` and
`b ∈ boundedSumset k X`, then `a + b ∈ boundedSumset (j + k) X`. -/
theorem add_mem_boundedSumset {j k a b : ℕ} {X : Set ℕ}
    (ha : a ∈ boundedSumset j X) (hb : b ∈ boundedSumset k X) :
    a + b ∈ boundedSumset (j + k) X := by
  obtain ⟨j', hj', ha'⟩ := mem_boundedSumset_iff.mp ha
  obtain ⟨k', hk', hb'⟩ := mem_boundedSumset_iff.mp hb
  refine mem_boundedSumset_iff.mpr ⟨j' + k', Nat.add_le_add hj' hk', ?_⟩
  rw [add_nsmul]
  exact Set.add_mem_add ha' hb'

/-- Every element of `X` belongs to `boundedSumset k X` whenever `1 ≤ k`. -/
theorem mem_boundedSumset_of_mem {k a : ℕ} {X : Set ℕ} (ha : a ∈ X) (hk : 1 ≤ k) :
    a ∈ boundedSumset k X :=
  mem_boundedSumset_iff.mpr ⟨1, hk, by simpa using ha⟩

/-! ### 6. Halved Positive Family and Decomposition -/

/-- The halved positive primitive Dyck family `P = {p : ℕ | 4 * p ∈ N_pD ∧ 12 ≤ 4 * p}`. -/
def Pset : Set ℕ :=
  {p : ℕ | 4 * p ∈ NpD ∧ 12 ≤ 4 * p}

/-- Definitional equality for `Pset`. -/
theorem Pset_def : Pset = {p : ℕ | 4 * p ∈ NpD ∧ 12 ≤ 4 * p} :=
  rfl

/-- Membership characterization for `Pset`. -/
@[simp, grind =]
theorem mem_Pset_iff {p : ℕ} : p ∈ Pset ↔ 4 * p ∈ NpD ∧ 12 ≤ 4 * p :=
  Iff.rfl

/-- Image characterization `P = {v / 4 : v ∈ N_pD, v ≥ 12}` of `Pset`. -/
theorem Pset_eq_div_four : Pset = (fun v : ℕ ↦ v / 4) '' {v ∈ NpD | 12 ≤ v} := by
  ext p
  simp only [mem_Pset_iff, Set.mem_image, Set.mem_ofPred]
  constructor
  · rintro ⟨hp_mem, hp_ge⟩
    exact ⟨4 * p, ⟨hp_mem, hp_ge⟩, by omega⟩
  · rintro ⟨v, ⟨hv_mem, hv_ge⟩, rfl⟩
    have hv_pos : v ∈ NpDPos := mem_NpDPos_of_mem_NpD_of_pos hv_mem (by omega)
    have hdvd : 4 ∣ v := dvd_four_of_mem_NpDPos_of_ne_two hv_pos (by omega)
    have hmul : 4 * (v / 4) = v := Nat.mul_div_cancel' hdvd
    rw [hmul]
    exact ⟨hv_mem, hv_ge⟩

/-- Every element of `Pset` is at least `3`. -/
theorem three_le_of_mem_Pset {p : ℕ} (hp : p ∈ Pset) : 3 ≤ p := by
  have h := (mem_Pset_iff.mp hp).2
  omega

/-- `0` does not belong to `Pset`. -/
theorem zero_notMem_Pset : 0 ∉ Pset :=
  fun h ↦ by have := three_le_of_mem_Pset h; omega

/-- `3` belongs to `Pset`, corresponding to `12 ∈ N_pD`. -/
theorem three_mem_Pset : 3 ∈ Pset :=
  ⟨NpDPos_subset_NpD twelve_mem_NpDPos, by decide⟩

/-- Decomposition `N_pD = {0, 2} ∪ (4 * ·) '' P`. -/
theorem NpD_eq_decomp : NpD = {0, 2} ∪ ((4 * ·) '' Pset) := by
  ext n
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, mem_Pset_iff]
  constructor
  · intro hn
    rcases mem_NpD_iff.mp hn with rfl | hnPos
    · exact Or.inl (Or.inl rfl)
    · by_cases hn2 : n = 2
      · exact Or.inl (Or.inr hn2)
      · obtain ⟨p, rfl⟩ := dvd_four_of_mem_NpDPos_of_ne_two hnPos hn2
        exact Or.inr ⟨p, ⟨hn, twelve_le_of_mem_NpDPos_of_ne_two hnPos hn2⟩, rfl⟩
  · rintro ((rfl | rfl) | ⟨p, ⟨hp_mem, _⟩, rfl⟩)
    · exact zero_mem_NpD
    · exact NpDPos_subset_NpD two_mem_NpDPos
    · exact hp_mem

/-! ### 7. Minimum Primitive Dyck Summand Count -/

/-- Minimum number `r(N)` of positive primitive Dyck numbers summing to `N`. -/
noncomputable def repCount (N : ℕ) : ℕ :=
  sInf {k : ℕ | N ∈ k • NpDPos}

/-- Definitional equality for `repCount`. -/
theorem repCount_def (N : ℕ) : repCount N = sInf {k : ℕ | N ∈ k • NpDPos} :=
  rfl

private lemma half_nsmul_mem_NpDPos_of_even {N : ℕ} (heven : Even N) :
    N ∈ (N / 2) • NpDPos := by
  obtain ⟨m, rfl⟩ := heven
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) + (m + 1) = (m + m) + 2 by omega, succ_nsmul]
    exact Set.add_mem_add ih two_mem_NpDPos

/-- Every positive even integer is a sum of finitely many (at least one) positive primitive
Dyck numbers. -/
theorem exists_nsmul_NpDPos_of_even_pos {N : ℕ} (heven : Even N) (hpos : 0 < N) :
    ∃ k ≥ 1, N ∈ k • NpDPos := by
  have hk : 1 ≤ N / 2 := by
    obtain ⟨m, rfl⟩ := heven
    omega
  exact ⟨N / 2, hk, half_nsmul_mem_NpDPos_of_even heven⟩

/-- For every positive even integer `N`, `0 < repCount N`. -/
theorem repCount_pos {N : ℕ} (heven : Even N) (hpos : 0 < N) : 0 < repCount N := by
  obtain ⟨k, _, hk⟩ := exists_nsmul_NpDPos_of_even_pos heven hpos
  have hmem : N ∈ repCount N • NpDPos :=
    Nat.sInf_mem (s := {j : ℕ | N ∈ j • NpDPos}) ⟨k, hk⟩
  by_contra h0
  have hr0 : repCount N = 0 := by omega
  rw [hr0, zero_nsmul, Set.mem_zero] at hmem
  omega

/-- Every even integer `N` belongs to `repCount N • NpDPos`. -/
theorem mem_repCount_nsmul_NpDPos {N : ℕ} (heven : Even N) : N ∈ repCount N • NpDPos :=
  Nat.sInf_mem (s := {k : ℕ | N ∈ k • NpDPos}) ⟨N / 2, half_nsmul_mem_NpDPos_of_even heven⟩

/-- If `N ∈ k • NpDPos`, then `repCount N ≤ k`. -/
theorem repCount_le {N k : ℕ} (hk : N ∈ k • NpDPos) : repCount N ≤ k :=
  Nat.sInf_le hk

/-- If `N` is even and no `j < k` satisfies `N ∈ j • NpDPos`, then `k ≤ repCount N`. -/
theorem le_repCount {N k : ℕ} (heven : Even N) (hk : ∀ j < k, N ∉ j • NpDPos) :
    k ≤ repCount N := by
  refine le_csInf ⟨N / 2, half_nsmul_mem_NpDPos_of_even heven⟩ fun j hj ↦ ?_
  by_contra hlt
  exact hk j (Nat.lt_of_not_ge hlt) hj

/-- For even `N`, `repCount N ≤ k` if and only if `N ∈ boundedSumset k NpDPos`. -/
theorem repCount_le_iff_mem_boundedSumset {N : ℕ} (heven : Even N) (k : ℕ) :
    repCount N ≤ k ↔ N ∈ boundedSumset k NpDPos := by
  rw [mem_boundedSumset_iff]
  constructor
  · intro hle
    exact ⟨repCount N, hle, mem_repCount_nsmul_NpDPos heven⟩
  · rintro ⟨j, hjk, hj⟩
    exact (repCount_le hj).trans hjk

/-- For even `N`, `repCount N ≤ k` if and only if `N ∈ k • NpD`. -/
theorem repCount_le_iff_mem_nsmul_NpD {N : ℕ} (heven : Even N) (k : ℕ) :
    repCount N ≤ k ↔ N ∈ k • NpD := by
  rw [repCount_le_iff_mem_boundedSumset heven k, boundedSumset_NpDPos_eq_nsmul_NpD]

/-- Characterization of exact equality `repCount N = k` for even `N`. -/
theorem repCount_eq_iff {N : ℕ} (heven : Even N) (k : ℕ) :
    repCount N = k ↔ N ∈ k • NpDPos ∧ ∀ j < k, N ∉ j • NpDPos := by
  constructor
  · rintro rfl
    refine ⟨mem_repCount_nsmul_NpDPos heven, fun j hj hmem ↦ ?_⟩
    exact absurd (repCount_le hmem) (Nat.not_le_of_gt hj)
  · rintro ⟨hk, hmin⟩
    exact Nat.le_antisymm (repCount_le hk) (le_repCount heven hmin)

/-- Characterization of `repCount N = k + 1` in terms of `NpD` sumsets for even `N`. -/
theorem repCount_eq_succ_iff_mem_nsmul_NpD {N : ℕ} (heven : Even N) (k : ℕ) :
    repCount N = k + 1 ↔ N ∈ (k + 1) • NpD ∧ N ∉ k • NpD := by
  rw [← repCount_le_iff_mem_nsmul_NpD heven (k + 1), ← repCount_le_iff_mem_nsmul_NpD heven k]
  omega

/-- Characterization of `repCount N = k` in terms of `NpD` sumsets when `0 < k` and `N` is even. -/
theorem repCount_eq_iff_of_pos {N k : ℕ} (heven : Even N) (hk : 0 < k) :
    repCount N = k ↔ N ∈ k • NpD ∧ N ∉ (k - 1) • NpD := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using repCount_eq_succ_iff_mem_nsmul_NpD heven m

/-- `repCount N = 1` if and only if `N` is a positive primitive Dyck number. -/
theorem repCount_eq_one_iff {N : ℕ} : repCount N = 1 ↔ N ∈ NpDPos := by
  constructor
  · intro h1
    have hne : {k : ℕ | N ∈ k • NpDPos}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : repCount N = 0 := by
        rw [repCount_def, hempty]
        simp
      omega
    have hmem : N ∈ repCount N • NpDPos := Nat.sInf_mem hne
    rw [h1, one_nsmul] at hmem
    exact hmem
  · intro hN
    have heven : Even N := even_of_mem_NpD (NpDPos_subset_NpD hN)
    have hpos : 0 < N := pos_of_mem_NpDPos hN
    have hrpos : 0 < repCount N := repCount_pos heven hpos
    have hrle : repCount N ≤ 1 := repCount_le (by simpa using hN)
    omega

end Papers.arxiv_2607_23521
