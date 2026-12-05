module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Papers.arxiv_2607_23521.Preliminaries
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Two-Coloured Motzkin Block Coding and Generation Bounds

This module formalizes the base-`4` two-coloured Motzkin block coding of primitive Dyck words,
the base-`4` digit characterization and closure properties of `Pset`, the extremal base-`4` values
of two-coloured Motzkin words of a given length, and the resulting generation intervals and gap
structure (`arXiv:2607.23521v1`). All declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `blockPair`, `blockMorphism`, `blockMorphism_injective`, `exists_blockMorphism_of_even_length`:
  two-bit encoding of `Fin 4` digits and uniform block morphism `φ : (Fin 4)* → DyckStep*`.
- `quadVal`, `quadVal_lt_four_pow`, `binVal_blockMorphism`, `quadDigits`, `wordVal_quadDigits`,
  `quadDigits_eq_of_head_ne_zero`, `quadDigits_four_mul_add`, `quadDigits_length_pos`: big-endian
  base-`4` positional value `[w]_4`, value preservation `[φ(w)]_2 = [w]_4`, and `quad(n)`.
- `motzkinWeightStep`, `motzkinWeight`, `motzkinPrefixHeights`, `motzkinLanguage`,
  `mem_motzkinLanguage_iff_prefixHeights`, `append_mem_motzkinLanguage`,
  `wrap_mem_motzkinLanguage`: step weight `σ`, prefix-height vector `h(w)`, and `Motz`.
- `blockMorphism_height_diff`, `mem_primitiveDyckLanguage_iff_blockMorphism`,
  `primitiveDyckLanguage_eq_blockMorphism`, `disjoint_pairUD_blockMorphism`: disjoint block-coding
  characterization `D_P = {[U, D]} ∪ φ({[3]} * Motz * {[0]})`.
- `mem_Pset_iff_exists_motzkin`, `mem_Pset_iff_quadDigits`, `four_mul_add_one_mem_Pset`,
  `four_mul_add_two_mem_Pset`, `Pset_digit_closure`: base-`4` characterization of `Pset` and
  closure under `p ↦ 4 * p + 1` and `p ↦ 4 * p + 2`.
- `motzkinMaxWord`, `three_dvd_four_pow_sub_one`, `replicate_one_mem_motzkinLanguage`,
  `quadVal_replicate_one`, `motzkinMaxWord_mem_motzkinLanguage`, `quadVal_motzkinMaxWord`,
  `motzkin_extremal_bounds`: sharp extremal values `(4^ℓ - 1)/3 ≤ [w]_4 ≤ 4^ℓ - 2^ℓ`.
- `inGeneration`, `genLower`, `genUpper`, `inGeneration_iff`, `genLower_mem_inGeneration`,
  `genUpper_mem_inGeneration`, `generation_bounds`, `genLower_strictMono`, `genUpper_strictMono`,
  `genUpper_lt_three_mul_four_pow`, `three_mul_four_pow_lt_genLower_succ`,
  `no_Pset_in_generation_gap`, `no_Pset_in_generation_gap_full`, `three_mul_genLower_succ`:
  generation intervals `[g_d, U_d]`, empty gaps, and `3 * g_{k+1} = 10 * 4^k - 1`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 3 (, lines 272–556): `blockPair`, `blockMorphism`, `quadVal`,
    `motzkinWeight`, `motzkinLanguage`,
    (`primitiveDyckLanguage_eq_blockMorphism`, `disjoint_pairUD_blockMorphism`),
     (`mem_Pset_iff_quadDigits`, `mem_Pset_iff_exists_motzkin`),
     (`four_mul_add_one_mem_Pset`, `four_mul_add_two_mem_Pset`,
    `Pset_digit_closure`),  (`motzkinMaxWord`, `motzkin_extremal_bounds`),
    and  (`inGeneration`, `genLower`, `genUpper`, `generation_bounds`,
    `no_Pset_in_generation_gap`, `three_mul_genLower_succ`).
  - Section 4 (, lines 826–848): `motzkinPrefixHeights`,
    `motzkinPrefixHeights_length`, `mem_motzkinLanguage_iff_prefixHeights`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise Computability

/-! ### 1. Base-4 Block Morphism and Positional Base-4 Value -/

/-- Two-bit `DyckStep` block corresponding to a base-`4` digit `Fin 4`:
`0 ↦ DD`, `1 ↦ DU`, `2 ↦ UD`, `3 ↦ UU`. -/
def blockPair : Fin 4 → List DyckStep
  | ⟨0, _⟩ => [DyckStep.D, DyckStep.D]
  | ⟨1, _⟩ => [DyckStep.D, DyckStep.U]
  | ⟨2, _⟩ => [DyckStep.U, DyckStep.D]
  | ⟨3, _⟩ => [DyckStep.U, DyckStep.U]

/-- Evaluation of `blockPair` on `0`. -/
@[simp, grind =]
theorem blockPair_zero : blockPair 0 = [DyckStep.D, DyckStep.D] := rfl

/-- Evaluation of `blockPair` on `1`. -/
@[simp, grind =]
theorem blockPair_one : blockPair 1 = [DyckStep.D, DyckStep.U] := rfl

/-- Evaluation of `blockPair` on `2`. -/
@[simp, grind =]
theorem blockPair_two : blockPair 2 = [DyckStep.U, DyckStep.D] := rfl

/-- Evaluation of `blockPair` on `3`. -/
@[simp, grind =]
theorem blockPair_three : blockPair 3 = [DyckStep.U, DyckStep.U] := rfl

/-- Every `blockPair d` has length `2`. -/
@[simp]
theorem blockPair_length (d : Fin 4) : (blockPair d).length = 2 := by
  fin_cases d <;> rfl

/-- `blockPair` is injective. -/
theorem blockPair_injective : Function.Injective blockPair := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- The binary value of `blockPair d` equals the base-`4` digit value `d.val`. -/
theorem binVal_blockPair (d : Fin 4) : binVal (blockPair d) = d.val := by
  fin_cases d <;> decide

private lemma exists_blockPair (a b : DyckStep) : ∃ d : Fin 4, blockPair d = [a, b] := by
  cases a <;> cases b
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-- Uniform base-`4` block morphism `φ : List (Fin 4) → List DyckStep`, expanding each base-`4`
digit into its two-step binary block. -/
def blockMorphism (w : List (Fin 4)) : List DyckStep :=
  w.flatMap blockPair

/-- Definitional equality for `blockMorphism`. -/
theorem blockMorphism_def (w : List (Fin 4)) : blockMorphism w = w.flatMap blockPair := rfl

/-- `blockMorphism` maps the empty word to the empty word. -/
@[simp]
theorem blockMorphism_nil : blockMorphism [] = [] := rfl

/-- `blockMorphism` on a singleton digit `[d]` equals `blockPair d`. -/
theorem blockMorphism_singleton (d : Fin 4) : blockMorphism [d] = blockPair d := by
  simp [blockMorphism]

/-- `blockMorphism` on a `cons` prepends `blockPair d`. -/
@[simp]
theorem blockMorphism_cons (d : Fin 4) (w : List (Fin 4)) :
    blockMorphism (d :: w) = blockPair d ++ blockMorphism w := rfl

/-- `blockMorphism` is a monoid homomorphism with respect to list concatenation. -/
@[simp]
theorem blockMorphism_append (u v : List (Fin 4)) :
    blockMorphism (u ++ v) = blockMorphism u ++ blockMorphism v := by
  simp [blockMorphism, List.flatMap_append]

/-- `blockMorphism` doubles word length. -/
@[simp]
theorem blockMorphism_length (w : List (Fin 4)) : (blockMorphism w).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons d w ih => simp [ih]; omega

/-- `blockMorphism` is injective. -/
theorem blockMorphism_injective : Function.Injective blockMorphism := by
  intro u v huv
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => have h := congrArg List.length huv; simp at h; omega
  | cons a u ih =>
    cases v with
    | nil => have h := congrArg List.length huv; simp at h
    | cons b v =>
      simp only [blockMorphism_cons] at huv
      obtain ⟨hpair, htail⟩ := List.append_inj huv (by simp)
      rw [blockPair_injective hpair, ih htail]

/-- Every even-length word over `DyckStep` is uniquely of the form `blockMorphism q`. -/
theorem exists_blockMorphism_of_even_length {w : List DyckStep} (heven : Even w.length) :
    ∃! q : List (Fin 4), blockMorphism q = w := by
  suffices h : ∃ q : List (Fin 4), blockMorphism q = w by
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq, fun q' hq' ↦ blockMorphism_injective (hq'.trans hq.symm)⟩
  obtain ⟨n, hn⟩ := heven
  induction n generalizing w with
  | zero => exact ⟨[], by simp [List.length_eq_zero_iff.mp (by omega)]⟩
  | succ n ih =>
    match w with
    | [] => simp at hn
    | [_] => simp at hn; omega
    | a :: b :: rest =>
      obtain ⟨d, hd⟩ := exists_blockPair a b
      obtain ⟨q, hq⟩ := ih (w := rest) (by simp only [List.length_cons] at hn; omega)
      exact ⟨d :: q, by rw [blockMorphism_cons, hd, hq]; rfl⟩

private lemma blockMorphism_take (q : List (Fin 4)) (j : ℕ) :
    (blockMorphism q).take (2 * j) = blockMorphism (q.take j) := by
  induction q generalizing j with
  | nil => simp
  | cons d q ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [blockMorphism_cons, List.take_succ_cons, blockMorphism_cons,
        show 2 * (j + 1) = (blockPair d).length + 2 * j by simp; omega,
        List.take_append, List.take_of_length_le (by omega),
        show (blockPair d).length + 2 * j - (blockPair d).length = 2 * j by omega, ih]

/-- Big-endian positional base-`4` value `[w]_4` of a word `w` over `Fin 4`. -/
def quadVal (w : List (Fin 4)) : ℕ :=
  wordVal 4 (w.map Fin.val)

/-- Definitional equality for `quadVal`. -/
theorem quadVal_def (w : List (Fin 4)) : quadVal w = wordVal 4 (w.map Fin.val) := rfl

/-- The empty word over `Fin 4` has base-`4` value `0`. -/
@[simp]
theorem quadVal_nil : quadVal [] = 0 := rfl

/-- A singleton word `[d]` over `Fin 4` has base-`4` value `d.val`. -/
@[simp]
theorem quadVal_singleton (d : Fin 4) : quadVal [d] = d.val := by
  simp [quadVal]

/-- Prepending a most-significant base-`4` digit `d` adds `d.val * 4 ^ w.length`. -/
theorem quadVal_cons (d : Fin 4) (w : List (Fin 4)) :
    quadVal (d :: w) = d.val * 4 ^ w.length + quadVal w := by
  simp [quadVal, wordVal_cons]

/-- Appending a least-significant base-`4` digit `d` multiplies `quadVal w` by `4` and adds
`d.val`. -/
@[simp]
theorem quadVal_append_singleton (w : List (Fin 4)) (d : Fin 4) :
    quadVal (w ++ [d]) = quadVal w * 4 + d.val := by
  simp [quadVal]

/-- Concatenation formula for big-endian positional base-`4` values. -/
theorem quadVal_append (u v : List (Fin 4)) :
    quadVal (u ++ v) = quadVal u * 4 ^ v.length + quadVal v := by
  simp [quadVal, wordVal_append]

/-- Any word `w : List (Fin 4)` satisfies `quadVal w < 4 ^ w.length`. -/
theorem quadVal_lt_four_pow (w : List (Fin 4)) : quadVal w < 4 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w d ih =>
    rw [quadVal_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have := d.isLt
    omega

/-- The block morphism preserves numeric values: `[φ(w)]_2 = [w]_4`. -/
theorem binVal_blockMorphism (w : List (Fin 4)) : binVal (blockMorphism w) = quadVal w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    rw [blockMorphism_append, blockMorphism_singleton, binVal_append, blockPair_length,
      binVal_blockPair, ih, quadVal_append_singleton]
    norm_num

/-- Canonical big-endian base-`4` digit expansion `quad(n)` of a natural number `n`. -/
def quadDigits (n : ℕ) : List ℕ :=
  (Nat.digits 4 n).reverse

/-- Definitional equality for `quadDigits`. -/
theorem quadDigits_def (n : ℕ) : quadDigits n = (Nat.digits 4 n).reverse := rfl

/-- The base-`4` expansion of `0` is the empty list. -/
@[simp]
theorem quadDigits_zero : quadDigits 0 = [] := rfl

/-- Evaluating `quadDigits n` in base `4` recovers `n`. -/
@[simp]
theorem wordVal_quadDigits (n : ℕ) : wordVal 4 (quadDigits n) = n := by
  rw [wordVal_def, quadDigits_def, List.reverse_reverse, Nat.ofDigits_digits]

/-- For a word `d :: w` over `Fin 4` with nonzero leading digit `d ≠ 0`, `quadDigits` recovers its
exact digit sequence. -/
theorem quadDigits_eq_of_head_ne_zero {d : Fin 4} (hd : d ≠ 0) (w : List (Fin 4)) :
    quadDigits (quadVal (d :: w)) = (d :: w).map Fin.val := by
  rw [quadDigits_def, quadVal_def, wordVal_def]
  have hdig :
      Nat.digits 4 (Nat.ofDigits 4 ((d :: w).map Fin.val).reverse) =
        ((d :: w).map Fin.val).reverse := by
    apply Nat.digits_ofDigits 4 (by omega)
    · intro x hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.isLt
    · intro hne
      simp [hd]
  rw [hdig, List.reverse_reverse]

/-- Shifting a positive integer `p` left in base `4` and adding a digit `d < 4` appends `d` to
`quadDigits p`. -/
theorem quadDigits_four_mul_add {p d : ℕ} (hp : 0 < p) (hd : d < 4) :
    quadDigits (4 * p + d) = quadDigits p ++ [d] := by
  rw [quadDigits_def, quadDigits_def, show 4 * p + d = d + 4 * p by omega,
    Nat.digits_add 4 (by omega) d p hd (Or.inr hp.ne'), List.reverse_cons]

/-- Every positive natural number has a nonempty base-`4` expansion. -/
theorem quadDigits_length_pos {p : ℕ} (hp : 0 < p) : 0 < (quadDigits p).length := by
  rw [quadDigits_def, List.length_reverse]
  exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne')

/-! ### 2. Two-Coloured Motzkin Words and Prefix Heights -/

/-- Step weight `σ` on base-`4` digits: `σ(3) = 1`, `σ(0) = -1`, `σ(1) = σ(2) = 0`. -/
def motzkinWeightStep : Fin 4 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- Weight of base-`4` digit `0` is `-1`. -/
@[simp, grind =]
theorem motzkinWeightStep_zero : motzkinWeightStep 0 = -1 := rfl

/-- Weight of base-`4` digit `1` is `0`. -/
@[simp, grind =]
theorem motzkinWeightStep_one : motzkinWeightStep 1 = 0 := rfl

/-- Weight of base-`4` digit `2` is `0`. -/
@[simp, grind =]
theorem motzkinWeightStep_two : motzkinWeightStep 2 = 0 := rfl

/-- Weight of base-`4` digit `3` is `1`. -/
@[simp, grind =]
theorem motzkinWeightStep_three : motzkinWeightStep 3 = 1 := rfl

/-- Additive weight `σ(w)` of a word `w` over `Fin 4`. -/
def motzkinWeight (w : List (Fin 4)) : ℤ :=
  (w.map motzkinWeightStep).sum

/-- Definitional equality for `motzkinWeight`. -/
theorem motzkinWeight_def (w : List (Fin 4)) :
    motzkinWeight w = (w.map motzkinWeightStep).sum := rfl

/-- The empty word has Motzkin weight `0`. -/
@[simp]
theorem motzkinWeight_nil : motzkinWeight [] = 0 := rfl

/-- A singleton word `[d]` has Motzkin weight `motzkinWeightStep d`. -/
theorem motzkinWeight_singleton (d : Fin 4) : motzkinWeight [d] = motzkinWeightStep d := by
  simp [motzkinWeight]

/-- Cons formula for `motzkinWeight`. -/
@[simp]
theorem motzkinWeight_cons (d : Fin 4) (w : List (Fin 4)) :
    motzkinWeight (d :: w) = motzkinWeightStep d + motzkinWeight w := by
  simp [motzkinWeight]

/-- Additivity of `motzkinWeight` under word concatenation. -/
@[simp]
theorem motzkinWeight_append (u v : List (Fin 4)) :
    motzkinWeight (u ++ v) = motzkinWeight u + motzkinWeight v := by
  simp [motzkinWeight]

/-- Sequence `h(w) = (σ(c_1), σ(c_1 c_2), ..., σ(c_1 ... c_ℓ))` of weights of nonempty prefixes
of `w`. -/
def motzkinPrefixHeights (w : List (Fin 4)) : List ℤ :=
  (List.range w.length).map fun i ↦ motzkinWeight (w.take (i + 1))

/-- Definitional equality for `motzkinPrefixHeights`. -/
theorem motzkinPrefixHeights_def (w : List (Fin 4)) :
    motzkinPrefixHeights w = (List.range w.length).map fun i ↦ motzkinWeight (w.take (i + 1)) :=
  rfl

/-- The empty word has empty prefix-height sequence. -/
@[simp]
theorem motzkinPrefixHeights_nil : motzkinPrefixHeights [] = [] := rfl

/-- The prefix-height sequence `motzkinPrefixHeights w` has the same length as `w`. -/
@[simp]
theorem motzkinPrefixHeights_length (w : List (Fin 4)) :
    (motzkinPrefixHeights w).length = w.length := by
  simp [motzkinPrefixHeights]

/-- The two-coloured Motzkin language `Motz` over `Fin 4`: words whose prefixes all have
nonnegative weight and whose total weight is `0`. -/
def motzkinLanguage : Language (Fin 4) :=
  {w | (∀ i : ℕ, 0 ≤ motzkinWeight (w.take i)) ∧ motzkinWeight w = 0}

/-- Definitional equality for `motzkinLanguage`. -/
theorem motzkinLanguage_def :
    motzkinLanguage = {w | (∀ i : ℕ, 0 ≤ motzkinWeight (w.take i)) ∧ motzkinWeight w = 0} := rfl

/-- Membership characterization for `motzkinLanguage`. -/
theorem mem_motzkinLanguage_iff {w : List (Fin 4)} :
    w ∈ motzkinLanguage ↔ (∀ i : ℕ, 0 ≤ motzkinWeight (w.take i)) ∧ motzkinWeight w = 0 :=
  Iff.rfl

private lemma getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons _ l ih => cases l with | nil => rfl | cons _ _ => exact ih

/-- Characterization of `motzkinLanguage` in terms of `motzkinPrefixHeights`: every entry of
`motzkinPrefixHeights w` is nonnegative and its last entry (defaulting to `0` on `[]`) is `0`. -/
theorem mem_motzkinLanguage_iff_prefixHeights {w : List (Fin 4)} :
    w ∈ motzkinLanguage ↔
      (∀ x ∈ motzkinPrefixHeights w, 0 ≤ x) ∧ (motzkinPrefixHeights w).getLastD 0 = 0 := by
  have hlast : (motzkinPrefixHeights w).getLastD 0 = motzkinWeight w := by
    cases hlen : w.length with
    | zero => simp [List.length_eq_zero_iff.mp hlen]
    | succ n =>
      rw [motzkinPrefixHeights_def, hlen, List.range_succ, List.map_append, List.map_singleton,
        getLastD_append_singleton, ← hlen, List.take_length]
  rw [mem_motzkinLanguage_iff, hlast]
  refine ⟨fun ⟨hp, ht⟩ ↦ ⟨fun x hx ↦ ?_, ht⟩, fun ⟨hp, ht⟩ ↦ ⟨fun i ↦ ?_, ht⟩⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hp (i + 1)
  · cases i with
    | zero => simp
    | succ j =>
      by_cases hj : j < w.length
      · exact hp _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      · rw [List.take_of_length_le (by omega), ht]

/-- The empty word belongs to `motzkinLanguage`. -/
@[simp]
theorem nil_mem_motzkinLanguage : [] ∈ motzkinLanguage :=
  ⟨fun _ ↦ by simp, rfl⟩

/-- `motzkinLanguage` is closed under concatenation. -/
theorem append_mem_motzkinLanguage {u v : List (Fin 4)}
    (hu : u ∈ motzkinLanguage) (hv : v ∈ motzkinLanguage) : u ++ v ∈ motzkinLanguage := by
  rw [mem_motzkinLanguage_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, by simp [hu.2, hv.2]⟩
  rw [List.take_append]
  by_cases hi : i ≤ u.length
  · rw [Nat.sub_eq_zero_of_le hi, List.take_zero, List.append_nil]; exact hu.1 i
  · rw [List.take_of_length_le (by omega), motzkinWeight_append, hu.2, zero_add]
    exact hv.1 (i - u.length)

private lemma cons_zero_weight_mem_motzkinLanguage_iff {d : Fin 4}
    (hd : motzkinWeightStep d = 0) {w : List (Fin 4)} :
    d :: w ∈ motzkinLanguage ↔ w ∈ motzkinLanguage := by
  simp only [mem_motzkinLanguage_iff, motzkinWeight_cons, hd, zero_add]
  refine ⟨fun ⟨hp, ht⟩ ↦ ⟨fun i ↦ by simpa [List.take_succ_cons, hd] using hp (i + 1), ht⟩,
    fun ⟨hp, ht⟩ ↦ ⟨fun i ↦ ?_, ht⟩⟩
  cases i with
  | zero => simp
  | succ j => simpa [List.take_succ_cons, hd] using hp j

/-- Prepending `1` preserves and reflects membership in `motzkinLanguage`. -/
@[simp]
theorem cons_one_mem_motzkinLanguage_iff {w : List (Fin 4)} :
    (1 : Fin 4) :: w ∈ motzkinLanguage ↔ w ∈ motzkinLanguage :=
  cons_zero_weight_mem_motzkinLanguage_iff rfl

/-- Prepending `2` preserves and reflects membership in `motzkinLanguage`. -/
@[simp]
theorem cons_two_mem_motzkinLanguage_iff {w : List (Fin 4)} :
    (2 : Fin 4) :: w ∈ motzkinLanguage ↔ w ∈ motzkinLanguage :=
  cons_zero_weight_mem_motzkinLanguage_iff rfl

/-- Appending the horizontal step `1` preserves membership in `motzkinLanguage`. -/
theorem append_one_mem_motzkinLanguage {w : List (Fin 4)} (hw : w ∈ motzkinLanguage) :
    w ++ [1] ∈ motzkinLanguage :=
  append_mem_motzkinLanguage hw (cons_one_mem_motzkinLanguage_iff.mpr nil_mem_motzkinLanguage)

/-- Appending the horizontal step `2` preserves membership in `motzkinLanguage`. -/
theorem append_two_mem_motzkinLanguage {w : List (Fin 4)} (hw : w ∈ motzkinLanguage) :
    w ++ [2] ∈ motzkinLanguage :=
  append_mem_motzkinLanguage hw (cons_two_mem_motzkinLanguage_iff.mpr nil_mem_motzkinLanguage)

/-- No word in `motzkinLanguage` starts with `0`. -/
@[simp]
theorem zero_cons_notMem_motzkinLanguage (w : List (Fin 4)) :
    (0 : Fin 4) :: w ∉ motzkinLanguage := fun hw ↦ by
  have h1 := (mem_motzkinLanguage_iff.mp hw).1 1
  simp at h1

/-- Wrapping a Motzkin word between `3` and `0` yields a Motzkin word. -/
theorem wrap_mem_motzkinLanguage {w : List (Fin 4)} (hw : w ∈ motzkinLanguage) :
    [3] ++ w ++ [0] ∈ motzkinLanguage := by
  rw [mem_motzkinLanguage_iff] at hw ⊢
  refine ⟨fun i ↦ ?_, by simp [hw.2]⟩
  cases i with
  | zero => simp
  | succ j =>
    rw [List.append_assoc, List.singleton_append, List.take_succ_cons, motzkinWeight_cons,
      motzkinWeightStep_three]
    by_cases hj : j ≤ w.length
    · rw [List.take_append_of_le_length hj]; have := hw.1 j; omega
    · rw [List.take_of_length_le (by simp; omega), motzkinWeight_append, hw.2]; simp

/-! ### 3. Block-Coding Characterization of Primitive Dyck Words -/

private lemma blockPair_count_sub (d : Fin 4) :
    ((blockPair d).count DyckStep.U : ℤ) - ((blockPair d).count DyckStep.D : ℤ) =
      2 * motzkinWeightStep d := by
  fin_cases d <;> decide

private lemma blockPair_take_one_count_sub (d : Fin 4) :
    (((blockPair d).take 1).count DyckStep.U : ℤ) -
      (((blockPair d).take 1).count DyckStep.D : ℤ) =
      if d = 2 ∨ d = 3 then 1 else -1 := by
  fin_cases d <;> decide

private lemma eq_zero_of_motzkinWeightStep_lt_zero {d : Fin 4}
    (hd : motzkinWeightStep d < 0) : d = 0 := by
  fin_cases d <;> simp_all

private lemma blockMorphism_count_sub (q : List (Fin 4)) :
    ((blockMorphism q).count DyckStep.U : ℤ) - ((blockMorphism q).count DyckStep.D : ℤ) =
      2 * motzkinWeight q := by
  induction q with
  | nil => simp
  | cons d q ih =>
    rw [blockMorphism_cons, List.count_append, List.count_append, motzkinWeight_cons]
    push_cast
    linarith [blockPair_count_sub d]

/-- After `2 * j` bits of `blockMorphism q`, the binary Dyck height equals
`2 * motzkinWeight (q.take j)`. -/
theorem blockMorphism_height_diff (q : List (Fin 4)) (j : ℕ) :
    (((blockMorphism q).take (2 * j)).count DyckStep.U : ℤ) -
      (((blockMorphism q).take (2 * j)).count DyckStep.D : ℤ) =
      2 * motzkinWeight (q.take j) := by
  rw [blockMorphism_take, blockMorphism_count_sub]

/-- Elementwise block-coding characterization of `primitiveDyckLanguage`: a word belongs to
`primitiveDyckLanguage` if and only if it is `[U, D]` or `blockMorphism (3 :: (u ++ [0]))` for
some `u ∈ motzkinLanguage`. -/
theorem mem_primitiveDyckLanguage_iff_blockMorphism {w : List DyckStep} :
    w ∈ primitiveDyckLanguage ↔
      w = [DyckStep.U, DyckStep.D] ∨
        ∃ u ∈ motzkinLanguage, w = blockMorphism (3 :: (u ++ [0])) := by
  constructor
  · intro hw
    obtain ⟨q, rfl, -⟩ := exists_blockMorphism_of_even_length
      (even_length_of_mem_dyckLanguage (primitiveDyckLanguage_le_dyckLanguage hw))
    obtain ⟨hne, hbal, hstrict⟩ := mem_primitiveDyckLanguage_iff.mp hw
    cases q with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      rcases List.eq_nil_or_concat rest with rfl | ⟨u, b, rfl⟩
      · left
        rw [blockMorphism_singleton] at hbal hstrict ⊢
        fin_cases a
        · simp [blockPair] at hbal
        · have h1 := hstrict 1 (by omega) (by simp); simp [blockPair] at h1
        · rfl
        · simp [blockPair] at hbal
      · right
        rw [List.concat_eq_append] at hbal hstrict ⊢
        set q : List (Fin 4) := a :: (u ++ [b])
        have hlen_w : (blockMorphism q).length = 2 * u.length + 4 := by simp [q]; omega
        have ha : a = 3 := by
          have h2 := hstrict 2 (by omega) (by omega)
          rw [show (blockMorphism q).take 2 = blockPair a by simp [q]] at h2
          fin_cases a <;> simp_all [blockPair]
        subst ha
        have htot_q : motzkinWeight q = 0 := by
          have := blockMorphism_count_sub q; rw [hbal, sub_self] at this; omega
        have hb : b = 0 := by
          have hprev := hstrict (2 * (u.length + 1)) (by omega) (by omega)
          have hdiff := blockMorphism_height_diff q (u.length + 1)
          rw [show q.take (u.length + 1) = 3 :: u by simp [q]] at hdiff
          have hq_wt : motzkinWeight q = motzkinWeight (3 :: u) + motzkinWeightStep b := by
            simp [q, add_assoc]
          exact eq_zero_of_motzkinWeightStep_lt_zero (by omega)
        subst hb
        refine ⟨u, ?_, rfl⟩
        have htot_u : motzkinWeight u = 0 := by
          simp only [q, motzkinWeight_cons, motzkinWeight_append, motzkinWeightStep_three,
            motzkinWeightStep_zero, motzkinWeight_nil, add_zero] at htot_q
          omega
        refine ⟨fun i ↦ ?_, htot_u⟩
        by_cases hi : i ≤ u.length
        · have hstep := hstrict (2 * (i + 1)) (by omega) (by omega)
          have hdiff := blockMorphism_height_diff q (i + 1)
          rw [show q.take (i + 1) = 3 :: u.take i by simp [q, List.take_append_of_le_length hi],
            motzkinWeight_cons, motzkinWeightStep_three] at hdiff
          omega
        · rw [List.take_of_length_le (by omega), htot_u]
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨(0 : DyckWord).nest, .nest, rfl⟩
    · set q : List (Fin 4) := 3 :: (u ++ [0])
      rw [mem_motzkinLanguage_iff] at hu
      rw [mem_primitiveDyckLanguage_iff]
      have hlen_q : q.length = u.length + 2 := by simp [q]
      have hlen_w : (blockMorphism q).length = 2 * q.length := blockMorphism_length q
      have hbal_z :
          ((blockMorphism q).count DyckStep.U : ℤ) -
            ((blockMorphism q).count DyckStep.D : ℤ) = 0 := by
        rw [blockMorphism_count_sub]; simp [q, hu.2]
      refine ⟨by simp [q], by omega, fun t ht0 htl ↦ ?_⟩
      have heven_pos : ∀ j : ℕ, 1 ≤ j → j < q.length →
          (2 : ℤ) ≤ (((blockMorphism q).take (2 * j)).count DyckStep.U : ℤ) -
            (((blockMorphism q).take (2 * j)).count DyckStep.D : ℤ) := by
        intro j hj1 hjl
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [blockMorphism_height_diff,
          show q.take (k + 1) = 3 :: u.take k by
            simp [q, List.take_append_of_le_length (by omega : k ≤ u.length)],
          motzkinWeight_cons, motzkinWeightStep_three]
        have := hu.1 k; omega
      rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h2 := heven_pos j (by omega) (by omega)
        rw [show j + j = 2 * j by omega]; omega
      · have hjl : j < q.length := by omega
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · change [DyckStep.U].count DyckStep.D < [DyckStep.U].count DyckStep.U; decide
        · have hsplit :
              (blockMorphism q).take (2 * j + 1) =
                blockMorphism (q.take j) ++ (blockPair q[j]).take 1 := by
            have hq_split : q = q.take j ++ q[j] :: q.drop (j + 1) := by
              rw [← List.drop_eq_getElem_cons hjl, List.take_append_drop]
            conv_lhs => rw [hq_split]
            rw [blockMorphism_append, blockMorphism_cons, List.take_append]
            have hlen_pref : (blockMorphism (q.take j)).length = 2 * j := by
              rw [blockMorphism_length, List.length_take, min_eq_left (by omega)]
            rw [List.take_of_length_le (by omega), hlen_pref,
              show 2 * j + 1 - 2 * j = 1 by omega, List.take_append_of_le_length (by simp)]
          have hstep_z :
              (((blockMorphism q).take (2 * j + 1)).count DyckStep.U : ℤ) -
                (((blockMorphism q).take (2 * j + 1)).count DyckStep.D : ℤ) =
                2 * motzkinWeight (q.take j) + if q[j] = 2 ∨ q[j] = 3 then 1 else -1 := by
            rw [hsplit, List.count_append, List.count_append]; push_cast
            linarith [blockMorphism_count_sub (q.take j), blockPair_take_one_count_sub q[j]]
          have hge2 := heven_pos j hjpos hjl
          rw [blockMorphism_height_diff] at hge2
          split_ifs at hstep_z <;> omega

private lemma mem_image_blockMorphism_wrap {w : List DyckStep} :
    w ∈ (blockMorphism ''
      ({[(3 : Fin 4)]} * motzkinLanguage * {[(0 : Fin 4)]} : Language (Fin 4))) ↔
      ∃ u ∈ motzkinLanguage, w = blockMorphism (3 :: (u ++ [0])) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q ∈ ({[(3 : Fin 4)]} * motzkinLanguage * {[(0 : Fin 4)]} : Language (Fin 4)) at hq
    rcases Language.mem_mul.mp hq with ⟨a, ha, y, hy, rfl⟩
    obtain rfl : y = [0] := hy
    rcases Language.mem_mul.mp ha with ⟨x, hx, u, hu, rfl⟩
    obtain rfl : x = [3] := hx
    exact ⟨u, hu, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨([3] ++ u) ++ [0], ?_, by simp⟩
    change ([3] ++ u) ++ [0] ∈
      ({[(3 : Fin 4)]} * motzkinLanguage * {[(0 : Fin 4)]} : Language (Fin 4))
    exact Language.append_mem_mul (Language.append_mem_mul rfl hu) rfl

/-- Language-level block-coding identity
`primitiveDyckLanguage = {[U, D]} ∪ blockMorphism '' ({[3]} * motzkinLanguage * {[0]})`. -/
theorem primitiveDyckLanguage_eq_blockMorphism :
    primitiveDyckLanguage =
      ({[DyckStep.U, DyckStep.D]} : Set (List DyckStep)) ∪
        (blockMorphism ''
          ({[(3 : Fin 4)]} * motzkinLanguage * {[(0 : Fin 4)]} : Language (Fin 4))) := by
  ext w
  rw [mem_primitiveDyckLanguage_iff_blockMorphism]
  exact or_congr Iff.rfl mem_image_blockMorphism_wrap.symm

/-- The two components `{[U, D]}` and `blockMorphism '' ({[3]} * motzkinLanguage * {[0]})` of
`primitiveDyckLanguage` are disjoint. -/
theorem disjoint_pairUD_blockMorphism :
    Disjoint ({[DyckStep.U, DyckStep.D]} : Set (List DyckStep))
      (blockMorphism ''
        ({[(3 : Fin 4)]} * motzkinLanguage * {[(0 : Fin 4)]} : Language (Fin 4))) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rw [Set.mem_singleton_iff] at hw1
  obtain ⟨u, _, hw2⟩ := mem_image_blockMorphism_wrap.mp hw2
  have hlen := congrArg List.length (hw1.symm.trans hw2)
  simp at hlen

/-! ### 4. Base-4 Characterization and Digit Closure of `Pset` -/

/-- A natural number `p` belongs to `Pset` if and only if `p = quadVal (3 :: w)` for some
two-coloured Motzkin word `w`. -/
theorem mem_Pset_iff_exists_motzkin {p : ℕ} :
    p ∈ Pset ↔ ∃ w ∈ motzkinLanguage, p = quadVal (3 :: w) := by
  rw [mem_Pset_iff]
  constructor
  · rintro ⟨h4p, hge12⟩
    obtain ⟨B, hBP, hBval⟩ := mem_NpDPos_iff.mp (mem_NpDPos_of_mem_NpD_of_pos h4p (by omega))
    rcases mem_primitiveDyckLanguage_iff_blockMorphism.mp hBP with rfl | ⟨w, hw, rfl⟩
    · have : binVal [DyckStep.U, DyckStep.D] = 2 := by decide
      omega
    · rw [binVal_blockMorphism, ← List.cons_append, quadVal_append_singleton] at hBval
      simp only [Fin.val_zero, add_zero] at hBval
      exact ⟨w, hw, by omega⟩
  · rintro ⟨w, hw, rfl⟩
    have hB : blockMorphism (3 :: (w ++ [0])) ∈ primitiveDyckLanguage :=
      mem_primitiveDyckLanguage_iff_blockMorphism.mpr (Or.inr ⟨w, hw, rfl⟩)
    have hval : binVal (blockMorphism (3 :: (w ++ [0]))) = 4 * quadVal (3 :: w) := by
      rw [binVal_blockMorphism, ← List.cons_append, quadVal_append_singleton]; simp [mul_comm]
    have hge3 : 3 ≤ quadVal (3 :: w) := by
      rw [quadVal_cons]
      have : 1 ≤ 4 ^ w.length := Nat.one_le_pow w.length 4 (by omega)
      change 3 ≤ 3 * 4 ^ w.length + quadVal w
      omega
    exact ⟨NpDPos_subset_NpD (mem_NpDPos_iff.mpr ⟨_, hB, hval⟩), by omega⟩

/-- A positive integer `p` belongs to `Pset` if and only if `quadDigits p` has the form `3w` with
`w ∈ motzkinLanguage`. -/
theorem mem_Pset_iff_quadDigits {p : ℕ} (hp : 0 < p) :
    p ∈ Pset ↔ ∃ w ∈ motzkinLanguage, quadDigits p = (3 :: w).map Fin.val := by
  rw [mem_Pset_iff_exists_motzkin]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    have h4 : quadDigits (4 * quadVal (3 :: w) + 0) = quadDigits (quadVal (3 :: w)) ++ [0] :=
      quadDigits_four_mul_add hp (by omega)
    have h4' : 4 * quadVal (3 :: w) + 0 = quadVal (3 :: (w ++ [0])) := by
      rw [← List.cons_append, quadVal_append_singleton]; simp [mul_comm]
    rw [h4', quadDigits_eq_of_head_ne_zero (by decide) (w ++ [0])] at h4
    exact List.append_cancel_right (by simpa using h4.symm)
  · rintro ⟨w, hw, hdig⟩
    refine ⟨w, hw, ?_⟩
    have hval := congrArg (wordVal 4) hdig
    rw [wordVal_quadDigits] at hval
    exact hval

/-- If `p ∈ Pset`, then `4 * p + 1 ∈ Pset`. -/
theorem four_mul_add_one_mem_Pset {p : ℕ} (hp : p ∈ Pset) : 4 * p + 1 ∈ Pset := by
  have hp_pos : 0 < p := by have := three_le_of_mem_Pset hp; omega
  obtain ⟨w, hw, hdig⟩ := (mem_Pset_iff_quadDigits hp_pos).mp hp
  refine (mem_Pset_iff_quadDigits (by omega)).mpr
    ⟨w ++ [1], append_one_mem_motzkinLanguage hw, ?_⟩
  rw [quadDigits_four_mul_add hp_pos (by omega), hdig]
  simp

/-- If `p ∈ Pset`, then `4 * p + 2 ∈ Pset`. -/
theorem four_mul_add_two_mem_Pset {p : ℕ} (hp : p ∈ Pset) : 4 * p + 2 ∈ Pset := by
  have hp_pos : 0 < p := by have := three_le_of_mem_Pset hp; omega
  obtain ⟨w, hw, hdig⟩ := (mem_Pset_iff_quadDigits hp_pos).mp hp
  refine (mem_Pset_iff_quadDigits (by omega)).mpr
    ⟨w ++ [2], append_two_mem_motzkinLanguage hw, ?_⟩
  rw [quadDigits_four_mul_add hp_pos (by omega), hdig]
  simp

/-- Set-level digit closure: `(4 * ·) '' Pset + {1, 2} ⊆ Pset`. -/
theorem Pset_digit_closure : ((4 * ·) '' Pset) + ({1, 2} : Set ℕ) ⊆ Pset := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, d, hd, rfl⟩
  rcases hd with rfl | rfl
  · exact four_mul_add_one_mem_Pset hp
  · exact four_mul_add_two_mem_Pset hp

/-! ### 5. Extremal Base-4 Values of Two-Coloured Motzkin Words -/

/-- Extremal length-`ℓ` two-coloured Motzkin word maximizing `quadVal`: `3^a 0^a` when `ℓ = 2a`
and `3^a 2 0^a` when `ℓ = 2a + 1`. -/
def motzkinMaxWord (ℓ : ℕ) : List (Fin 4) :=
  if ℓ % 2 = 0 then
    List.replicate (ℓ / 2) 3 ++ List.replicate (ℓ / 2) 0
  else
    List.replicate (ℓ / 2) 3 ++ [2] ++ List.replicate (ℓ / 2) 0

/-- Definitional equality for `motzkinMaxWord`. -/
theorem motzkinMaxWord_def (ℓ : ℕ) :
    motzkinMaxWord ℓ =
      if ℓ % 2 = 0 then
        List.replicate (ℓ / 2) 3 ++ List.replicate (ℓ / 2) 0
      else
        List.replicate (ℓ / 2) 3 ++ [2] ++ List.replicate (ℓ / 2) 0 := rfl

/-- Explicit form of `motzkinMaxWord` at even length `2 * a`. -/
theorem motzkinMaxWord_two_mul (a : ℕ) :
    motzkinMaxWord (2 * a) = List.replicate a 3 ++ List.replicate a 0 := by
  simp [motzkinMaxWord]

/-- Explicit form of `motzkinMaxWord` at odd length `2 * a + 1`. -/
theorem motzkinMaxWord_two_mul_add_one (a : ℕ) :
    motzkinMaxWord (2 * a + 1) = List.replicate a 3 ++ [2] ++ List.replicate a 0 := by
  have hdiv : (2 * a + 1) / 2 = a := by omega
  simp [motzkinMaxWord, hdiv]

/-- `3` divides `4 ^ ℓ - 1` for every `ℓ : ℕ`. -/
theorem three_dvd_four_pow_sub_one (ℓ : ℕ) : 3 ∣ 4 ^ ℓ - 1 :=
  ⟨wordVal 4 (List.replicate ℓ 1), (mul_sub_one_wordVal_replicate_one 4 ℓ).symm⟩

/-- The all-ones word `1^ℓ` belongs to `motzkinLanguage` for every `ℓ : ℕ`. -/
theorem replicate_one_mem_motzkinLanguage (ℓ : ℕ) :
    List.replicate ℓ (1 : Fin 4) ∈ motzkinLanguage := by
  induction ℓ with
  | zero => exact nil_mem_motzkinLanguage
  | succ ℓ ih => rw [List.replicate_succ]; exact cons_one_mem_motzkinLanguage_iff.mpr ih

/-- The base-`4` value of `1^ℓ` is `(4 ^ ℓ - 1) / 3`. -/
theorem quadVal_replicate_one (ℓ : ℕ) :
    quadVal (List.replicate ℓ (1 : Fin 4)) = (4 ^ ℓ - 1) / 3 := by
  have hmul : 3 * quadVal (List.replicate ℓ (1 : Fin 4)) = 4 ^ ℓ - 1 := by
    simpa [quadVal, List.map_replicate] using mul_sub_one_wordVal_replicate_one 4 ℓ
  exact Nat.eq_div_of_mul_eq_right (by omega) hmul

private lemma quadVal_replicate_zero (a : ℕ) : quadVal (List.replicate a (0 : Fin 4)) = 0 := by
  simp [quadVal]

private lemma quadVal_replicate_three (a : ℕ) :
    quadVal (List.replicate a (3 : Fin 4)) = 4 ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ', quadVal_append_singleton, ih]
    have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
    have h2 : 1 ≤ 4 ^ (a + 1) := Nat.one_le_pow (a + 1) 4 (by omega)
    change (4 ^ a - 1) * 4 + 3 = 4 ^ (a + 1) - 1
    zify [h1, h2]
    ring

/-- The extremal Motzkin word `motzkinMaxWord ℓ` has length `ℓ`. -/
@[simp]
theorem motzkinMaxWord_length (ℓ : ℕ) : (motzkinMaxWord ℓ).length = ℓ := by
  rw [motzkinMaxWord_def]
  split_ifs <;> simp <;> omega

private lemma replicate_wrap_mem_motzkinLanguage (a : ℕ) {w : List (Fin 4)}
    (hw : w ∈ motzkinLanguage) :
    List.replicate a 3 ++ w ++ List.replicate a 0 ∈ motzkinLanguage := by
  induction a with
  | zero => simpa using hw
  | succ a ih =>
    have heq :
        List.replicate (a + 1) (3 : Fin 4) ++ w ++ List.replicate (a + 1) 0 =
          [3] ++ (List.replicate a 3 ++ w ++ List.replicate a 0) ++ [0] := by
      rw [List.replicate_succ, List.replicate_succ']
      simp [List.append_assoc]
    rw [heq]
    exact wrap_mem_motzkinLanguage ih

/-- The extremal word `motzkinMaxWord ℓ` belongs to `motzkinLanguage` for every `ℓ : ℕ`. -/
theorem motzkinMaxWord_mem_motzkinLanguage (ℓ : ℕ) : motzkinMaxWord ℓ ∈ motzkinLanguage := by
  rcases Nat.even_or_odd ℓ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← two_mul, motzkinMaxWord_two_mul]
    simpa using replicate_wrap_mem_motzkinLanguage a nil_mem_motzkinLanguage
  · rw [motzkinMaxWord_two_mul_add_one]
    exact replicate_wrap_mem_motzkinLanguage a
      (cons_two_mem_motzkinLanguage_iff.mpr nil_mem_motzkinLanguage)

/-- The base-`4` value of `motzkinMaxWord ℓ` equals `4 ^ ℓ - 2 ^ ℓ`. -/
theorem quadVal_motzkinMaxWord (ℓ : ℕ) : quadVal (motzkinMaxWord ℓ) = 4 ^ ℓ - 2 ^ ℓ := by
  rcases Nat.even_or_odd ℓ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← two_mul, motzkinMaxWord_two_mul, quadVal_append, List.length_replicate,
      quadVal_replicate_three, quadVal_replicate_zero, add_zero]
    have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
    have h2 : 2 ^ (2 * a) ≤ 4 ^ (2 * a) := Nat.pow_le_pow_left (by omega) (2 * a)
    zify [h1, h2]
    have h4 : ((4 : ℤ) ^ (2 * a)) = ((4 : ℤ) ^ a) * ((4 : ℤ) ^ a) := by rw [two_mul, pow_add]
    have h24 : ((2 : ℤ) ^ (2 * a)) = (4 : ℤ) ^ a := by rw [pow_mul]; norm_num
    linarith
  · rw [motzkinMaxWord_two_mul_add_one, quadVal_append, quadVal_append_singleton,
      List.length_replicate, quadVal_replicate_three, quadVal_replicate_zero, add_zero]
    change ((4 ^ a - 1) * 4 + 2) * 4 ^ a = 4 ^ (2 * a + 1) - 2 ^ (2 * a + 1)
    have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
    have h2 : 2 ^ (2 * a + 1) ≤ 4 ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) (2 * a + 1)
    zify [h1, h2]
    have h4 : ((4 : ℤ) ^ (2 * a + 1)) = 4 * ((4 : ℤ) ^ a) * ((4 : ℤ) ^ a) := by
      rw [pow_succ, two_mul, pow_add]; ring
    have h24 : ((2 : ℤ) ^ (2 * a + 1)) = 2 * ((4 : ℤ) ^ a) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    linarith

private lemma motzkin_first_return {rest : List (Fin 4)}
    (hw : (3 : Fin 4) :: rest ∈ motzkinLanguage) :
    ∃ u v : List (Fin 4),
      u ∈ motzkinLanguage ∧ v ∈ motzkinLanguage ∧
        (3 : Fin 4) :: rest = 3 :: (u ++ [0] ++ v) := by
  classical
  set w : List (Fin 4) := 3 :: rest
  rw [mem_motzkinLanguage_iff] at hw
  have hex : ∃ r : ℕ, 0 < r ∧ r ≤ w.length ∧ motzkinWeight (w.take r) = 0 :=
    ⟨w.length, by simp [w], le_rfl, by simpa using hw.2⟩
  let r := Nat.find hex
  have hr : 0 < r ∧ r ≤ w.length ∧ motzkinWeight (w.take r) = 0 := Nat.find_spec hex
  have hr_min : ∀ k : ℕ, 0 < k → k < r → 1 ≤ motzkinWeight (w.take k) := fun k hk0 hkr ↦ by
    have hne : motzkinWeight (w.take k) ≠ 0 := fun h0 ↦ Nat.find_min hex hkr ⟨hk0, by omega, h0⟩
    have := hw.1 k; omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have h0 := hr.2.2; rw [show r = 1 by omega] at h0; simp [w] at h0
  have htake_r_eq : w.take r = w.take (r - 1) ++ [w[r - 1]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (l := w) (i := r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at h; exact h
  have hb0 : w[r - 1]'(by omega) = 0 := by
    have hprev := hr_min (r - 1) (by omega) (by omega)
    have h0 := hr.2.2
    rw [htake_r_eq, motzkinWeight_append, motzkinWeight_singleton] at h0
    exact eq_zero_of_motzkinWeightStep_lt_zero (by omega)
  set u : List (Fin 4) := rest.take (r - 2)
  set v : List (Fin 4) := w.drop r
  have htake_r_form : w.take r = 3 :: (u ++ [0]) := by
    rw [htake_r_eq, hb0]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
    rw [hm, List.take_succ_cons, show m = r - 2 by omega, List.cons_append]
  have hu_len : u.length = r - 2 := by
    simp only [u, List.length_take]
    exact min_eq_left (by simp only [w, List.length_cons] at hr; omega)
  have hu_mem : u ∈ motzkinLanguage := by
    have htot_u : motzkinWeight u = 0 := by
      have h0 := hr.2.2; rw [htake_r_form] at h0
      simp only [motzkinWeight_cons, motzkinWeight_append, motzkinWeightStep_three,
        motzkinWeightStep_zero, motzkinWeight_nil, add_zero] at h0
      omega
    refine ⟨fun i ↦ ?_, htot_u⟩
    by_cases hi : i ≤ u.length
    · have hge1 := hr_min (i + 1) (by omega) (by omega)
      have htake_i : w.take (i + 1) = 3 :: u.take i := by
        rw [List.take_succ_cons]; congr 1
        simp only [u, List.take_take, min_eq_left (by omega : i ≤ r - 2)]
      rw [htake_i, motzkinWeight_cons, motzkinWeightStep_three] at hge1; omega
    · rw [List.take_of_length_le (by omega), htot_u]
  have hv_mem : v ∈ motzkinLanguage := by
    have htot_v : motzkinWeight v = 0 := by
      have htot := hw.2
      rw [← List.take_append_drop r w, motzkinWeight_append, hr.2.2, zero_add] at htot
      exact htot
    refine ⟨fun i ↦ ?_, htot_v⟩
    have htake_ri : w.take (r + i) = w.take r ++ v.take i := by
      conv_lhs => rw [← List.take_append_drop r w]
      rw [List.take_append, List.take_of_length_le (by rw [List.length_take_of_le hr.2.1]; omega),
        List.length_take_of_le hr.2.1, Nat.add_sub_cancel_left]
    have hge := hw.1 (r + i)
    rw [htake_ri, motzkinWeight_append, hr.2.2, zero_add] at hge
    exact hge
  refine ⟨u, v, hu_mem, hv_mem, ?_⟩
  have hsplit := (List.take_append_drop r w).symm
  rw [htake_r_form] at hsplit
  simpa [v, List.append_assoc] using hsplit

private lemma motzkin_step_one_two_bounds {k d x : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hlo : (4 ^ k - 1) / 3 ≤ x) (hhi : x ≤ 4 ^ k - 2 ^ k) :
    (4 ^ (k + 1) - 1) / 3 ≤ d * 4 ^ k + x ∧ d * 4 ^ k + x ≤ 4 ^ (k + 1) - 2 ^ (k + 1) := by
  have hmul_lo : 3 * ((4 ^ k - 1) / 3) = 4 ^ k - 1 :=
    Nat.mul_div_cancel' (three_dvd_four_pow_sub_one k)
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
  have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hmul1 : 4 ^ k ≤ d * 4 ^ k := by nlinarith
  have hmul2 : d * 4 ^ k ≤ 2 * 4 ^ k := by nlinarith
  omega

/-- Every length-`ℓ` two-coloured Motzkin word satisfies
`(4 ^ ℓ - 1) / 3 ≤ quadVal w ≤ 4 ^ ℓ - 2 ^ ℓ`. -/
theorem motzkin_extremal_bounds {ℓ : ℕ} {w : List (Fin 4)}
    (hw : w ∈ motzkinLanguage) (hlen : w.length = ℓ) :
    (4 ^ ℓ - 1) / 3 ≤ quadVal w ∧ quadVal w ≤ 4 ^ ℓ - 2 ^ ℓ := by
  induction ℓ using Nat.strong_induction_on generalizing w with
  | _ ℓ ih =>
    cases w with
    | nil => subst hlen; simp
    | cons c rest =>
      set k : ℕ := rest.length
      have hℓ : ℓ = k + 1 := by simpa using hlen.symm
      subst hℓ
      fin_cases c
      · exact (zero_cons_notMem_motzkinLanguage rest hw).elim
      · obtain ⟨hlo, hhi⟩ := ih k (by omega) (cons_one_mem_motzkinLanguage_iff.mp hw) rfl
        rw [quadVal_cons]
        exact motzkin_step_one_two_bounds (d := 1) le_rfl (by omega) hlo hhi
      · obtain ⟨hlo, hhi⟩ := ih k (by omega) (cons_two_mem_motzkinLanguage_iff.mp hw) rfl
        rw [quadVal_cons]
        exact motzkin_step_one_two_bounds (d := 2) (by omega) le_rfl hlo hhi
      · constructor
        · rw [quadVal_cons]
          have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
          change (4 ^ (k + 1) - 1) / 3 ≤ 3 * 4 ^ k + quadVal rest
          omega
        · obtain ⟨u, v, hu, hv, hdecomp⟩ := motzkin_first_return hw
          set a : ℕ := u.length
          set b : ℕ := v.length
          have hk_ab : k = a + b + 1 := by
            have := congrArg List.length hdecomp
            simp only [List.length_cons, List.length_append, List.length_nil] at this
            omega
          have hu_hi : quadVal u ≤ 4 ^ a - 2 ^ a := (ih a (by omega) hu rfl).2
          have hv_hi : quadVal v ≤ 4 ^ b - 2 ^ b := (ih b (by omega) hv rfl).2
          have hval :
              quadVal ((3 : Fin 4) :: rest) =
                3 * 4 ^ (a + b + 1) + quadVal u * 4 ^ (b + 1) + quadVal v := by
            rw [hdecomp, quadVal_cons, List.append_assoc, quadVal_append, List.singleton_append,
              quadVal_cons]
            simp only [List.length_append, List.length_cons, a, b, Fin.val_zero, zero_mul,
              zero_add]
            change 3 * 4 ^ (a + (b + 1)) + (quadVal u * 4 ^ (b + 1) + quadVal v) = _
            rw [show a + (b + 1) = a + b + 1 by omega]; ring
          change quadVal ((3 : Fin 4) :: rest) ≤ _
          rw [hval, hk_ab]
          have hstep :
              3 * 4 ^ (a + b + 1) + quadVal u * 4 ^ (b + 1) + quadVal v ≤
                3 * 4 ^ (a + b + 1) + (4 ^ a - 2 ^ a) * 4 ^ (b + 1) + (4 ^ b - 2 ^ b) := by
            gcongr
          refine hstep.trans ?_
          rw [show a + b + 1 + 1 = a + b + 2 by omega]
          zify [Nat.pow_le_pow_left (by omega : 2 ≤ 4) a,
            Nat.pow_le_pow_left (by omega : 2 ≤ 4) b,
            Nat.pow_le_pow_left (by omega : 2 ≤ 4) (a + b + 2)]
          have h4ab1 : (4 : ℤ) ^ a * (4 : ℤ) ^ (b + 1) = (4 : ℤ) ^ (a + b + 1) := by
            rw [← pow_add, show a + (b + 1) = a + b + 1 by omega]
          have h4tot : 4 * (4 : ℤ) ^ (a + b + 1) = (4 : ℤ) ^ (a + b + 2) := by
            rw [show a + b + 2 = (a + b + 1) + 1 by omega, pow_succ]; ring
          have h4b2b : (4 : ℤ) ^ b = (2 : ℤ) ^ (2 * b) := by rw [pow_mul]; norm_num
          have h2a4b :
              (2 : ℤ) ^ a * (4 : ℤ) ^ (b + 1) = (2 : ℤ) ^ (2 * b) * (2 : ℤ) ^ (a + 2) := by
            rw [pow_succ, h4b2b, pow_add]; norm_num; ring
          have h2tot : (2 : ℤ) ^ (a + b + 2) = (2 : ℤ) ^ b * (2 : ℤ) ^ (a + 2) := by
            rw [← pow_add, show b + (a + 2) = a + b + 2 by omega]
          have hfac1 : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * b) - (2 : ℤ) ^ b :=
            sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
          have hfac2 : (0 : ℤ) ≤ (2 : ℤ) ^ (a + 2) - 1 :=
            sub_nonneg.mpr (one_le_pow₀ (by norm_num))
          linarith [mul_nonneg hfac1 hfac2]

/-! ### 6. Generation Intervals and Inter-Generation Gaps -/

/-- Predicate asserting that `p` is a generation-`d` element of `Pset`, i.e., `p ∈ Pset` and its
canonical base-`4` expansion has length `d`. -/
def inGeneration (d p : ℕ) : Prop :=
  p ∈ Pset ∧ (quadDigits p).length = d

/-- Definitional characterization of `inGeneration`. -/
theorem inGeneration_def (d p : ℕ) : inGeneration d p ↔ p ∈ Pset ∧ (quadDigits p).length = d :=
  Iff.rfl

/-- Minimum element `g_d = 3 * 4 ^ (d - 1) + (4 ^ (d - 1) - 1) / 3` of generation `d`. -/
def genLower (d : ℕ) : ℕ :=
  3 * 4 ^ (d - 1) + (4 ^ (d - 1) - 1) / 3

/-- Definitional equality for `genLower`. -/
theorem genLower_def (d : ℕ) : genLower d = 3 * 4 ^ (d - 1) + (4 ^ (d - 1) - 1) / 3 := rfl

/-- Maximum element `U_d = 4 ^ d - 2 ^ (d - 1)` of generation `d`. -/
def genUpper (d : ℕ) : ℕ :=
  4 ^ d - 2 ^ (d - 1)

/-- Definitional equality for `genUpper`. -/
theorem genUpper_def (d : ℕ) : genUpper d = 4 ^ d - 2 ^ (d - 1) := rfl

/-- Characterization of generation-`d` elements of `Pset` via length-`(d - 1)` Motzkin words. -/
theorem inGeneration_iff {d p : ℕ} :
    inGeneration d p ↔
      1 ≤ d ∧ ∃ w ∈ motzkinLanguage, w.length = d - 1 ∧ p = 3 * 4 ^ (d - 1) + quadVal w := by
  rw [inGeneration_def]
  constructor
  · rintro ⟨hp, hlen⟩
    have hp_pos : 0 < p := by have := three_le_of_mem_Pset hp; omega
    obtain ⟨w, hw, hdig⟩ := (mem_Pset_iff_quadDigits hp_pos).mp hp
    have hd : d = w.length + 1 := by rw [← hlen, hdig]; simp
    refine ⟨by omega, w, hw, by omega, ?_⟩
    have hval := congrArg (wordVal 4) hdig
    rw [wordVal_quadDigits] at hval
    change p = quadVal (3 :: w) at hval
    rw [hval, quadVal_cons, show d - 1 = w.length by omega]; rfl
  · rintro ⟨hd, w, hw, hlen, rfl⟩
    have hp_eq : 3 * 4 ^ (d - 1) + quadVal w = quadVal (3 :: w) := by
      rw [quadVal_cons, hlen]; rfl
    rw [hp_eq]
    refine ⟨mem_Pset_iff_exists_motzkin.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [quadDigits_eq_of_head_ne_zero (by decide) w]; simp [hlen]; omega

private lemma four_pow_eq_four_mul_pred {d : ℕ} (hd : 1 ≤ d) : 4 ^ d = 4 * 4 ^ (d - 1) := by
  conv_lhs => rw [show d = (d - 1) + 1 by omega]
  rw [pow_succ]; ring

/-- The lower endpoint `genLower d` belongs to generation `d` for every `d ≥ 1`. -/
theorem genLower_mem_inGeneration {d : ℕ} (hd : 1 ≤ d) : inGeneration d (genLower d) := by
  refine inGeneration_iff.mpr ⟨hd, List.replicate (d - 1) 1,
    replicate_one_mem_motzkinLanguage (d - 1), List.length_replicate, ?_⟩
  rw [quadVal_replicate_one, genLower_def]

/-- The upper endpoint `genUpper d` belongs to generation `d` for every `d ≥ 1`. -/
theorem genUpper_mem_inGeneration {d : ℕ} (hd : 1 ≤ d) : inGeneration d (genUpper d) := by
  refine inGeneration_iff.mpr ⟨hd, motzkinMaxWord (d - 1),
    motzkinMaxWord_mem_motzkinLanguage (d - 1), motzkinMaxWord_length (d - 1), ?_⟩
  rw [quadVal_motzkinMaxWord, genUpper_def]
  have h24 : 2 ^ (d - 1) ≤ 4 ^ (d - 1) := Nat.pow_le_pow_left (by omega) (d - 1)
  have hpow := four_pow_eq_four_mul_pred hd
  omega

/-- Every generation-`d` element of `Pset` lies in `[genLower d, genUpper d]`. -/
theorem generation_bounds {d p : ℕ} (hd : 1 ≤ d) (hp : inGeneration d p) :
    genLower d ≤ p ∧ p ≤ genUpper d := by
  obtain ⟨_, w, hw, hlen, rfl⟩ := inGeneration_iff.mp hp
  obtain ⟨hlo, hhi⟩ := motzkin_extremal_bounds hw hlen
  have h24 : 2 ^ (d - 1) ≤ 4 ^ (d - 1) := Nat.pow_le_pow_left (by omega) (d - 1)
  have hpow := four_pow_eq_four_mul_pred hd
  rw [genLower_def, genUpper_def]
  omega

/-- The upper endpoint `genUpper d` is strictly below `3 * 4 ^ d` for every `d ≥ 1`. -/
theorem genUpper_lt_three_mul_four_pow {d : ℕ} (hd : 1 ≤ d) : genUpper d < 3 * 4 ^ d := by
  rw [genUpper_def]
  have h4 : 4 ≤ 4 ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < 4) hd
  have hsub : 4 ^ d - 2 ^ (d - 1) ≤ 4 ^ d := Nat.sub_le _ _
  omega

/-- The next generation begins strictly above `3 * 4 ^ d`: `3 * 4 ^ d < genLower (d + 1)` for
every `d ≥ 1`. -/
theorem three_mul_four_pow_lt_genLower_succ {d : ℕ} (hd : 1 ≤ d) :
    3 * 4 ^ d < genLower (d + 1) := by
  rw [genLower_def, Nat.add_sub_cancel]
  have h4 : 4 ≤ 4 ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < 4) hd
  omega

private lemma genLower_le_genUpper {d : ℕ} (hd : 1 ≤ d) : genLower d ≤ genUpper d :=
  (generation_bounds hd (genLower_mem_inGeneration hd)).2

/-- `genLower` is strictly increasing on `{d : ℕ | 1 ≤ d}`. -/
theorem genLower_strictMono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    genLower d₁ < genLower d₂ := by
  have hstep : ∀ d : ℕ, 1 ≤ d → genLower d < genLower (d + 1) := fun d hd ↦
    lt_of_le_of_lt (genLower_le_genUpper hd)
      ((genUpper_lt_three_mul_four_pow hd).trans (three_mul_four_pow_lt_genLower_succ hd))
  have hle : d₁ + 1 ≤ d₂ := hlt; clear hlt
  induction hle with
  | refl => exact hstep d₁ hd₁
  | @step m h ih => exact ih.trans (hstep m (Nat.le_trans hd₁ (Nat.le_of_succ_le h)))

/-- `genUpper` is strictly increasing on `{d : ℕ | 1 ≤ d}`. -/
theorem genUpper_strictMono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    genUpper d₁ < genUpper d₂ := by
  have hstep : ∀ d : ℕ, 1 ≤ d → genUpper d < genUpper (d + 1) := fun d hd ↦
    lt_of_lt_of_le
      ((genUpper_lt_three_mul_four_pow hd).trans (three_mul_four_pow_lt_genLower_succ hd))
      (genLower_le_genUpper (by omega))
  have hle : d₁ + 1 ≤ d₂ := hlt; clear hlt
  induction hle with
  | refl => exact hstep d₁ hd₁
  | @step m h ih => exact ih.trans (hstep m (Nat.le_trans hd₁ (Nat.le_of_succ_le h)))

/-- There is no element of `Pset` in the full inter-generation gap
`(genUpper d, genLower (d + 1))`. -/
theorem no_Pset_in_generation_gap_full {d p : ℕ} (hd : 1 ≤ d) (hp : p ∈ Pset) :
    ¬ (genUpper d < p ∧ p < genLower (d + 1)) := by
  rintro ⟨hgt, hlt⟩
  set k : ℕ := (quadDigits p).length
  have hgen : inGeneration k p := ⟨hp, rfl⟩
  have hk1 : 1 ≤ k := (inGeneration_iff.mp hgen).1
  obtain ⟨hlo, hhi⟩ := generation_bounds hk1 hgen
  by_cases hkd : k ≤ d
  · rcases eq_or_lt_of_le hkd with heq | hkd_lt
    · rw [heq] at hhi; omega
    · have := genUpper_strictMono hk1 hkd_lt; omega
  · rcases eq_or_lt_of_le (show d + 1 ≤ k by omega) with heq | hdk_lt
    · rw [← heq] at hlo; omega
    · have := genLower_strictMono (by omega) hdk_lt; omega

/-- There is no element of `Pset` in the gap `(genUpper d, 3 * 4 ^ d)`. -/
theorem no_Pset_in_generation_gap {d p : ℕ} (hd : 1 ≤ d) (hp : p ∈ Pset) :
    ¬ (genUpper d < p ∧ p < 3 * 4 ^ d) := fun ⟨hgt, hlt⟩ ↦
  no_Pset_in_generation_gap_full hd hp ⟨hgt, hlt.trans (three_mul_four_pow_lt_genLower_succ hd)⟩

/-- Exact identity `3 * genLower (k + 1) = 10 * 4 ^ k - 1` for every `k : ℕ`. -/
theorem three_mul_genLower_succ (k : ℕ) : 3 * genLower (k + 1) = 10 * 4 ^ k - 1 := by
  rw [genLower_def, Nat.add_sub_cancel, Nat.mul_add,
    Nat.mul_div_cancel' (three_dvd_four_pow_sub_one k)]
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  omega

end Papers.arxiv_2607_23521
