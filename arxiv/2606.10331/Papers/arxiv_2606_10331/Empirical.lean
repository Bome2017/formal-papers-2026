module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himaghna Roy Choudhury, Shicheng Wei,
   "Prime Quadruplets and Jump Conditions on Arithmetic Functions", arXiv:2606.10331,
   https://arxiv.org/abs/2606.10331. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10331.Semiprime

import Mathlib.Tactic.NormNum.Prime

/-!
# Sieve Primality Criterion, OEIS `A007530` Prefix, and Computed Table (`arXiv:2606.10331`)

Formalization of the provable mathematical components of Section 2 (OEIS `A007530` initial terms),
Section 4, and Appendix A (`\label{app:solutions}`, Table
`\label{tab:solutions}`) of Himaghna Roy Choudhury and Shicheng Wei,
*Prime Quadruplets and Jump Conditions on Arithmetic Functions* (`arXiv:2606.10331`):

* the segmented-sieve primality criterion `n.Prime ↔ φ n = n - 1` for candidate `n ≥ 2` (together
  with the boundary counterexample at `n = 0`);
* complete classification of prime quadruplets `p ≤ 2081` as the initial eight terms
  `[5, 11, 101, 191, 821, 1481, 1871, 2081]` of OEIS `A007530`; and
* formal verification under standard Lean axioms that all 166 tabulated solutions in Appendix A
  are strictly increasing, lie below `10 ^ 12`, satisfy `n = p * (p + 8)` for verified prime
  quadruplets `5 ≤ p ≤ 983441`, satisfy `IsCompositeJumpSolution n`, are squarefree semiprimes,
  and satisfy `n ≡ 65 [MOD 72]`.

The paper's exhaustive negative check showing that no further composite integers in
`[65, 10 ^ 12)` outside the 166 tabulated entries satisfy the jump conditions comes from the
authors' external C++ segmented-sieve program and lies outside this Lean formalization.

## Main declarations

- `Papers.arxiv_2606_10331.sieve_prime_iff_totient_eq_sub_one`,
  `Papers.arxiv_2606_10331.zero_totient_eq_sub_one_not_prime`: Section 4 (Algorithmic Method)
  sieve primality criterion on `2 ≤ n` and the `n = 0` boundary witness.
- `Papers.arxiv_2606_10331.a007530Prefix`,
  `Papers.arxiv_2606_10331.a007530Prefix_def`,
  `Papers.arxiv_2606_10331.a007530Prefix_complete`: complete classification of prime quadruplets
  with `p ≤ 2081`.
- `Papers.arxiv_2606_10331.computedQuadrupletSeedBlocks`,
  `Papers.arxiv_2606_10331.computedSolutionBlocks`,
  `Papers.arxiv_2606_10331.computedQuadrupletSeedsUpTo10Pow12`,
  `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12`,
  `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12_length`,
  `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12_pairwise_lt`,
  `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12_lt_ten_pow_twelve`,
  `Papers.arxiv_2606_10331.forall_mem_computedQuadrupletSeedsUpTo10Pow12_isPrimeQuadruplet`,
  `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet`,
  `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_isCompositeJumpSolution`,
  `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_modEq_65`,
  `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_isSemiprime_squarefree`:
  complete verification of all 166 Appendix A solutions.

## Source correspondence

- `main.tex` (`arXiv:2606.10331`):
  - Section 2 (`\label{sec:semiprime-char}`, OEIS `A007530` prefix):
    `Papers.arxiv_2606_10331.a007530Prefix`,
    `Papers.arxiv_2606_10331.a007530Prefix_complete`.
  - Section 4:
    - Sieve primality criterion: `Papers.arxiv_2606_10331.sieve_prime_iff_totient_eq_sub_one`,
      `Papers.arxiv_2606_10331.zero_totient_eq_sub_one_not_prime`.
    - Properties of the 166 computed solutions:
      `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12_length`,
      `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet`,
      `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_isCompositeJumpSolution`,
      `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_modEq_65`,
      `Papers.arxiv_2606_10331.forall_mem_computedSolutionsUpTo10Pow12_isSemiprime_squarefree`.
  - Appendix A:
    `Papers.arxiv_2606_10331.computedSolutionBlocks`,
    `Papers.arxiv_2606_10331.computedSolutionsUpTo10Pow12`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10331

open ArithmeticFunction Nat

/-! ### 1. Sieve Primality Criterion -/

/-- Sieve primality criterion on candidate integers `n ≥ 2`:
`n` is prime if and only if `φ(n) = n - 1`. -/
theorem sieve_prime_iff_totient_eq_sub_one {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ φ n = n - 1 :=
  (Nat.totient_eq_iff_prime (by omega)).symm

/-- Boundary sharpness for `sieve_prime_iff_totient_eq_sub_one`: `φ 0 = 0 = 0 - 1` holds by
truncated natural subtraction, even though `0` is not prime. -/
theorem zero_totient_eq_sub_one_not_prime :
    φ 0 = (0 : ℕ) - 1 ∧ ¬ (0 : ℕ).Prime := by
  decide

/-! ### 2. OEIS `A007530` Prefix up to `2081` -/

/-- The initial eight terms of OEIS `A007530` (prime quadruplet starting primes `≤ 2081`). -/
def a007530Prefix : List ℕ :=
  [5, 11, 101, 191, 821, 1481, 1871, 2081]

/-- Definitional equality for `a007530Prefix`. -/
lemma a007530Prefix_def :
    a007530Prefix = [5, 11, 101, 191, 821, 1481, 1871, 2081] :=
  rfl

/-- Every term of `a007530Prefix` starts a prime quadruplet. -/
theorem forall_mem_a007530Prefix_isPrimeQuadruplet :
    ∀ p ∈ a007530Prefix, IsPrimeQuadruplet p := by
  rw [a007530Prefix_def]
  repeat
    refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  exact List.forall_mem_nil _

private def hasSmallFactor (m : ℕ) : Bool :=
  ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).any fun d ↦
    decide (1 < d ∧ d < m ∧ m % d = 0)

private lemma not_prime_of_hasSmallFactor {m : ℕ} (h : hasSmallFactor m = true) :
    ¬ m.Prime := by
  intro hp
  simp only [hasSmallFactor, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, -, hd1, hdm, hmod⟩ := h
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega

private lemma a007530_step_check :
    ∀ k ∈ List.range 70,
      11 + 30 * k ∈ a007530Prefix ∨
        hasSmallFactor (11 + 30 * k) = true ∨
        hasSmallFactor (11 + 30 * k + 2) = true ∨
        hasSmallFactor (11 + 30 * k + 6) = true ∨
        hasSmallFactor (11 + 30 * k + 8) = true := by
  decide

/-- Complete classification of prime quadruplets up to `2081`: `p ≤ 2081` starts a prime
quadruplet if and only if `p` belongs to `a007530Prefix`. -/
theorem a007530Prefix_complete :
    ∀ p ≤ 2081, IsPrimeQuadruplet p ↔ p ∈ a007530Prefix := by
  intro p hp_le
  refine ⟨fun hp ↦ ?_, fun hmem ↦ forall_mem_a007530Prefix_isPrimeQuadruplet p hmem⟩
  rcases hp.five_or_modEq_eleven_mod_thirty with rfl | hmod
  · simp [a007530Prefix]
  · set k := p / 30
    have hk_eq : p = 11 + 30 * k := by omega
    have hk_lt : k < 70 := by omega
    have hstep := a007530_step_check k (List.mem_range.mpr hk_lt)
    rw [← hk_eq] at hstep
    rcases hstep with hmem | h0 | h2 | h6 | h8
    · exact hmem
    · exact absurd hp.1 (not_prime_of_hasSmallFactor h0)
    · exact absurd hp.2.1 (not_prime_of_hasSmallFactor h2)
    · exact absurd hp.2.2.1 (not_prime_of_hasSmallFactor h6)
    · exact absurd hp.2.2.2 (not_prime_of_hasSmallFactor h8)

/-! ### 3. Computed Solutions up to `10 ^ 12` -/

/-- The 166 prime-quadruplet starting primes `p ≤ 983441` below `10 ^ 12`, partitioned into
eight blocks of size `≤ 21`. -/
def computedQuadrupletSeedBlocks : List (List ℕ) :=
  [[5, 11, 101, 191, 821, 1481, 1871, 2081, 3251, 3461, 5651, 9431, 13001, 15641, 15731, 16061,
    18041, 18911, 19421, 21011, 22271],
   [25301, 31721, 34841, 43781, 51341, 55331, 62981, 67211, 69491, 72221, 77261, 79691, 81041,
    82721, 88811, 97841, 99131, 101111, 109841, 116531, 119291],
   [122201, 135461, 144161, 157271, 165701, 166841, 171161, 187631, 194861, 195731, 201491, 201821,
    217361, 225341, 240041, 243701, 247601, 247991, 257861, 260411, 266681],
   [268811, 276041, 284741, 285281, 294311, 295871, 299471, 300491, 301991, 326141, 334421, 340931,
    346391, 347981, 354251, 358901, 361211, 375251, 388691, 389561, 392261],
   [394811, 397541, 397751, 402131, 402761, 412031, 419051, 420851, 427241, 442571, 444341, 452531,
    463451, 465161, 467471, 470081, 477011, 490571, 495611, 500231, 510611],
   [518801, 536441, 536771, 539501, 549161, 559211, 563411, 570041, 572651, 585911, 594821, 597671,
    607301, 622241, 626621, 632081, 632321, 633461, 633791, 654161, 657491],
   [661091, 663581, 664661, 666431, 680291, 681251, 691721, 705161, 715151, 734471, 736361, 739391,
    768191, 773021, 795791, 803441, 814061, 822161, 823721, 829721],
   [833711, 837071, 845981, 854921, 855731, 857951, 875261, 876011, 881471, 889871, 907391, 930071,
    938051, 946661, 954971, 958541, 959471, 976301, 978071, 983441]]

/-- All `166` composite jump solutions below `10 ^ 12`, partitioned into eight blocks of size
`≤ 21`. -/
def computedSolutionBlocks : List (List ℕ) :=
  [[65, 209, 11009, 38009, 680609, 2205209, 3515609, 4347209, 10595009, 12006209, 31979009,
    89019209, 169130009, 244766009, 247590209, 258084209, 325622009, 357777209, 377330609,
    441630209, 496175609],
   [640343009, 1006475609, 1214174009, 1917126209, 2636309009, 3061962209, 3967110209, 4517856209,
    4829555009, 5216450609, 5969880209, 6351293009, 6568292009, 6843425609, 7888104209,
    9573644009, 9827748209, 10224243209, 12065924009, 13580406209, 14231297009],
   [14934062009, 18350766209, 20783547209, 24735425609, 27458147009, 27837254009, 29297457209,
    35206893209, 37972368209, 38312190209, 40600235009, 40733330609, 47247543209, 50780369009,
    57621602009, 59392127009, 61308236009, 61501520009, 66494358209, 67815972209, 71120889209],
   [72261504209, 76200842009, 81079715009, 81387531209, 86621319209, 87542015609, 89685275609,
    90297245009, 91200980009, 106370561009, 111840080609, 116236674209, 119989496009,
    121093560209, 125496605009, 128812799009, 130476276209, 140816315009, 151083803009,
    151760889209, 153871830209],
   [155878884209, 158042027009, 158209040009, 161712558209, 162219645209, 169772841209,
    175607093009, 177118931009, 182538290009, 195872630609, 197442479009, 204787926209,
    214790537009, 216378477209, 218532875609, 220979907209, 227543310209, 240663830609,
    245634228209, 250235055209, 260727678209],
   [269158628009, 287773238009, 288127400609, 291065645009, 301582197209, 312721416209,
    317436462209, 324951302009, 327933749009, 343296387209, 353816780609, 357215405609,
    368819363009, 387188840009, 392658890609, 399531447209, 399834905609, 401277906209,
    401696102009, 427931847209, 432299675009],
   [437046599009, 440345052209, 441779562209, 444135609209, 462801287009, 464108375009,
    478483475609, 497257677209, 511446674009, 539453525609, 542233413209, 546704966009,
    590123558009, 597567650609, 633289682009, 645523868009, 662701824209, 675955287209,
    678522875609, 688443575609],
   [695080701209, 700694555609, 715690620209, 730896755609, 732282390209, 736086782009,
    766088820209, 767402280209, 776998175609, 791877515609, 823365686009, 865039505609,
    879947183009, 896174622209, 911977250609, 918808517009, 920592275609, 953171453009,
    956630705609, 967164068009]]

/-- The 166 prime-quadruplet starting primes `p ≤ 983441` generating all computed composite jump
solutions below `10 ^ 12`. -/
def computedQuadrupletSeedsUpTo10Pow12 : List ℕ :=
  computedQuadrupletSeedBlocks.flatten

/-- Definitional equality for `computedQuadrupletSeedsUpTo10Pow12`. -/
lemma computedQuadrupletSeedsUpTo10Pow12_def :
    computedQuadrupletSeedsUpTo10Pow12 = computedQuadrupletSeedBlocks.flatten :=
  rfl

/-- Flattened list of the `166` tabulated composite jump solutions below `10 ^ 12`. -/
def computedSolutionsUpTo10Pow12 : List ℕ :=
  computedSolutionBlocks.flatten

/-- Definitional equality for `computedSolutionsUpTo10Pow12`. -/
lemma computedSolutionsUpTo10Pow12_def :
    computedSolutionsUpTo10Pow12 = computedSolutionBlocks.flatten :=
  rfl

private lemma computedSolutionBlocks_eq_map :
    computedSolutionBlocks =
      computedQuadrupletSeedBlocks.map (List.map (fun p ↦ p * (p + 8))) := by
  dsimp only [computedSolutionBlocks, computedQuadrupletSeedBlocks]
  simp only [List.map_cons, List.map_nil]

/-- Equality linking `computedSolutionsUpTo10Pow12` to `p * (p + 8)` over
`computedQuadrupletSeedsUpTo10Pow12`. -/
theorem computedSolutionsUpTo10Pow12_eq_map :
    computedSolutionsUpTo10Pow12 =
      computedQuadrupletSeedsUpTo10Pow12.map (fun p ↦ p * (p + 8)) := by
  rw [computedSolutionsUpTo10Pow12_def, computedQuadrupletSeedsUpTo10Pow12_def,
    List.map_flatten, computedSolutionBlocks_eq_map]

/-- The list `computedSolutionsUpTo10Pow12` has length `166`. -/
theorem computedSolutionsUpTo10Pow12_length :
    computedSolutionsUpTo10Pow12.length = 166 := by
  rw [computedSolutionsUpTo10Pow12_def, List.length_flatten]
  decide

private lemma isChain_append_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.IsChain (· < ·)) (h₂ : l₂.IsChain (· < ·))
    (hbridge : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a < b) :
    (l₁ ++ l₂).IsChain (· < ·) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · rcases l₂ with _ | ⟨z, zs⟩
      · simp
      · exact List.IsChain.cons_cons (hbridge x rfl z rfl) h₂
    · simp only [List.cons_append]
      exact List.IsChain.cons_cons h₁.rel (ih h₁.of_cons (by simpa using hbridge))

private lemma head?_flatten_of_ne_nil :
    ∀ {b : List ℕ} {rest : List (List ℕ)}, b ≠ [] →
      (b :: rest).flatten.head? = b.head?
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

private lemma isChain_flatten_lt :
    ∀ L : List (List ℕ),
      (∀ b ∈ L, b ≠ [] ∧ b.IsChain (· < ·)) →
      L.IsChain (fun b₁ b₂ ↦ ∀ a ∈ b₁.getLast?, ∀ b ∈ b₂.head?, a < b) →
      L.flatten.IsChain (· < ·)
  | [], _, _ => List.IsChain.nil
  | [b], hb, _ => by
    simpa using (hb b List.mem_cons_self).2
  | b₁ :: b₂ :: rest, hb, hlink => by
    have hb₁ := hb b₁ List.mem_cons_self
    have hb₂_ne : b₂ ≠ [] := (hb b₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hrest : (b₂ :: rest).flatten.IsChain (· < ·) :=
      isChain_flatten_lt (b₂ :: rest)
        (fun b hm ↦ hb b (List.mem_cons_of_mem _ hm)) hlink.of_cons
    have hhead : (b₂ :: rest).flatten.head? = b₂.head? :=
      head?_flatten_of_ne_nil hb₂_ne
    simpa [List.flatten_cons] using isChain_append_lt hb₁.2 hrest fun a ha c hc ↦
      hlink.rel a ha c (hhead ▸ hc)

/-- The `166` tabulated solutions in `computedSolutionsUpTo10Pow12` are strictly increasing
(hence pairwise distinct). -/
theorem computedSolutionsUpTo10Pow12_pairwise_lt :
    computedSolutionsUpTo10Pow12.Pairwise (· < ·) := by
  have hblocks : ∀ b ∈ computedSolutionBlocks, b ≠ [] ∧ b.IsChain (· < ·) := by
    dsimp only [computedSolutionBlocks]
    iterate 8 refine List.forall_mem_cons.mpr ⟨by decide, ?_⟩
    exact List.forall_mem_nil _
  have hlink :
      computedSolutionBlocks.IsChain (fun b₁ b₂ ↦ ∀ a ∈ b₁.getLast?, ∀ b ∈ b₂.head?, a < b) := by
    dsimp only [computedSolutionBlocks]
    iterate 7 refine List.IsChain.cons_cons (by decide) ?_
    exact List.IsChain.singleton _
  rw [computedSolutionsUpTo10Pow12_def]
  exact (isChain_flatten_lt computedSolutionBlocks hblocks hlink).pairwise

/-- Every element of `computedSolutionsUpTo10Pow12` is strictly less than `10 ^ 12`. -/
theorem computedSolutionsUpTo10Pow12_lt_ten_pow_twelve :
    ∀ n ∈ computedSolutionsUpTo10Pow12, n < 10 ^ 12 := by
  have hblocks : ∀ b ∈ computedSolutionBlocks, ∀ n ∈ b, n < 10 ^ 12 := by
    dsimp only [computedSolutionBlocks]
    iterate 8 refine List.forall_mem_cons.mpr ⟨by decide, ?_⟩
    exact List.forall_mem_nil _
  intro n hn
  rw [computedSolutionsUpTo10Pow12_def, List.mem_flatten] at hn
  obtain ⟨b, hb_mem, hn_mem⟩ := hn
  exact hblocks b hb_mem n hn_mem

/-- Every seed `p` in `computedQuadrupletSeedsUpTo10Pow12` satisfies `5 ≤ p` and
`IsPrimeQuadruplet p`. -/
theorem forall_mem_computedQuadrupletSeedsUpTo10Pow12_isPrimeQuadruplet :
    ∀ p ∈ computedQuadrupletSeedsUpTo10Pow12, 5 ≤ p ∧ IsPrimeQuadruplet p := by
  have hblocks : ∀ b ∈ computedQuadrupletSeedBlocks, ∀ p ∈ b, IsPrimeQuadruplet p := by
    dsimp only [computedQuadrupletSeedBlocks]
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals
      repeat
        refine List.forall_mem_cons.mpr
          ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
      exact List.forall_mem_nil _
  intro p hp
  rw [computedQuadrupletSeedsUpTo10Pow12_def, List.mem_flatten] at hp
  obtain ⟨b, hb_mem, hp_mem⟩ := hp
  have hp_quad := hblocks b hb_mem p hp_mem
  exact ⟨hp_quad.five_le, hp_quad⟩

/-- Every `n ∈ computedSolutionsUpTo10Pow12` has the form `n = p * (p + 8)` for a prime
quadruplet `p ≥ 5`. -/
theorem forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet :
    ∀ n ∈ computedSolutionsUpTo10Pow12,
      ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8) := by
  intro n hn
  rw [computedSolutionsUpTo10Pow12_eq_map, List.mem_map] at hn
  obtain ⟨p, hp_mem, rfl⟩ := hn
  obtain ⟨hp5, hp_quad⟩ := forall_mem_computedQuadrupletSeedsUpTo10Pow12_isPrimeQuadruplet p hp_mem
  exact ⟨p, hp5, hp_quad, rfl⟩

/-- Every `n ∈ computedSolutionsUpTo10Pow12` satisfies `IsCompositeJumpSolution n`. -/
theorem forall_mem_computedSolutionsUpTo10Pow12_isCompositeJumpSolution :
    ∀ n ∈ computedSolutionsUpTo10Pow12, IsCompositeJumpSolution n := by
  intro n hn
  obtain ⟨p, -, hp_quad, rfl⟩ :=
    forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet n hn
  exact isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet hp_quad

/-- Every `n ∈ computedSolutionsUpTo10Pow12` satisfies `n ≡ 65 [MOD 72]`. -/
theorem forall_mem_computedSolutionsUpTo10Pow12_modEq_65 :
    ∀ n ∈ computedSolutionsUpTo10Pow12, n ≡ 65 [MOD 72] := by
  intro n hn
  obtain ⟨p, -, hp_quad, rfl⟩ :=
    forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet n hn
  exact mul_add_eight_modEq_65_of_isPrimeQuadruplet hp_quad

/-- Every `n ∈ computedSolutionsUpTo10Pow12` is a squarefree semiprime. -/
theorem forall_mem_computedSolutionsUpTo10Pow12_isSemiprime_squarefree :
    ∀ n ∈ computedSolutionsUpTo10Pow12, n.IsSemiprime ∧ Squarefree n := by
  intro n hn
  obtain ⟨p, -, hp_quad, rfl⟩ :=
    forall_mem_computedSolutionsUpTo10Pow12_exists_primeQuadruplet n hn
  exact ⟨hp_quad.isSemiprime_mul, hp_quad.squarefree_mul⟩

end Papers.arxiv_2606_10331
