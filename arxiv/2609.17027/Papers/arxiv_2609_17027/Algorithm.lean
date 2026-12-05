module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Instances
public import Papers.arxiv_2609_17027.DynamicProgram
public import Papers.arxiv_2609_17027.Reflections

/-!
# Cubic-Time Algorithm for Palindromic Length and Optimal Factorization

For any basis `X` with `[DecidableEq X]` and any element `g : FreeGroup X`, this module constructs
computable algorithms for computing the exact palindromic length `palindromicLengthAlg g` and
recovering an optimal palindromic factorization `optimalPalindromicFactorization g`, together with
explicit `O(n^3)`-time and `O(n^2)`-space complexity bounds (`n = g.toWord.length`), all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.coxeterReduceWithSteps`,
  `Papers.arxiv_2609_17027.coxeterEncodeWithSteps`,
  `Papers.arxiv_2609_17027.matchingToExtensionReflectionsWithSteps`: step-counting Coxeter
  reduction, mechanical Coxeter encoding, and matching-to-reflection factorization.
* `Papers.arxiv_2609_17027.palindromicLengthAlg`,
  `Papers.arxiv_2609_17027.palindromicLengthAlg_eq`,
  `Papers.arxiv_2609_17027.optimalCosetFlag`,
  `Papers.arxiv_2609_17027.optimalPalindromicFactorization`,
  `Papers.arxiv_2609_17027.isPalindrome_of_mem_optimalPalindromicFactorization`,
  `Papers.arxiv_2609_17027.prod_optimalPalindromicFactorization`,
  `Papers.arxiv_2609_17027.length_optimalPalindromicFactorization`: computable palindromic length
  and optimal palindrome factorization in `FreeGroup X`.
* `Papers.arxiv_2609_17027.palindromicAlgSpace`,
  `Papers.arxiv_2609_17027.palindromicLengthAlgSteps`,
  `Papers.arxiv_2609_17027.optimalPalindromicFactorizationSteps`,
  `Papers.arxiv_2609_17027.algorithmic_palindromic_length`,
  `Papers.arxiv_2609_17027.algorithmic_palindromic_length_isBigO`: explicit polynomial and
  asymptotic `O(n^3)`-time, `O(n^2)`-space complexity bounds.
* `Papers.arxiv_2609_17027.palindromicLengthAlg_example_aba`,
  `Papers.arxiv_2609_17027.palindromicLengthAlg_example_aba_inv`,
  `Papers.arxiv_2609_17027.palindromicLengthAlg_example_commutator`: kernel-checked `decide`
  computations in `FreeGroup (Fin 2)`.

## Source correspondence

Section 3.5 (`Noncrossing matchings and a cubic-time algorithm`, lines 589–620) of
`main_.tex`:
* Theorem 3.5 (`\label{thm:algorithm}`, lines 589–615): `palindromicLengthAlg`,
  `palindromicLengthAlg_eq`, `optimalPalindromicFactorization`,
  `isPalindrome_of_mem_optimalPalindromicFactorization`,
  `prod_optimalPalindromicFactorization`, `length_optimalPalindromicFactorization`,
  `algorithmic_palindromic_length`, `algorithmic_palindromic_length_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### 1. Algorithmic palindromic length and optimal factorization -/

section PalindromicAlgorithm

variable {X : Type*} [DecidableEq X]

/-- Step-counting free Coxeter reduction mirroring `List.coxeterReduce` with one step per input
letter. -/
def coxeterReduceWithSteps {B : Type*} [DecidableEq B] : List B → List B × ℕ
  | [] => ([], 0)
  | a :: ω =>
    let res := coxeterReduceWithSteps ω
    let red :=
      match res.1 with
      | b :: tl => if a = b then tl else a :: b :: tl
      | [] => [a]
    (red, res.2 + 1)

private lemma coxeterReduceWithSteps_fst {B : Type*} [DecidableEq B] (ω : List B) :
    (coxeterReduceWithSteps ω).1 = ω.coxeterReduce := by
  induction ω with
  | nil => simp [coxeterReduceWithSteps]
  | cons a tl ih =>
    simp only [coxeterReduceWithSteps, List.coxeterReduce_cons, ih]
    cases tl.coxeterReduce <;> rfl

private lemma coxeterReduceWithSteps_snd {B : Type*} [DecidableEq B] (ω : List B) :
    (coxeterReduceWithSteps ω).2 = ω.length := by
  induction ω with
  | nil => rfl
  | cons a tl ih => simp [coxeterReduceWithSteps, ih]

/-- Step-counting mechanical Coxeter encoding of a signed free-group word `w` with coset flag `ε`,
accounting for both the raw encoding pass and the linear-time Coxeter reduction pass. -/
def coxeterEncodeWithSteps (ε : Bool) (w : List (X × Bool)) : List (Option X) × ℕ :=
  let raw := rawCoxeterEncode ε w
  let red := coxeterReduceWithSteps raw
  (red.1, raw.length + red.2)

/-- The first component of `coxeterEncodeWithSteps ε w` equals `coxeterEncode ε w`. -/
theorem coxeterEncodeWithSteps_fst (ε : Bool) (w : List (X × Bool)) :
    (coxeterEncodeWithSteps ε w).1 = coxeterEncode ε w := by
  rw [coxeterEncodeWithSteps, coxeterReduceWithSteps_fst, coxeterEncode_def]

/-- Exact linear encoding step count `2 * (2 * w.length + if ε then 1 else 0)`. -/
theorem coxeterEncodeWithSteps_snd (ε : Bool) (w : List (X × Bool)) :
    (coxeterEncodeWithSteps ε w).2 = 2 * (2 * w.length + if ε then 1 else 0) := by
  rw [coxeterEncodeWithSteps, coxeterReduceWithSteps_snd, length_rawCoxeterEncode]
  omega

omit [DecidableEq X] in
/-- Computable step-counting reflection factorization in `PalindromicExtension X` from a
noncrossing matching `P`, using the computable simple generators `coxeterGen` directly and
counting every recursive call, conjugation map, and list concatenation step. -/
def matchingToExtensionReflectionsWithSteps :
    (v : List (Option X)) → NoncrossingMatching v → List (PalindromicExtension X) × ℕ
  | [], _ => ([], 1)
  | s :: tl, P =>
    if h0 : P.perm 0 = 0 then
      let res := matchingToExtensionReflectionsWithSteps tl (P.tailOfUnmatchedZero h0)
      (coxeterGen s :: res.1, res.2 + 1)
    else
      let resL := matchingToExtensionReflectionsWithSteps _ (P.leftOfMatchedZero h0)
      let resR := matchingToExtensionReflectionsWithSteps _ (P.rightOfMatchedZero h0)
      let conjL := resL.1.map fun q ↦ coxeterGen s * q * (coxeterGen s)⁻¹
      (conjL ++ resR.1, resL.2 + resR.2 + 2 * resL.1.length + 1)
termination_by v => v.length
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf

omit [DecidableEq X] in
private lemma matchingToExtensionReflectionsWithSteps_spec :
    ∀ n (v : List (Option X)), v.length = n → ∀ P : NoncrossingMatching v,
      (matchingToExtensionReflectionsWithSteps v P).1 =
          matchingToReflections (palindromicExtensionCoxeterSystem X) v P ∧
        (matchingToExtensionReflectionsWithSteps v P).2 ≤ (v.length + 1) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen P
    cases v with
    | nil =>
      simp [matchingToExtensionReflectionsWithSteps]
    | cons s tl =>
      rw [matchingToExtensionReflectionsWithSteps]
      by_cases h0 : P.perm 0 = 0
      · rw [dite_eq_left h0, matchingToReflections_cons_of_unmatched _ s tl P h0]
        have hrec := ih tl.length (by simp at hlen; omega) tl rfl (P.tailOfUnmatchedZero h0)
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hrec.1, palindromicExtensionCoxeterSystem_simple]
        · dsimp only
          have hle := hrec.2
          have htl_nonneg : (0 : ℤ) ≤ tl.length := Int.natCast_nonneg _
          simp only [List.length_cons]
          zify at hle ⊢
          nlinarith
      · rw [dite_eq_right h0, matchingToReflections_cons_of_matched _ s tl P h0]
        set a := (tl.take ((P.perm 0).1 - 1)).length
        set b := (tl.drop (P.perm 0).1).length
        have ha_lt : a < n := by
          have : a ≤ tl.length := by simp only [a, List.length_take]; exact Nat.min_le_right _ _
          simp at hlen; omega
        have hb_lt : b < n := by
          have : b ≤ tl.length := by simp only [b, List.length_drop]; exact Nat.sub_le _ _
          simp at hlen; omega
        have hrecL := ih a ha_lt _ rfl (P.leftOfMatchedZero h0)
        have hrecR := ih b hb_lt _ rfl (P.rightOfMatchedZero h0)
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hrecL.1, hrecR.1]
          simp only [palindromicExtensionCoxeterSystem_simple]
        · dsimp only
          have hr_pos : 0 < (P.perm 0).1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
          have hr_lt : (P.perm 0).1 < tl.length + 1 := (P.perm 0).isLt
          have ha : a = (P.perm 0).1 - 1 := by simp only [a, List.length_take]; omega
          have hb : b = tl.length - (P.perm 0).1 := by simp only [b, List.length_drop]
          have hab : a + b + 1 = tl.length := by omega
          have hlenL : (matchingToExtensionReflectionsWithSteps _
              (P.leftOfMatchedZero h0)).1.length ≤ a := by
            rw [hrecL.1, length_matchingToReflections]
            exact (P.leftOfMatchedZero h0).unmatchedCount_le
          have hleL := hrecL.2
          have hleR := hrecR.2
          have ha_nonneg : (0 : ℤ) ≤ a := Int.natCast_nonneg _
          have hb_nonneg : (0 : ℤ) ≤ b := Int.natCast_nonneg _
          simp only [List.length_cons]
          zify at hleL hleR hlenL hab ⊢
          nlinarith

/-- Computable algorithm returning the exact palindromic length `\mathrm{pl}(g)` of
`g : FreeGroup X` by encoding both coset lifts `g` and `g t` and running the bottom-up interval
DP on each reduced Coxeter representative. -/
@[expose]
def palindromicLengthAlg (g : FreeGroup X) : ℕ :=
  min (dpMinUnmatched (coxeterEncode false g.toWord))
    (dpMinUnmatched (coxeterEncode true g.toWord))

/-- Definitional unfolding of `palindromicLengthAlg`. -/
theorem palindromicLengthAlg_def (g : FreeGroup X) :
    palindromicLengthAlg g =
      min (dpMinUnmatched (coxeterEncode false g.toWord))
        (dpMinUnmatched (coxeterEncode true g.toWord)) := by rfl

private lemma minUnmatched_coxeterEncode_toWord (ε : Bool) (g : FreeGroup X) :
    minUnmatched (coxeterEncode ε g.toWord) =
      (palindromicExtensionCoxeterSystem X).reflectionLength
        (SemidirectProduct.inl g * parityInvolution ^ (if ε then 1 else 0)) := by
  rw [minUnmatched_eq_reflectionLength_wordProd (palindromicExtensionCoxeterSystem X)
    (CoxeterMatrix.isUniversal_universal (Option X)), wordProd_coxeterEncode, FreeGroup.mk_toWord]

/-- Correctness of `palindromicLengthAlg`: it computes the exact palindromic length
`palindromicLength g` for every `g : FreeGroup X`. -/
@[simp]
theorem palindromicLengthAlg_eq (g : FreeGroup X) :
    palindromicLengthAlg g = palindromicLength g := by
  rw [palindromicLengthAlg_def, dpMinUnmatched_eq_minUnmatched, dpMinUnmatched_eq_minUnmatched,
    minUnmatched_coxeterEncode_toWord false g, minUnmatched_coxeterEncode_toWord true g,
    palindromicLength_eq_min_reflectionLength]
  simp

/-- Winning coset parity `ε : Bool` (`false` for `g`, `true` for `g t`) achieving the minimum
in `palindromicLengthAlg g`. -/
def optimalCosetFlag (g : FreeGroup X) : Bool :=
  let v₀ := coxeterEncode false g.toWord
  let v₁ := coxeterEncode true g.toWord
  !(decide (dpMinUnmatched v₀ ≤ dpMinUnmatched v₁))

/-- Computable optimal palindromic factorization of `g : FreeGroup X`, recovering a list of
palindromes of length `palindromicLength g` whose product equals `g`. -/
def optimalPalindromicFactorization (g : FreeGroup X) : List (FreeGroup X) :=
  let v := coxeterEncode (optimalCosetFlag g) g.toWord
  let M := dpOptimalMatching v
  let R := (matchingToExtensionReflectionsWithSteps v M).1
  reflectionsToPalindromes R

/-- Characterization of `optimalPalindromicFactorization` in terms of `matchingToReflections`. -/
theorem optimalPalindromicFactorization_eq_matchingToReflections (g : FreeGroup X) :
    optimalPalindromicFactorization g =
      reflectionsToPalindromes
        (matchingToReflections (palindromicExtensionCoxeterSystem X)
          (coxeterEncode (optimalCosetFlag g) g.toWord)
          (dpOptimalMatching (coxeterEncode (optimalCosetFlag g) g.toWord))) := by
  dsimp only [optimalPalindromicFactorization]
  rw [(matchingToExtensionReflectionsWithSteps_spec _ _ rfl _).1]

private lemma minUnmatched_optimalCosetFlag (g : FreeGroup X) :
    minUnmatched (coxeterEncode (optimalCosetFlag g) g.toWord) = palindromicLength g := by
  rw [← palindromicLengthAlg_eq, palindromicLengthAlg_def,
    dpMinUnmatched_eq_minUnmatched, dpMinUnmatched_eq_minUnmatched]
  dsimp only [optimalCosetFlag]
  rw [dpMinUnmatched_eq_minUnmatched, dpMinUnmatched_eq_minUnmatched]
  by_cases h : minUnmatched (coxeterEncode false g.toWord) ≤
      minUnmatched (coxeterEncode true g.toWord)
  · simp [h]
  · simp [h, min_eq_right (Nat.le_of_not_ge h)]

/-- Every factor returned by `optimalPalindromicFactorization g` is a palindrome in
`FreeGroup X`. -/
theorem isPalindrome_of_mem_optimalPalindromicFactorization (g : FreeGroup X) :
    ∀ p ∈ optimalPalindromicFactorization g, IsPalindrome p := by
  rw [optimalPalindromicFactorization_eq_matchingToReflections]
  exact isPalindrome_of_mem_reflectionsToPalindromes
    (isReflection_of_mem_matchingToReflections (palindromicExtensionCoxeterSystem X) _ _)

/-- The number of factors returned by `optimalPalindromicFactorization g` equals
`palindromicLength g`. -/
@[simp]
theorem length_optimalPalindromicFactorization (g : FreeGroup X) :
    (optimalPalindromicFactorization g).length = palindromicLength g := by
  rw [optimalPalindromicFactorization_eq_matchingToReflections, length_reflectionsToPalindromes,
    length_matchingToReflections, unmatchedCount_dpOptimalMatching,
    minUnmatched_optimalCosetFlag]

/-- The product of the factors returned by `optimalPalindromicFactorization g` equals `g`. -/
@[simp]
theorem prod_optimalPalindromicFactorization (g : FreeGroup X) :
    (optimalPalindromicFactorization g).prod = g := by
  rw [optimalPalindromicFactorization_eq_matchingToReflections]
  set ε := optimalCosetFlag g
  set v := coxeterEncode ε g.toWord
  set M := dpOptimalMatching v
  set R := matchingToReflections (palindromicExtensionCoxeterSystem X) v M
  have hR_refl : ∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r :=
    isReflection_of_mem_matchingToReflections (palindromicExtensionCoxeterSystem X) v M
  have hR_len : R.length =
      (palindromicExtensionCoxeterSystem X).reflectionLength
        (SemidirectProduct.inl g * parityInvolution ^ (if ε then 1 else 0)) := by
    rw [length_matchingToReflections, unmatchedCount_dpOptimalMatching,
      minUnmatched_coxeterEncode_toWord ε g]
  have hR_mod : R.length % 2 = if ε then 1 else 0 := by
    rw [hR_len]
    cases ε with
    | false =>
      simpa using Nat.even_iff.mp (even_reflectionLength_inl g)
    | true =>
      simpa using Nat.odd_iff.mp (odd_reflectionLength_inl_mul_parityInvolution g)
  have hR_prod : R.prod = SemidirectProduct.inl g * parityInvolution ^ (R.length % 2) := by
    rw [hR_mod, prod_matchingToReflections, wordProd_coxeterEncode, FreeGroup.mk_toWord]
  exact prod_reflectionsToPalindromes_of_isReflection hR_refl hR_prod

/-- Total DP table space (number of table cells across both coset lifts `v₀` and `v₁`). -/
def palindromicAlgSpace (g : FreeGroup X) : ℕ :=
  dpTableSize (coxeterEncode false g.toWord).length +
    dpTableSize (coxeterEncode true g.toWord).length

/-- Definitional unfolding of `palindromicAlgSpace`. -/
theorem palindromicAlgSpace_def (g : FreeGroup X) :
    palindromicAlgSpace g =
      dpTableSize (coxeterEncode false g.toWord).length +
        dpTableSize (coxeterEncode true g.toWord).length := by rfl

/-- Exact step count for computing `palindromicLengthAlg g`: Coxeter encoding and free reduction
of both coset lifts `g` and `g t` plus both bottom-up interval DP executions. -/
def palindromicLengthAlgSteps (g : FreeGroup X) : ℕ :=
  let enc₀ := coxeterEncodeWithSteps false g.toWord
  let enc₁ := coxeterEncodeWithSteps true g.toWord
  enc₀.2 + enc₁.2 + dpStepCount enc₀.1 + dpStepCount enc₁.1

/-- Exact step count for computing `optimalPalindromicFactorization g`: encoding and DP on both
coset lifts, top-down DP traceback, recursive reflection reconstruction, and palindrome-list
conversion. -/
def optimalPalindromicFactorizationSteps (g : FreeGroup X) : ℕ :=
  let v := coxeterEncode (optimalCosetFlag g) g.toWord
  let M := dpOptimalMatching v
  let reflRes := matchingToExtensionReflectionsWithSteps v M
  palindromicLengthAlgSteps g + dpTracebackStepCount v + reflRes.2 + reflRes.1.length

/-- Quadratic space upper bound: `palindromicAlgSpace g ≤ 8 * (g.toWord.length + 1)^2`. -/
theorem palindromicAlgSpace_le (g : FreeGroup X) :
    palindromicAlgSpace g ≤ 8 * (g.toWord.length + 1) ^ 2 := by
  have h0 : (coxeterEncode false g.toWord).length ≤ 2 * g.toWord.length := by
    simpa using length_coxeterEncode_le false g.toWord
  have h1 : (coxeterEncode true g.toWord).length ≤ 2 * g.toWord.length + 1 :=
    length_coxeterEncode_le_succ true g.toWord
  rw [palindromicAlgSpace_def, dpTableSize_def, dpTableSize_def]
  zify at h0 h1 ⊢
  nlinarith

/-- Cubic time upper bound for computing `palindromicLengthAlg g`:
`palindromicLengthAlgSteps g ≤ 17 * (g.toWord.length + 1)^3`. -/
theorem palindromicLengthAlgSteps_le (g : FreeGroup X) :
    palindromicLengthAlgSteps g ≤ 17 * (g.toWord.length + 1) ^ 3 := by
  rw [palindromicLengthAlgSteps, coxeterEncodeWithSteps_fst, coxeterEncodeWithSteps_fst,
    coxeterEncodeWithSteps_snd, coxeterEncodeWithSteps_snd]
  have h0 : (coxeterEncode false g.toWord).length ≤ 2 * g.toWord.length := by
    simpa using length_coxeterEncode_le false g.toWord
  have h1 : (coxeterEncode true g.toWord).length ≤ 2 * g.toWord.length + 1 :=
    length_coxeterEncode_le_succ true g.toWord
  have hd0 := dpStepCount_le (coxeterEncode false g.toWord)
  have hd1 := dpStepCount_le (coxeterEncode true g.toWord)
  set n := g.toWord.length
  set a := (coxeterEncode false g.toWord).length
  set b := (coxeterEncode true g.toWord).length
  have ha3 : (a + 1) ^ 3 ≤ (2 * n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hb3 : (b + 1) ^ 3 ≤ (2 * n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hsum : (2 * n + 1) ^ 3 + (2 * n + 2) ^ 3 + (8 * n + 2) ≤ 17 * (n + 1) ^ 3 := by
    zify
    nlinarith [sq_nonneg (n : ℤ)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- Cubic time upper bound for computing `optimalPalindromicFactorization g`:
`optimalPalindromicFactorizationSteps g ≤ 18 * (g.toWord.length + 1)^3`. -/
theorem optimalPalindromicFactorizationSteps_le (g : FreeGroup X) :
    optimalPalindromicFactorizationSteps g ≤ 18 * (g.toWord.length + 1) ^ 3 := by
  rw [optimalPalindromicFactorizationSteps]
  set v := coxeterEncode (optimalCosetFlag g) g.toWord
  set M := dpOptimalMatching v
  have hv : v.length ≤ 2 * g.toWord.length + 1 :=
    length_coxeterEncode_le_succ (optimalCosetFlag g) g.toWord
  have htb := dpTracebackStepCount_le v
  have hrefl := matchingToExtensionReflectionsWithSteps_spec v.length v rfl M
  have hlenR : (matchingToExtensionReflectionsWithSteps v M).1.length ≤ v.length := by
    rw [hrefl.1, length_matchingToReflections]
    exact M.unmatchedCount_le
  set n := g.toWord.length
  have hv2 : (v.length + 1) ^ 2 ≤ (2 * n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hdp_sharp : palindromicLengthAlgSteps g ≤
      (2 * n + 1) ^ 3 + (2 * n + 2) ^ 3 + (8 * n + 2) := by
    rw [palindromicLengthAlgSteps, coxeterEncodeWithSteps_fst, coxeterEncodeWithSteps_fst,
      coxeterEncodeWithSteps_snd, coxeterEncodeWithSteps_snd]
    have h0 : (coxeterEncode false g.toWord).length ≤ 2 * n := by
      simpa [n] using length_coxeterEncode_le false g.toWord
    have h1 : (coxeterEncode true g.toWord).length ≤ 2 * n + 1 :=
      length_coxeterEncode_le_succ true g.toWord
    have hd0 := dpStepCount_le (coxeterEncode false g.toWord)
    have hd1 := dpStepCount_le (coxeterEncode true g.toWord)
    have ha3 : ((coxeterEncode false g.toWord).length + 1) ^ 3 ≤ (2 * n + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    have hb3 : ((coxeterEncode true g.toWord).length + 1) ^ 3 ≤ (2 * n + 2) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  have htot : (2 * n + 1) ^ 3 + (2 * n + 2) ^ 3 + (8 * n + 2) +
      (2 * n + 2) + (2 * n + 2) ^ 2 + (2 * n + 1) ≤ 18 * (n + 1) ^ 3 := by
    zify
    nlinarith [sq_nonneg (n : ℤ)]
  have hrefl_le : (matchingToExtensionReflectionsWithSteps v M).2 ≤ (2 * n + 2) ^ 2 :=
    hrefl.2.trans hv2
  omega

/-- Algorithmic palindromic length and optimal factorization: for any element `g : FreeGroup X`
with reduced word of length `n = g.toWord.length`, both `palindromicLength g` and an optimal
palindromic factorization of `g` are computed in at most `18 * (n + 1)^3` steps and
`8 * (n + 1)^2` table cells. -/
theorem algorithmic_palindromic_length (g : FreeGroup X) :
    palindromicLengthAlg g = palindromicLength g ∧
      (∀ p ∈ optimalPalindromicFactorization g, IsPalindrome p) ∧
      (optimalPalindromicFactorization g).prod = g ∧
      (optimalPalindromicFactorization g).length = palindromicLength g ∧
      optimalPalindromicFactorizationSteps g ≤ 18 * (g.toWord.length + 1) ^ 3 ∧
      palindromicAlgSpace g ≤ 8 * (g.toWord.length + 1) ^ 2 :=
  ⟨palindromicLengthAlg_eq g,
    isPalindrome_of_mem_optimalPalindromicFactorization g,
    prod_optimalPalindromicFactorization g,
    length_optimalPalindromicFactorization g,
    optimalPalindromicFactorizationSteps_le g,
    palindromicAlgSpace_le g⟩

/-- Asymptotic `O(n^3)` time and `O(n^2)` space complexity of the palindromic length and optimal
factorization algorithm along any family of inputs `(g n)` with reduced word length at most `n`. -/
theorem algorithmic_palindromic_length_isBigO (g : ℕ → FreeGroup X)
    (hlen : ∀ n : ℕ, (g n).toWord.length ≤ n) :
    (fun n : ℕ ↦ (optimalPalindromicFactorizationSteps (g n) : ℝ))
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) ∧
      (fun n : ℕ ↦ (palindromicAlgSpace (g n) : ℝ))
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨144, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
    have hstep : optimalPalindromicFactorizationSteps (g n) ≤ 18 * (n + 1) ^ 3 :=
      (optimalPalindromicFactorizationSteps_le (g n)).trans
        (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen n) 1) 3))
    have hcast : (optimalPalindromicFactorizationSteps (g n) : ℝ) ≤ 18 * ((n : ℝ) + 1) ^ 3 := by
      exact_mod_cast hstep
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hpow : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
      have h3 : ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hle2 3
      linarith [show (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 by ring]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨32, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 2)]
    have hsp : palindromicAlgSpace (g n) ≤ 8 * (n + 1) ^ 2 :=
      (palindromicAlgSpace_le (g n)).trans
        (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen n) 1) 2))
    have hcast : (palindromicAlgSpace (g n) : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 2 := by
      exact_mod_cast hsp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have h2 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle2 2
      linarith [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring]
    linarith

end PalindromicAlgorithm

/-! ### 2. Kernel-checked executable sanity examples -/

section Examples

/-- On the palindrome word `a b⁻¹ a` in `FreeGroup (Fin 2)`, `palindromicLengthAlg` computes `1`
directly by kernel reduction. -/
theorem palindromicLengthAlg_example_aba :
    palindromicLengthAlg
        (FreeGroup.mk ([(0, true), (1, false), (0, true)] : List (Fin 2 × Bool))) = 1 := by
  decide

/-- On the non-palindrome word `a b⁻¹ a⁻¹` in `FreeGroup (Fin 2)`, `palindromicLengthAlg`
computes `2` directly by kernel reduction. -/
theorem palindromicLengthAlg_example_aba_inv :
    palindromicLengthAlg
        (FreeGroup.mk ([(0, true), (1, false), (0, false)] : List (Fin 2 × Bool))) = 2 := by
  decide

/-- On the commutator `a b a⁻¹ b⁻¹` in `FreeGroup (Fin 2)`, `palindromicLengthAlg` computes `3`
directly by kernel reduction, certifying `palindromicLength (a b a⁻¹ b⁻¹) = 3`. -/
theorem palindromicLengthAlg_example_commutator :
    palindromicLengthAlg
        (FreeGroup.mk ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool))) =
      3 := by
  decide

end Examples

end Papers.arxiv_2609_17027
