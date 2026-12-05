module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Brik's sequence: a strange
recursion", arXiv:2605.07542 (v1), https://arxiv.org/abs/2605.07542. Original paper copyright (c)
2026 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2605_07542/README.md.
-/

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.NumberTheory.Transcendental.Stammering
public import Papers.arxiv_2605_07542.Density
public import Papers.arxiv_2605_07542.Factors

/-!
# Non-Morphicity, Stammering Factorization, and Transcendence of Brik's Density

This module formalizes Corollary 9 (end of Section 2) and Section 4 ("More about the density
$\alpha$") of Jeffrey Shallit, *Brik's sequence: a strange recursion* (`arXiv:2605.07542v1`).

Combining the Fibonacci factor complexity `p_b(n) = F_{n+2}`
(`InfiniteWord.oneSidedComplexity_brikWord`) with the Ehrenfeucht–Lee–Rozenberg quadratic subword
complexity bound for morphic words (`InfiniteWord.IsMorphic.exists_oneSidedComplexity_le_mul_sq`),
we prove that Brik's infinite binary word `InfiniteWord.brikWord` (as well as its shifted OEIS
`A334820` tail `n ↦ brikWord (n + 1)`) is neither morphic, pure morphic, nor `k`-automatic for any
`k ≥ 2`.

To establish transcendence of the limiting `1`-density `α = InfiniteWord.brikDensity`, we verify the
stammering prefix factorization of `brikWord`: setting `u_n = List.infPrefix brikWord n`
(`InfiniteWord.brikStammerPrefix`) and `v_n = brikSuffix n` (`InfiniteWord.brikStammerRepeat`), each
block `n ≥ 1` satisfies `B_n = u_n ++ v_n` and `B_{n+1} = u_n ++ v_n.fractionalPower 2`, with
`|u_n| / |v_n| = n / (2^(n - 1) + 1) ≤ 1` and strictly increasing `|v_n|` on `[1, ∞)`. Applying the
Adamczewski–Bugeaud stammering criterion
(`Real.exists_rat_or_transcendental_tsum_one_le_of_stammering`, proved under standard Lean axioms
from the $S$-adic Schmidt Subspace Theorem) shows that the dyadic series
`β = InfiniteWord.brikDyadicReal` is either rational or transcendental over `ℚ`. Since rationality
of `β` would force `brikWord` to have bounded factor complexity, `β` is irrational and hence
transcendental over `ℚ`, from which `α = 2 - 2 * β` is transcendental (and irrational).

## Main declarations

- `InfiniteWord.not_isMorphic_brikWord`, `InfiniteWord.not_isPureMorphic_brikWord`,
  `InfiniteWord.not_isMorphic_brikWord_succ`, `InfiniteWord.not_isAutomatic_brikWord`:
  `brikWord` (and its `1`-shifted tail `n ↦ brikWord (n + 1)`) is neither morphic, pure morphic,
  nor `k`-automatic (`k ≥ 2`).
- `InfiniteWord.brikStammerPrefix`, `InfiniteWord.brikStammerRepeat`,
  `InfiniteWord.brikBlock_eq_stammer_append`,
  `InfiniteWord.brikBlock_succ_eq_stammer_fractionalPower_two`,
  `InfiniteWord.brikStammer_isPrefix_infPrefix`,
  `InfiniteWord.length_brikStammerPrefix_div_le`,
  `InfiniteWord.strictMonoOn_length_brikStammerRepeat`,
  `InfiniteWord.tendsto_length_brikStammerRepeat_atTop`:
  explicit stammering factorization `B_{n+1} = u_n v_n^2` of `brikWord` and verification of the
  prefix, bounded-ratio, and strict-growth hypotheses.
- `InfiniteWord.irrational_brikDyadicReal`, `InfiniteWord.transcendental_brikDyadicReal`,
  `InfiniteWord.transcendental_brikDensity`, `InfiniteWord.irrational_brikDensity`:
  irrationality and transcendence over `ℚ` of `β = brikDyadicReal` and `α = brikDensity`.

## Source correspondence

Corresponds to `brik.tex` (`arXiv:2605.07542v1`):
- Section 1 (`lines 101–102`, OEIS `A334820` shifted sequence `n ↦ brikWord (n + 1)`):
  `InfiniteWord.not_isMorphic_brikWord_succ`.
- Section 2, Corollary 9 (`lines 257–269`):
  `InfiniteWord.not_isMorphic_brikWord`, `InfiniteWord.not_isPureMorphic_brikWord`,
  `InfiniteWord.not_isAutomatic_brikWord`.
- Section 4 (`lines 388–429`):
  - Lemma 13 (`\label{adam}`, `lines 401–414`): re-exported at general base-$b$ / base-$2$ scope
    from `PaperLib.NumberTheory.Transcendental.Stammering` as
    `Real.exists_rat_or_transcendental_tsum_of_stammering` and
    `Real.exists_rat_or_transcendental_tsum_one_le_of_stammering`.
  - Stammering prefix and length verification for `brikWord` (`lines 416–422`):
    `InfiniteWord.brikStammerPrefix`, `InfiniteWord.brikStammerRepeat`,
    `InfiniteWord.brikBlock_eq_stammer_append`,
    `InfiniteWord.brikBlock_succ_eq_stammer_fractionalPower_two`,
    `InfiniteWord.brikStammer_isPrefix_infPrefix`,
    `InfiniteWord.length_brikStammerPrefix_div_le`,
    `InfiniteWord.strictMonoOn_length_brikStammerRepeat`,
    `InfiniteWord.tendsto_length_brikStammerRepeat_atTop`.
  - Non-rationality of `β` via unbounded factor complexity (`lines 423–427`):
    `InfiniteWord.irrational_brikDyadicReal`, `InfiniteWord.transcendental_brikDyadicReal`.
  - Theorem 12 (`lines 390–396, 427–429`):
    `InfiniteWord.transcendental_brikDensity`, `InfiniteWord.irrational_brikDensity`.

-/

@[expose] public section

namespace Papers.arxiv_2605_07542

open InfiniteWord

/-! ### 1. Non-Morphic and Non-Automatic Nature of `brikWord` -/

section NonMorphic

/-- The infinite binary Brik word `brikWord` is not morphic (`¬ IsMorphic brikWord`), since its
Fibonacci factor complexity is not polynomially bounded. -/
theorem not_isMorphic_brikWord : ¬ IsMorphic brikWord :=
  not_isMorphic_of_not_isPolynomiallyBounded_oneSidedComplexity
    not_isPolynomiallyBounded_oneSidedComplexity_brikWord

/-- The infinite binary Brik word `brikWord` is not pure morphic (`¬ IsPureMorphic brikWord`). -/
theorem not_isPureMorphic_brikWord : ¬ IsPureMorphic brikWord :=
  fun h ↦ not_isMorphic_brikWord h.isMorphic

private lemma infSlice_brikWord_succ (i n : ℕ) :
    infSlice (fun k : ℕ ↦ brikWord (k + 1)) i n = infSlice brikWord (i + 1) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [getElem_infSlice]
    rw [show i + j + 1 = i + 1 + j by omega]

private lemma oneSidedComplexity_brikWord_succ (n : ℕ) :
    oneSidedComplexity (fun k : ℕ ↦ brikWord (k + 1)) n = oneSidedComplexity brikWord n := by
  have hlang :
      oneSidedLanguageOfLength (fun k : ℕ ↦ brikWord (k + 1)) n =
        oneSidedLanguageOfLength brikWord n := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, by rwa [← infSlice_brikWord_succ]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have hlen : u.length = n := hi ▸ length_infSlice brikWord i n
    have hmem : u ∈ oneSidedWordFactors brikWord := by
      rw [mem_oneSidedWordFactors_iff, hlen]
      exact ⟨i, hi⟩
    obtain ⟨j, hj1, hj⟩ := isRecurrentOneSided_iff.mp isRecurrentOneSided_brikWord u hmem 1
    rw [hlen] at hj
    exact ⟨j - 1, by rw [infSlice_brikWord_succ, Nat.sub_add_cancel hj1]; exact hj⟩
  rw [oneSidedComplexity_def, oneSidedComplexity_def, hlang]

/-- The `1`-shifted Brik sequence `fun n : ℕ ↦ brikWord (n + 1)` (missing the initial `1` term,
corresponding to OEIS `A334820`) is not morphic. -/
theorem not_isMorphic_brikWord_succ : ¬ IsMorphic (fun n : ℕ ↦ brikWord (n + 1)) := by
  apply not_isMorphic_of_not_isPolynomiallyBounded_oneSidedComplexity
  rw [funext oneSidedComplexity_brikWord_succ]
  exact not_isPolynomiallyBounded_oneSidedComplexity_brikWord

/-- For every integer base `k ≥ 2`, `brikWord` is not `k`-automatic. -/
theorem not_isAutomatic_brikWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ TauCeti.IsAutomatic k brikWord :=
  fun hw ↦ not_isMorphic_brikWord (IsMorphic.of_isAutomatic hk hw)

end NonMorphic

/-! ### 2. Stammering Prefix Factorization of `brikWord` -/

section StammeringFactorization

/-- The `n`-th stammering prefix `u_n = List.infPrefix brikWord n` of length `n` of `brikWord`. -/
def brikStammerPrefix (n : ℕ) : List (Fin 2) := List.infPrefix brikWord n

/-- Definitional unfolding of `brikStammerPrefix`. -/
theorem brikStammerPrefix_def (n : ℕ) : brikStammerPrefix n = List.infPrefix brikWord n := rfl

@[simp, grind =]
theorem length_brikStammerPrefix (n : ℕ) : (brikStammerPrefix n).length = n := by
  rw [brikStammerPrefix_def, List.length_infPrefix]

/-- The `n`-th stammering repeat block `v_n = brikSuffix n` obtained by removing the first `n`
symbols from `brikBlock n`. -/
def brikStammerRepeat (n : ℕ) : List (Fin 2) := brikSuffix n

/-- Definitional unfolding of `brikStammerRepeat`. -/
theorem brikStammerRepeat_def (n : ℕ) : brikStammerRepeat n = brikSuffix n := rfl

/-- For every `n ≥ 1`, `brikStammerRepeat n` equals the contiguous slice
`infSlice brikWord n (brikLen n - n)` of `brikWord` from index `n` to `brikLen n`. -/
theorem brikStammerRepeat_eq_infSlice {n : ℕ} (hn : 1 ≤ n) :
    brikStammerRepeat n = infSlice brikWord n (brikLen n - n) := by
  rw [brikStammerRepeat_def, brikSuffix_eq_infSlice hn]

/-- For every `n ≥ 1`, `brikStammerRepeat n` has length `2 ^ (n - 1) + 1`. -/
theorem length_brikStammerRepeat {n : ℕ} (hn : 1 ≤ n) :
    (brikStammerRepeat n).length = 2 ^ (n - 1) + 1 := by
  rw [brikStammerRepeat_def, length_brikSuffix hn]

/-- For every `n ≥ 1`, the `n`-th finite Brik block factors as
`brikBlock n = brikStammerPrefix n ++ brikStammerRepeat n`. -/
theorem brikBlock_eq_stammer_append {n : ℕ} (hn : 1 ≤ n) :
    brikBlock n = brikStammerPrefix n ++ brikStammerRepeat n := by
  have htake : (brikBlock n).take n = brikStammerPrefix n := by
    rw [← infPrefix_brikWord_brikLen hn, List.infPrefix_take, Nat.min_eq_left (lt_brikLen hn).le,
      brikStammerPrefix_def]
  rw [← List.take_append_drop n (brikBlock n), htake, ← brikSuffix_def, ← brikStammerRepeat_def]

/-- For every `n ≥ 1`, the `(n + 1)`-st finite Brik block equals the stammering square
`brikStammerPrefix n ++ (brikStammerRepeat n).fractionalPower 2`. -/
theorem brikBlock_succ_eq_stammer_fractionalPower_two {n : ℕ} (hn : 1 ≤ n) :
    brikBlock (n + 1) = brikStammerPrefix n ++ (brikStammerRepeat n).fractionalPower 2 := by
  rw [brikBlock_succ_of_one_le hn, brikBlock_eq_stammer_append hn, List.fractionalPower_two,
    ← brikStammerRepeat_def, List.append_assoc]

/-- For every `n ≥ 1`, `brikStammerPrefix n ++ (brikStammerRepeat n).fractionalPower 2` is a prefix
of the length-`brikLen (n + 1)` prefix of `brikWord`. -/
theorem brikStammer_isPrefix_infPrefix {n : ℕ} (hn : 1 ≤ n) :
    brikStammerPrefix n ++ (brikStammerRepeat n).fractionalPower 2 <+:
      List.infPrefix brikWord (brikLen (n + 1)) := by
  rw [infPrefix_brikWord_brikLen (by omega : 1 ≤ n + 1),
    ← brikBlock_succ_eq_stammer_fractionalPower_two hn]

/-- For every `n ≥ 1`, the stammering prefix-to-repeat length ratio
`|brikStammerPrefix n| / |brikStammerRepeat n|` is bounded above by `1`. -/
theorem length_brikStammerPrefix_div_le {n : ℕ} (hn : 1 ≤ n) :
    ((brikStammerPrefix n).length : ℝ) / ((brikStammerRepeat n).length : ℝ) ≤ 1 := by
  rw [length_brikStammerPrefix, length_brikStammerRepeat hn]
  have hle : n ≤ 2 ^ (n - 1) + 1 := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)

/-- The repeat-block length `n ↦ (brikStammerRepeat n).length` is strictly increasing on
`Set.Ici 1`. -/
theorem strictMonoOn_length_brikStammerRepeat :
    StrictMonoOn (fun n : ℕ ↦ (brikStammerRepeat n).length) (Set.Ici 1) := by
  intro i hi j hj hij
  rw [Set.mem_Ici] at hi hj
  dsimp only
  rw [length_brikStammerRepeat hi, length_brikStammerRepeat hj]
  have hpow : 2 ^ (i - 1) < 2 ^ (j - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- The repeat-block lengths `(brikStammerRepeat n).length` tend to `+∞` as `n → ∞`. -/
theorem tendsto_length_brikStammerRepeat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (brikStammerRepeat n).length) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 b, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 b).trans hn
  have hnb : b ≤ n := (le_max_right 1 b).trans hn
  rw [length_brikStammerRepeat hn1]
  have := Nat.lt_two_pow_self (n := n - 1)
  omega

end StammeringFactorization

/-! ### 3. Irrationality and Transcendence of `brikDyadicReal` and `brikDensity` -/

section Transcendence

private lemma lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    omega

/-- The dyadic real `brikDyadicReal = ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)` is irrational,
since rationality would force `oneSidedComplexity brikWord` to be bounded whereas
`oneSidedComplexity brikWord n = Nat.fib (n + 2)`. -/
theorem irrational_brikDyadicReal : Irrational brikDyadicReal := by
  rintro ⟨q, hq⟩
  have htsum : (∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = (q : ℝ) := by
    rw [← brikDyadicReal_def]
    exact hq.symm
  obtain ⟨B, hB⟩ := exists_oneSidedComplexity_le_of_tsum_div_pow_eq_rat (by decide : 2 ≤ 2) htsum
  have hle : Nat.fib (B + 2) ≤ B := by simpa [oneSidedComplexity_brikWord] using hB B
  exact (lt_fib_add_two B).not_ge hle

/-- The dyadic real `brikDyadicReal = ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)` is
transcendental over `ℚ`. -/
theorem transcendental_brikDyadicReal : Transcendental ℚ brikDyadicReal := by
  let f : Fin 2 → ℤ := fun d ↦ (d : ℕ)
  let a : ℕ → ℤ := fun i ↦ f (brikWord (i - 1))
  let u : ℕ → List ℤ := fun n ↦ (brikStammerPrefix n).map f
  let v : ℕ → List ℤ := fun n ↦ (brikStammerRepeat n).map f
  have hdich := Real.exists_rat_or_transcendental_tsum_one_le_of_stammering (b := 2) (by decide)
    (a := a) ⟨1, fun i _ ↦ by
      simp only [a, f, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
      have hlt := (brikWord (i - 1)).isLt
      omega⟩
    (t := 2) (by norm_num) (u := u) (v := v)
    (fun n hn ↦ by
      have hlen :
          (u n).length + ((v n).fractionalPower 2).length = brikLen (n + 1) := by
        have h := congrArg List.length (brikBlock_succ_eq_stammer_fractionalPower_two hn)
        simpa [u, v, length_brikBlock] using h.symm
      have hofFn :
          List.ofFn (fun k : Fin ((u n).length + ((v n).fractionalPower 2).length) ↦ a (k + 1)) =
            (List.infPrefix brikWord (brikLen (n + 1))).map f := by
        rw [hlen, List.infPrefix_eq_ofFn]
        exact List.ext_getElem (by simp) fun k _ _ ↦ by simp [a]
      rw [hofFn, List.fractionalPower_map, ← List.map_append]
      exact (brikStammer_isPrefix_infPrefix hn).map f)
    ⟨1, fun n hn ↦ by simpa [u, v] using length_brikStammerPrefix_div_le hn⟩
    (by simpa [v] using strictMonoOn_length_brikStammerRepeat)
  have htsum_eq : (∑' k : ℕ, (a (k + 1) : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1)) = brikDyadicReal := by
    rw [brikDyadicReal_def]
    refine tsum_congr fun k ↦ ?_
    simp [a, f]
  rw [htsum_eq] at hdich
  exact hdich.resolve_left fun ⟨q, hq⟩ ↦ irrational_brikDyadicReal ⟨q, hq.symm⟩

/-- The limiting density `brikDensity` of `1`'s in `brikWord` is transcendental over `ℚ`. -/
theorem transcendental_brikDensity : Transcendental ℚ brikDensity := by
  intro halg
  have hint : IsIntegral ℚ ((1 / 2 : ℚ) • ((2 : ℝ) - brikDensity)) :=
    ((isAlgebraic_natCast 2).isIntegral.sub halg.isIntegral).smul (1 / 2 : ℚ)
  have heq : (1 / 2 : ℚ) • ((2 : ℝ) - brikDensity) = brikDyadicReal := by
    rw [Rat.smul_def, brikDensity_def]
    push_cast
    ring
  exact transcendental_brikDyadicReal (heq ▸ hint.isAlgebraic)

/-- The limiting density `brikDensity` of `1`'s in `brikWord` is irrational. -/
theorem irrational_brikDensity : Irrational brikDensity :=
  transcendental_brikDensity.irrational

end Transcendence

end Papers.arxiv_2605_07542
