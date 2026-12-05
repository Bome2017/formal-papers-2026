module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianFrequencies

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.SturmianRenorm
import Papers.arxiv_2603_07816.Tijdeman

/-!
# Irrationality Degree Gap Between Tijdeman's Bound and the Andrieu–Cassaigne Bound

This module formalizes Exercise `exo:delta_neq_Delta` (Chapter 2, Section 7, lines 1443–1457) of
Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an introduction to
Combinatorics on Words* (`arXiv:2603.07816`) under standard Lean axioms.

We construct the binary word `gapBinaryWord : ℕ → Fin 2` via finite blocks `gapBlock n` (`u₀ = 1`,
`u₁ = 10`, `u₂ = 1011`, `u₃ = 101100`, `u₄ = 101100 1^{18}`, ...), determine its exact
subsequential frequency limit set `F_w = {(t, 1 - t) | t ∈ [0, 1 / 2]}`, and prove `δ_w = 1` and
`Δ_w = 2`. Replacing each `1` in `gapBinaryWord` successively by the letters of `fiboWord` yields a
ternary word `gapTernaryWord : ℕ → Fin 3` with
`F_{w'} = {(t, (1 - t)f₁, (1 - t)f₂) | t ∈ [0, 1 / 2]}`, `δ_{w'} = 2`, and `Δ_{w'} = 3`, showing
that Tijdeman's theorem only gives `p_{w'}(n) ≥ n + 2` while the Andrieu–Cassaigne theorem
guarantees `p_{w'}(n) ≥ 2n + 1` for all `n ≥ 1`.

## Main declarations

* Binary construction and prefixes: `gapBlock`, `gapBlock_zero`, `gapBlock_one`, `gapBlock_two`,
  `gapBlock_three`, `gapBlock_four`, `gapBinaryWord`, `prefixWord_gapBinaryWord`,
  `isDAry_gapBinaryWord`.
* Binary irrationality gap (`exo:delta_neq_Delta` (1)–(2)): `not_hasLetterFreqs_gapBinaryWord`,
  `mem_subseqFreqLimitSet_gapBinaryWord_zero_one`,
  `mem_subseqFreqLimitSet_gapBinaryWord_half_half`, `subseqFreqLimitSet_gapBinaryWord`,
  `minIrratDegree_gapBinaryWord`, `maxIrratDegree_gapBinaryWord`.
* Ternary Fibonacci substitution word and gap (`exo:delta_neq_Delta` (3)): `gapTernaryWord`,
  `isDAry_gapTernaryWord`, `subseqFreqLimitSet_gapTernaryWord`, `minIrratDegree_gapTernaryWord`,
  `maxIrratDegree_gapTernaryWord`, `tijdeman_original_bound_gapTernaryWord`,
  `andrieu_cassaigne_bound_gapTernaryWord`, `tijdeman_vs_andrieu_cassaigne_gapTernaryWord`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` lines 1443–1457
(`arXiv:2603.07816`):
* Ch. 2 §7, Exercise `exo:delta_neq_Delta` (1)–(2) (L1443–1447): `gapBlock`, `gapBinaryWord`,
  `not_hasLetterFreqs_gapBinaryWord`, `subseqFreqLimitSet_gapBinaryWord`,
  `minIrratDegree_gapBinaryWord`, `maxIrratDegree_gapBinaryWord`.
* Ch. 2 §7, Exercise `exo:delta_neq_Delta` (3) (L1450–1457): `gapTernaryWord`,
  `isDAry_gapTernaryWord`, `subseqFreqLimitSet_gapTernaryWord`, `minIrratDegree_gapTernaryWord`,
  `maxIrratDegree_gapTernaryWord`, `tijdeman_original_bound_gapTernaryWord`,
  `andrieu_cassaigne_bound_gapTernaryWord`, `tijdeman_vs_andrieu_cassaigne_gapTernaryWord`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Binary Gap Word Construction and Prefixes -/

section BinaryConstruction

/-- Inductive sequence of finite prefixes `u_n` (`0` = letter `0`, `1` = letter `1`):
`u_0 = [1]`; for even `n`, append `(#1(u_n) - #0(u_n))` copies of `0`; for odd `n`, append
`n * |u_n|` copies of `1`. -/
def gapBlock : ℕ → List (Fin 2)
  | 0 => [1]
  | n + 1 =>
    let u := gapBlock n
    if n % 2 = 0 then u ++ List.replicate (u.count 1 - u.count 0) 0
    else u ++ List.replicate (n * u.length) 1

/-- Definitional expansion of `gapBlock` at `0`. -/
@[simp] theorem gapBlock_zero : gapBlock 0 = [1] := by rfl

/-- Definitional expansion of `gapBlock` at `n + 1`. -/
theorem gapBlock_succ (n : ℕ) :
    gapBlock (n + 1) =
      let u := gapBlock n
      if n % 2 = 0 then u ++ List.replicate (u.count 1 - u.count 0) 0
      else u ++ List.replicate (n * u.length) 1 := by rfl

/-- Step formula for `gapBlock (n + 1)` when `n` is even. -/
theorem gapBlock_succ_even {n : ℕ} (hn : n % 2 = 0) :
    gapBlock (n + 1) =
      gapBlock n ++ List.replicate ((gapBlock n).count 1 - (gapBlock n).count 0) 0 := by
  rw [gapBlock_succ, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Step formula for `gapBlock (n + 1)` when `n` is odd. -/
theorem gapBlock_succ_odd {n : ℕ} (hn : n % 2 = 1) :
    gapBlock (n + 1) = gapBlock n ++ List.replicate (n * (gapBlock n).length) 1 := by
  rw [gapBlock_succ, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Explicit prefix `u_1 = [1, 0]`. -/
theorem gapBlock_one : gapBlock 1 = [1, 0] := by rfl

/-- Explicit prefix `u_2 = [1, 0, 1, 1]`. -/
theorem gapBlock_two : gapBlock 2 = [1, 0, 1, 1] := by rfl

/-- Explicit prefix `u_3 = [1, 0, 1, 1, 0, 0]`. -/
theorem gapBlock_three : gapBlock 3 = [1, 0, 1, 1, 0, 0] := by rfl

/-- Explicit prefix `u_4 = [1, 0, 1, 1, 0, 0] ++ replicate 18 1`. -/
theorem gapBlock_four : gapBlock 4 = [1, 0, 1, 1, 0, 0] ++ List.replicate 18 1 := by
  rw [gapBlock_succ_odd (n := 3) (by decide), gapBlock_three]; rfl

private lemma list_count_add_fin2 (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    fin_cases a <;> simp only [List.count_cons, List.length_cons, beq_iff_eq] at ih ⊢ <;>
      simp <;> omega

private lemma gapBlock_counts_invariant :
    ∀ n : ℕ, 1 ≤ (gapBlock n).length ∧ (gapBlock n).count 0 ≤ (gapBlock n).count 1 ∧
      (n % 2 = 1 → (gapBlock n).count 0 = (gapBlock n).count 1) ∧
      (n % 2 = 0 → (gapBlock n).count 0 < (gapBlock n).count 1)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨hlen, _, hodd, heven⟩ := gapBlock_counts_invariant n
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have := heven hn; rw [gapBlock_succ_even hn]
      have h0 : (gapBlock n ++ List.replicate
          ((gapBlock n).count 1 - (gapBlock n).count 0) 0).count 0 = (gapBlock n).count 1 := by
        rw [List.count_append, List.count_replicate]; simp; omega
      have h1 : (gapBlock n ++ List.replicate
          ((gapBlock n).count 1 - (gapBlock n).count 0) 0).count 1 = (gapBlock n).count 1 := by
        rw [List.count_append, List.count_replicate]; simp
      rw [List.length_append]
      refine ⟨by omega, by omega, fun _ ↦ by omega, fun hbad ↦ by omega⟩
    · have := hodd hn; rw [gapBlock_succ_odd hn]
      have h0 : (gapBlock n ++ List.replicate (n * (gapBlock n).length) 1).count 0 =
          (gapBlock n).count 0 := by
        rw [List.count_append, List.count_replicate]; simp
      have h1 : (gapBlock n ++ List.replicate (n * (gapBlock n).length) 1).count 1 =
          (gapBlock n).count 1 + n * (gapBlock n).length := by
        rw [List.count_append, List.count_replicate]; simp
      have hpos : 0 < n * (gapBlock n).length := Nat.mul_pos (by omega) hlen
      rw [List.length_append]
      refine ⟨by omega, by omega, fun hbad ↦ by omega, fun _ ↦ by omega⟩

/-- Each `gapBlock n` is a prefix of `gapBlock (n + 1)`. -/
theorem gapBlock_prefix_succ (n : ℕ) : gapBlock n <+: gapBlock (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [gapBlock_succ_even hn]; exact List.prefix_append _ _
  · rw [gapBlock_succ_odd hn]; exact List.prefix_append _ _

/-- Prefix monotonicity of `gapBlock`. -/
theorem gapBlock_prefix {m n : ℕ} (hmn : m ≤ n) : gapBlock m <+: gapBlock n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (gapBlock_prefix_succ n)

/-- The lengths `(gapBlock n).length` are strictly increasing. -/
theorem strictMono_length_gapBlock : StrictMono (fun n ↦ (gapBlock n).length) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨hlen, _, _, heven⟩ := gapBlock_counts_invariant n
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [gapBlock_succ_even hn, List.length_append, List.length_replicate]; have := heven hn; omega
  · rw [gapBlock_succ_odd hn, List.length_append, List.length_replicate]
    have := Nat.mul_pos (show 0 < n by omega) hlen; omega

/-- For every `n`, `n + 1 ≤ (gapBlock n).length`. -/
theorem le_length_gapBlock : ∀ n : ℕ, n + 1 ≤ (gapBlock n).length
  | 0 => by decide
  | n + 1 => by
    have ih := le_length_gapBlock n
    have hlt : (gapBlock n).length < (gapBlock (n + 1)).length :=
      strictMono_length_gapBlock (Nat.lt_succ_self n)
    omega

/-- The infinite binary word `w` obtained as the limit of `gapBlock n` (`u_0 <+: u_1 <+: ...`). -/
def gapBinaryWord (k : ℕ) : Fin 2 :=
  (gapBlock k)[k]'(by have := le_length_gapBlock k; omega)

/-- Definitional expansion of `gapBinaryWord`. -/
theorem gapBinaryWord_def :
    gapBinaryWord = fun k ↦ (gapBlock k)[k]'(by have := le_length_gapBlock k; omega) := by rfl

/-- Any sufficiently long block `gapBlock n` computes `gapBinaryWord k`. -/
theorem gapBinaryWord_eq_getElem {n k : ℕ} (hk : k < (gapBlock n).length) :
    gapBinaryWord k = (gapBlock n)[k] := by
  rw [gapBinaryWord_def]
  rcases le_total n k with hle | hle
  · exact (List.IsPrefix.getElem (gapBlock_prefix hle) hk).symm
  · exact List.IsPrefix.getElem (gapBlock_prefix hle) _

/-- The prefix of `gapBinaryWord` of length `(gapBlock n).length` equals `gapBlock n`. -/
theorem prefixWord_gapBinaryWord (n : ℕ) :
    prefixWord gapBinaryWord (gapBlock n).length = gapBlock n :=
  List.ext_getElem (by rw [length_prefixWord]) fun j hj _ ↦ by
    rw [getElem_prefixWord]
    exact gapBinaryWord_eq_getElem (by rwa [length_prefixWord] at hj)

/-- `gapBinaryWord` is a `2`-ary infinite word (`p(1) = 2`). -/
theorem isDAry_gapBinaryWord : IsDAry 2 gapBinaryWord := by
  rw [isDAry_iff, ← ncard_usedLetters_eq_complexity_one]
  have huniv : usedLetters gapBinaryWord = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ mem_usedLetters_iff.mpr ?_
    fin_cases a
    · exact ⟨1, gapBinaryWord_eq_getElem (n := 1) (by decide)⟩
    · exact ⟨0, gapBinaryWord_eq_getElem (n := 1) (by decide)⟩
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end BinaryConstruction

/-! ### 2. Subsequential Limits and Irrationality Degrees of `gapBinaryWord` -/

section BinaryFrequencies

private lemma letterCountInPrefix_fin2 (w : ℕ → Fin 2) (a : Fin 2) (n : ℕ) :
    letterCountInPrefix w a n = (prefixWord w n).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixWord_succ, List.count_append, List.count_singleton]
    by_cases h : w n = a
    · rw [letterCountInPrefix_succ_of_eq h, ih]; simp [h]
    · rw [letterCountInPrefix_succ_of_ne h, ih]; simp [h]

private lemma letterCountInPrefix_add_sub_fin2 (w : ℕ → Fin 2) (n : ℕ) :
    letterCountInPrefix w 0 n + letterCountInPrefix w 1 n = n := by
  have hsum := sum_letterCountInPrefix w n; rwa [Fin.sum_univ_two] at hsum

private lemma take_append_replicate {α : Type*} (u : List α) (d N : ℕ) (a : α)
    (h1 : u.length ≤ N) (h2 : N ≤ (u ++ List.replicate d a).length) :
    (u ++ List.replicate d a).take N = u ++ List.replicate (N - u.length) a := by
  rw [List.length_append, List.length_replicate] at h2
  rw [List.take_append, List.take_of_length_le h1, List.take_replicate, Nat.min_eq_left (by omega)]

private lemma prefixWord_gapBinaryWord_le {n N : ℕ} (h : N ≤ (gapBlock n).length) :
    prefixWord gapBinaryWord N = (gapBlock n).take N := by
  have hp : prefixWord gapBinaryWord N = (prefixWord gapBinaryWord (gapBlock n).length).take N := by
    refine List.ext_getElem (by simp [length_prefixWord, h]) fun j hj _ ↦ ?_
    rw [length_prefixWord] at hj; simp only [List.getElem_take, getElem_prefixWord]
  rwa [prefixWord_gapBinaryWord] at hp

private lemma letterCountInPrefix_gapBinaryWord_odd_block (l : ℕ) :
    let m := 2 * l + 1
    (gapBlock m).length = 2 * (gapBlock m).count 0 ∧
      (gapBlock (m + 1)).length = (m + 1) * (gapBlock m).length ∧
      1 ≤ (gapBlock m).count 0 ∧
      ∀ N : ℕ, (gapBlock m).length ≤ N → N ≤ (gapBlock (m + 1)).length →
        letterCountInPrefix gapBinaryWord 0 N = (gapBlock m).count 0 := by
  intro m; have hm : m % 2 = 1 := by omega
  obtain ⟨hlen, _, hodd, _⟩ := gapBlock_counts_invariant m; have hcnt0 := hodd hm
  have hlen_eq : (gapBlock m).length = 2 * (gapBlock m).count 0 := by
    have := list_count_add_fin2 (gapBlock m); omega
  have hnext_len : (gapBlock (m + 1)).length = (m + 1) * (gapBlock m).length := by
    rw [gapBlock_succ_odd hm, List.length_append, List.length_replicate]; ring
  refine ⟨hlen_eq, hnext_len, by omega, fun N hN1 hN2 ↦ ?_⟩
  rw [letterCountInPrefix_fin2, prefixWord_gapBinaryWord_le hN2, gapBlock_succ_odd hm,
    take_append_replicate _ _ N 1 hN1 (by rw [← gapBlock_succ_odd hm]; exact hN2),
    List.count_append, List.count_replicate]; simp

private lemma two_mul_letterCountInPrefix_zero_le_gapBinaryWord (N : ℕ) :
    2 * letterCountInPrefix gapBinaryWord 0 N ≤ N := by
  by_cases hN : N = 0
  · subst hN; simp
  have hex : ∃ k : ℕ, N < (gapBlock (k + 1)).length :=
    ⟨N, by have := le_length_gapBlock (N + 1); omega⟩
  classical
  let n : ℕ := Nat.find hex
  have hN_lt : N < (gapBlock (n + 1)).length := Nat.find_spec hex
  have hN_ge : (gapBlock n).length ≤ N := by
    change (gapBlock (Nat.find hex)).length ≤ N
    cases hm : Nat.find hex with
    | zero => rw [gapBlock_zero, List.length_singleton]; omega
    | succ m => have := Nat.find_min hex (show m < Nat.find hex by rw [hm]; omega); omega
  have hpref := prefixWord_gapBinaryWord_le hN_lt.le
  have hsum := letterCountInPrefix_add_sub_fin2 gapBinaryWord N
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have htake : prefixWord gapBinaryWord N =
        gapBlock n ++ List.replicate (N - (gapBlock n).length) 0 := by
      rw [hpref, gapBlock_succ_even hn]
      exact take_append_replicate _ _ N 0 hN_ge (by rw [← gapBlock_succ_even hn]; exact hN_lt.le)
    have hc1 : letterCountInPrefix gapBinaryWord 1 N = (gapBlock n).count 1 := by
      rw [letterCountInPrefix_fin2, htake, List.count_append, List.count_replicate]; simp
    have hlen_next : (gapBlock (n + 1)).length =
        (gapBlock n).length + ((gapBlock n).count 1 - (gapBlock n).count 0) := by
      rw [gapBlock_succ_even hn, List.length_append, List.length_replicate]
    have hdiff := (gapBlock_counts_invariant n).2.2.2 hn
    have := list_count_add_fin2 (gapBlock n); omega
  · have htake : prefixWord gapBinaryWord N =
        gapBlock n ++ List.replicate (N - (gapBlock n).length) 1 := by
      rw [hpref, gapBlock_succ_odd hn]
      exact take_append_replicate _ _ N 1 hN_ge (by rw [← gapBlock_succ_odd hn]; exact hN_lt.le)
    have hc0 : letterCountInPrefix gapBinaryWord 0 N = (gapBlock n).count 0 := by
      rw [letterCountInPrefix_fin2, htake, List.count_append, List.count_replicate]; simp
    have hc1 : letterCountInPrefix gapBinaryWord 1 N =
        (gapBlock n).count 1 + (N - (gapBlock n).length) := by
      rw [letterCountInPrefix_fin2, htake, List.count_append, List.count_replicate]; simp
    have hodd := (gapBlock_counts_invariant n).2.2.1 hn; omega

private lemma exists_subseq_gapBinaryWord_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ))
        atTop (𝓝 t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · let φ : ℕ → ℕ := fun l ↦ (gapBlock (2 * l + 2)).length
    refine ⟨φ, strictMono_length_gapBlock.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega), ?_⟩
    have hval : (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ)) =
        fun l : ℕ ↦ (4 * (l : ℝ) + 4)⁻¹ := by
      funext l
      obtain ⟨hlen, hnext, hcpos, hconst⟩ := letterCountInPrefix_gapBinaryWord_odd_block l
      have hcnt : letterCountInPrefix gapBinaryWord 0 (φ l) = (gapBlock (2 * l + 1)).count 0 :=
        hconst (φ l) (strictMono_length_gapBlock (Nat.lt_succ_self (2 * l + 1))).le le_rfl
      have hcntR : (0 : ℝ) < ((gapBlock (2 * l + 1)).count 0 : ℝ) := by exact_mod_cast hcpos
      have hlenR :
          (φ l : ℝ) = ((2 * l + 2 : ℕ) : ℝ) * (2 * ((gapBlock (2 * l + 1)).count 0 : ℝ)) := by
        dsimp only [φ]; rw [hnext, hlen, show 2 * l + 1 + 1 = 2 * l + 2 by omega]; push_cast; ring
      rw [hcnt, hlenR]; field_simp [hcntR.ne']; push_cast; ring
    rw [hval]
    exact (((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds).inv_tendsto_atTop
  · let c : ℕ → ℕ := fun l ↦ (gapBlock (2 * l + 1)).count 0
    let A : ℕ → ℕ := fun l ↦ (gapBlock (2 * l + 1)).length
    let B : ℕ → ℕ := fun l ↦ (gapBlock (2 * l + 2)).length
    let φ : ℕ → ℕ := fun l ↦ min (B l) ⌊(c l : ℝ) / t⌋₊
    have hAB : ∀ l : ℕ, A l ≤ φ l ∧ φ l ≤ B l := fun l ↦ by
      obtain ⟨hlen, _, _, _⟩ := letterCountInPrefix_gapBinaryWord_odd_block l
      have hA_floor : A l ≤ ⌊(c l : ℝ) / t⌋₊ := Nat.le_floor <| by
        rw [show (A l : ℝ) = 2 * (c l : ℝ) by dsimp only [A, c]; rw [hlen]; push_cast; rfl,
          le_div_iff₀ ht_pos]
        nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) (c l)]
      exact ⟨le_min (strictMono_length_gapBlock (Nat.lt_succ_self (2 * l + 1))).le hA_floor,
        min_le_left _ _⟩
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun l ↦ by
      have := (hAB l).2; have := (hAB (l + 1)).1
      have hBA : B l < A (l + 1) :=
        strictMono_length_gapBlock (show 2 * l + 2 < 2 * (l + 1) + 1 by omega)
      omega
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (1 / (2 * t))
    have hev : ∀ᶠ l : ℕ in atTop,
        |(letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ) - t| ≤
          (1 : ℝ) / ((l + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop L₀] with l hl
      obtain ⟨hlen, hnext, _, hconst⟩ := letterCountInPrefix_gapBinaryWord_odd_block l
      have hcnt := hconst (φ l) (hAB l).1 (hAB l).2
      have hle_B : ⌊(c l : ℝ) / t⌋₊ ≤ B l := by
        rw [← Nat.cast_le (α := ℝ)]
        refine (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) ht_pos.le)).trans ?_
        have hL0R : 1 / (2 * t) < (2 * l + 2 : ℝ) :=
          lt_of_lt_of_le hL₀ (by have hll : (L₀ : ℝ) ≤ l := Nat.cast_le.mpr hl; linarith)
        have h12 : 1 ≤ (2 * l + 2 : ℝ) * (2 * t) := by
          linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mp hL0R]
        have hB_eq : (B l : ℝ) = ((2 * l + 2 : ℕ) : ℝ) * (2 * (c l : ℝ)) := by
          dsimp only [B, c]; rw [hnext, hlen, show 2 * l + 1 + 1 = 2 * l + 2 by omega]
          push_cast; ring
        rw [hB_eq, div_le_iff₀ ht_pos]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) (c l)]
      have hφ_eq : φ l = ⌊(c l : ℝ) / t⌋₊ := min_eq_right hle_B
      have hfl_le : (φ l : ℝ) * t ≤ (c l : ℝ) := (le_div_iff₀ ht_pos).mp
        (hφ_eq ▸ Nat.floor_le (div_nonneg (Nat.cast_nonneg _) ht_pos.le))
      have hlt_fl : (c l : ℝ) < ((φ l : ℝ) + 1) * t :=
        (div_lt_iff₀ ht_pos).mp (hφ_eq ▸ Nat.lt_floor_add_one _)
      have hA_ge : l + 1 ≤ φ l := by
        have := le_length_gapBlock (2 * l + 1); have := (hAB l).1; dsimp only [A] at this; omega
      have hφ_pos : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs : |(c l : ℝ) - t * (φ l : ℝ)| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith, by linarith [ht.2]⟩
      calc |(letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ) - t|
          = |((c l : ℝ) - t * (φ l : ℝ)) / (φ l : ℝ)| := by
            rw [hcnt, div_sub' hφ_pos.ne', mul_comm (φ l : ℝ) t]
        _ = |(c l : ℝ) - t * (φ l : ℝ)| / (φ l : ℝ) := by rw [abs_div, abs_of_pos hφ_pos]
        _ ≤ 1 / (φ l : ℝ) := div_le_div_of_nonneg_right habs hφ_pos.le
        _ ≤ 1 / ((l + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hA_ge)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
    filter_upwards [hev] with l hl; simpa [Real.norm_eq_abs] using hl

private lemma tendsto_gapBinaryWord_one_of_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) {t : ℝ}
    (h0 : Tendsto (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 t)) :
    Tendsto (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (1 - t)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl_le : l ≤ φ l := hφ.id_le l
  have hφ_pos : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) +
      (letterCountInPrefix gapBinaryWord 1 (φ l) : ℝ) = (φ l : ℝ) := by
    exact_mod_cast letterCountInPrefix_add_sub_fin2 gapBinaryWord (φ l)
  field_simp [hφ_pos.ne']; linarith

/-- Exact description of `F_w` for `gapBinaryWord` (`exo:delta_neq_Delta` (2)):
`F_w = {(t, 1 - t) | 0 ≤ t ≤ 1 / 2}`. -/
theorem subseqFreqLimitSet_gapBinaryWord :
    subseqFreqLimitSet gapBinaryWord =
      {f | ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), f 0 = t ∧ f 1 = 1 - t} := by
  ext f; simp only [Set.mem_ofPred_eq]; constructor
  · intro hf; obtain ⟨φ, hφ, hlim⟩ := mem_subseqFreqLimitSet_iff.mp hf
    have h0_ge : 0 ≤ f 0 := (mem_Icc_of_mem_subseqFreqLimitSet hf 0).1
    have h0_le : f 0 ≤ 1 / 2 := by
      refine le_of_tendsto (hlim 0) ?_
      filter_upwards [eventually_ge_atTop 1] with l hl
      have hl_le : l ≤ φ l := hφ.id_le l
      have hφ_pos : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hφ_pos]
      have h2 : 2 * (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) ≤ (φ l : ℝ) := by
        exact_mod_cast two_mul_letterCountInPrefix_zero_le_gapBinaryWord (φ l)
      linarith
    have hsum : f 0 + f 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_subseqFreqLimitSet hf
    exact ⟨f 0, ⟨h0_ge, h0_le⟩, rfl, by linarith⟩
  · rintro ⟨t, ht, hf0, hf1⟩
    obtain ⟨φ, hφ, hlim0⟩ := exists_subseq_gapBinaryWord_of_mem_Icc ht
    rw [mem_subseqFreqLimitSet_iff]
    refine ⟨φ, hφ, fun a ↦ ?_⟩
    fin_cases a
    · simpa [hf0] using hlim0
    · simpa [hf1] using tendsto_gapBinaryWord_one_of_zero hφ hlim0

/-- `exo:delta_neq_Delta` (1): `(0, 1) ∈ F_w` for `gapBinaryWord`. -/
theorem mem_subseqFreqLimitSet_gapBinaryWord_zero_one :
    ![(0 : ℝ), 1] ∈ subseqFreqLimitSet gapBinaryWord := by
  rw [subseqFreqLimitSet_gapBinaryWord]; exact ⟨0, ⟨le_rfl, by norm_num⟩, rfl, by norm_num⟩

/-- `exo:delta_neq_Delta` (1): `(1 / 2, 1 / 2) ∈ F_w` for `gapBinaryWord`. -/
theorem mem_subseqFreqLimitSet_gapBinaryWord_half_half :
    ![(1 / 2 : ℝ), 1 / 2] ∈ subseqFreqLimitSet gapBinaryWord := by
  rw [subseqFreqLimitSet_gapBinaryWord]; exact ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl, by norm_num⟩

/-- `exo:delta_neq_Delta` (1): `gapBinaryWord` does not admit asymptotic letter frequencies. -/
theorem not_hasLetterFreqs_gapBinaryWord : ¬ HasLetterFreqs gapBinaryWord := by
  intro hfreq
  have hsing := subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hfreq
  have h1 := mem_subseqFreqLimitSet_gapBinaryWord_zero_one
  have h2 := mem_subseqFreqLimitSet_gapBinaryWord_half_half
  rw [hsing, Set.mem_singleton_iff] at h1 h2
  have heq := congrFun (h1.trans h2.symm) 0
  norm_num at heq

/-- `exo:delta_neq_Delta` (2): minimal degree of irrationality `δ_w = 1` for `gapBinaryWord`. -/
theorem minIrratDegree_gapBinaryWord : minIrratDegree gapBinaryWord = 1 := by
  refine le_antisymm ?_ (minIrratDegree_pos gapBinaryWord)
  have hsub : Submodule.span ℚ (Set.range ![(0 : ℝ), 1]) ≤ Submodule.span ℚ {(1 : ℝ)} := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; rw [SetLike.mem_coe]
    fin_cases a
    · simp
    · exact Submodule.subset_span (Set.mem_singleton _)
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have hdim : freqIrratDim ![(0 : ℝ), 1] ≤ 1 := by
    rw [freqIrratDim_def]
    exact (Submodule.finrank_mono hsub).trans (by
      simpa using (finrank_span_le_card (R := ℚ) (s := ({(1 : ℝ)} : Set ℝ))))
  exact (minIrratDegree_le_of_mem mem_subseqFreqLimitSet_gapBinaryWord_zero_one).trans hdim

/-- `exo:delta_neq_Delta` (2): maximal degree of irrationality `Δ_w = 2` for `gapBinaryWord`. -/
theorem maxIrratDegree_gapBinaryWord : maxIrratDegree gapBinaryWord = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, -, hf_eq⟩ := exists_mem_subseqFreqLimitSet_eq_maxIrratDegree gapBinaryWord
    rw [← hf_eq]; simpa [Fintype.card_fin] using freqIrratDim_le_card f
  · let t : ℝ := √2 / 4
    have hsqrt_le : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by dsimp only [t]; linarith⟩
    have ht_irrat : Irrational t := irrational_sqrt_two.div_natCast (by norm_num : (4 : ℕ) ≠ 0)
    let f : Fin 2 → ℝ := ![t, 1 - t]
    have hf_mem : f ∈ subseqFreqLimitSet gapBinaryWord := by
      rw [subseqFreqLimitSet_gapBinaryWord]; exact ⟨t, ht_mem, rfl, rfl⟩
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      have hcomb : (c 0 : ℝ) * t + (c 1 : ℝ) * (1 - t) = 0 := by simpa [f, Rat.smul_def] using hc
      have hc_eq : c 0 = c 1 := by
        by_contra hne
        have hdiff : (c 0 : ℝ) - (c 1 : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
        apply ht_irrat; refine ⟨-c 1 / (c 0 - c 1), ?_⟩
        push_cast; rw [div_eq_iff hdiff]; linarith
      have hc1 : c 1 = 0 := by
        rw [hc_eq] at hcomb; exact Rat.cast_eq_zero.mp (by linarith : (c 1 : ℝ) = 0)
      intro a; fin_cases a <;> [exact hc_eq.trans hc1; exact hc1]
    have hdim : freqIrratDim f = 2 := by
      rw [freqIrratDim_def, finrank_span_eq_card hli, Fintype.card_fin]
    calc 2 = freqIrratDim f := hdim.symm
      _ ≤ maxIrratDegree gapBinaryWord := le_maxIrratDegree_of_mem hf_mem

end BinaryFrequencies

/-! ### 3. Ternary Fibonacci-Substituted Word and Comparison of Bounds -/

section TernaryWord

/-- The ternary word `w' : ℕ → Fin 3` obtained by keeping `0` from `gapBinaryWord` and replacing
each `m`-th occurrence of `1` (`m = letterCountInPrefix gapBinaryWord 1 k`) by `fiboWord m + 1`
(mapping Fibonacci letters `0, 1` to `1, 2 : Fin 3`). -/
noncomputable def gapTernaryWord (k : ℕ) : Fin 3 :=
  if gapBinaryWord k = 0 then 0
  else ⟨(fiboWord (letterCountInPrefix gapBinaryWord 1 k)).1 + 1, by omega⟩

/-- Definitional expansion of `gapTernaryWord`. -/
theorem gapTernaryWord_def :
    gapTernaryWord = fun k ↦
      if gapBinaryWord k = 0 then (0 : Fin 3)
      else ⟨(fiboWord (letterCountInPrefix gapBinaryWord 1 k)).1 + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `gapTernaryWord`. -/
@[simp]
theorem gapTernaryWord_apply (k : ℕ) :
    gapTernaryWord k =
      if gapBinaryWord k = 0 then 0
      else ⟨(fiboWord (letterCountInPrefix gapBinaryWord 1 k)).1 + 1, by omega⟩ := by rfl

private lemma gapBinaryWord_zero_val : gapBinaryWord 0 = 1 :=
  gapBinaryWord_eq_getElem (n := 1) (by decide)

private lemma gapBinaryWord_one_val : gapBinaryWord 1 = 0 :=
  gapBinaryWord_eq_getElem (n := 1) (by decide)

private lemma gapBinaryWord_two_val : gapBinaryWord 2 = 1 :=
  gapBinaryWord_eq_getElem (n := 2) (by decide)

private lemma letterCountInPrefix_gapTernaryWord_zero (N : ℕ) :
    letterCountInPrefix gapTernaryWord 0 N = letterCountInPrefix gapBinaryWord 0 N := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases h : gapBinaryWord N = 0
    · have ht : gapTernaryWord N = 0 := by simp [h]
      rw [letterCountInPrefix_succ_of_eq ht, letterCountInPrefix_succ_of_eq h, ih]
    · have ht : gapTernaryWord N ≠ 0 := by
        rw [gapTernaryWord_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
        exact Fin.ne_of_val_ne (by simp)
      rw [letterCountInPrefix_succ_of_ne ht, letterCountInPrefix_succ_of_ne h, ih]

private lemma letterCountInPrefix_gapTernaryWord_succ_fin2 (j : Fin 2) (N : ℕ) :
    letterCountInPrefix gapTernaryWord ⟨j.1 + 1, by omega⟩ N =
      letterCountInPrefix fiboWord j (letterCountInPrefix gapBinaryWord 1 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases h : gapBinaryWord N = 0
    · have h1 : gapBinaryWord N ≠ 1 := by simp [h]
      have ht : gapTernaryWord N ≠ ⟨j.1 + 1, by omega⟩ := by
        rw [gapTernaryWord_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]
        exact Fin.ne_of_val_ne (by simp)
      rw [letterCountInPrefix_succ_of_ne ht, letterCountInPrefix_succ_of_ne h1, ih]
    · have h1 : gapBinaryWord N = 1 := (fin2_eq_or_eq_one_sub 0 (gapBinaryWord N)).resolve_left h
      rw [letterCountInPrefix_succ_of_eq h1]
      by_cases hf : fiboWord (letterCountInPrefix gapBinaryWord 1 N) = j
      · have ht : gapTernaryWord N = ⟨j.1 + 1, by omega⟩ := by
          rw [gapTernaryWord_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
          exact Fin.ext (by dsimp only; rw [hf])
        rw [letterCountInPrefix_succ_of_eq ht, letterCountInPrefix_succ_of_eq hf, ih]
      · have ht : gapTernaryWord N ≠ ⟨j.1 + 1, by omega⟩ := by
          rw [gapTernaryWord_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
          exact Fin.ne_of_val_ne (fun heq ↦ hf (Fin.ext (by dsimp only at heq; omega)))
        rw [letterCountInPrefix_succ_of_ne ht, letterCountInPrefix_succ_of_ne hf, ih]

private lemma one_le_letterCountInPrefix_one_gapBinaryWord :
    ∀ N : ℕ, 1 ≤ N → 1 ≤ letterCountInPrefix gapBinaryWord 1 N
  | 0, h => by omega
  | 1, _ => by rw [letterCountInPrefix_succ_of_eq gapBinaryWord_zero_val, letterCountInPrefix_zero]
  | n + 2, _ => by
    have ih := one_le_letterCountInPrefix_one_gapBinaryWord (n + 1) (by omega)
    by_cases h : gapBinaryWord (n + 1) = 1
    · rw [letterCountInPrefix_succ_of_eq h]; omega
    · rw [letterCountInPrefix_succ_of_ne h]; omega

/-- `gapTernaryWord` is a `3`-ary infinite word (`p(1) = 3`). -/
theorem isDAry_gapTernaryWord : IsDAry 3 gapTernaryWord := by
  rw [isDAry_iff, ← ncard_usedLetters_eq_complexity_one]
  have h0 : gapTernaryWord 0 = 1 := by
    rw [gapTernaryWord_apply, ite_eq_right_iff.mpr fun h ↦ by
      rw [gapBinaryWord_zero_val] at h; exact absurd h (by decide)]
    exact Fin.ext (by simp [fiboWord_apply, List.fibonacciWord_zero])
  have h1 : gapTernaryWord 1 = 0 := by
    rw [gapTernaryWord_apply, ite_eq_left_iff.mpr fun h ↦ absurd gapBinaryWord_one_val h]
  have h2 : gapTernaryWord 2 = 2 := by
    have hm : letterCountInPrefix gapBinaryWord 1 2 = 1 := by
      rw [letterCountInPrefix_succ_of_ne (by rw [gapBinaryWord_one_val]; decide),
        letterCountInPrefix_succ_of_eq gapBinaryWord_zero_val, letterCountInPrefix_zero]
    rw [gapTernaryWord_apply, ite_eq_right_iff.mpr fun h ↦ by
      rw [gapBinaryWord_two_val] at h; exact absurd h (by decide)]
    exact Fin.ext (by simp [hm, fiboWord_apply, List.fibonacciWord_one])
  have huniv : usedLetters gapTernaryWord = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ mem_usedLetters_iff.mpr ?_
    fin_cases a
    · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
    · exact ⟨2, h2⟩
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma tendsto_gapTernaryWord_succ_fin2 {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℝ}
    (h1 : Tendsto (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 s)) (j : Fin 2) :
    Tendsto
      (fun l : ℕ ↦ (letterCountInPrefix gapTernaryWord ⟨j.1 + 1, by omega⟩ (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (s * letterFreq fiboWord j)) := by
  let M : ℕ → ℕ := fun l ↦ letterCountInPrefix gapBinaryWord 1 (φ l)
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun l hl ↦ by
    have hφ_ge : 2 * B ≤ φ l := hl.trans (hφ.id_le l)
    have h2 : 2 * letterCountInPrefix gapBinaryWord 0 (φ l) ≤ φ l :=
      two_mul_letterCountInPrefix_zero_le_gapBinaryWord (φ l)
    have hsum := letterCountInPrefix_add_sub_fin2 gapBinaryWord (φ l)
    dsimp only [M]; omega⟩
  have hfj : Tendsto (fun l : ℕ ↦ (letterCountInPrefix fiboWord j (M l) : ℝ) / (M l : ℝ))
      atTop (𝓝 (letterFreq fiboWord j)) :=
    (hasLetterFreq_iff.mp
      (hasLetterFreq_letterFreq (hasLetterFreqs_iff.mp hasLetterFreqs_fiboWord j))).comp hM_top
  refine (h1.mul hfj).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl_le : l ≤ φ l := hφ.id_le l
  have hM_pos : 1 ≤ M l := one_le_letterCountInPrefix_one_gapBinaryWord (φ l) (by omega)
  have hMR : (M l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [letterCountInPrefix_gapTernaryWord_succ_fin2]; dsimp only [M]
  rw [mul_comm, div_mul_div_cancel₀ hMR]

/-- `exo:delta_neq_Delta` (3): exact subsequential frequency limit set of `gapTernaryWord`:
`F_{w'} = {(t, (1 - t) f_1, (1 - t) f_2) | 0 ≤ t ≤ 1 / 2}`. -/
theorem subseqFreqLimitSet_gapTernaryWord :
    subseqFreqLimitSet gapTernaryWord =
      {f | ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        f 0 = t ∧ f 1 = (1 - t) * letterFreq fiboWord 0 ∧
          f 2 = (1 - t) * letterFreq fiboWord 1} := by
  ext f; simp only [Set.mem_ofPred_eq]; constructor
  · intro hf; obtain ⟨φ, hφ, hlim⟩ := mem_subseqFreqLimitSet_iff.mp hf
    let t : ℝ := f 0
    have hlim0 : Tendsto
        (fun l : ℕ ↦ (letterCountInPrefix gapBinaryWord 0 (φ l) : ℝ) / (φ l : ℝ))
        atTop (𝓝 t) := by
      simpa [letterCountInPrefix_gapTernaryWord_zero] using hlim 0
    have hlim1 := tendsto_gapBinaryWord_one_of_zero hφ hlim0
    have hbin_mem : ![t, 1 - t] ∈ subseqFreqLimitSet gapBinaryWord := by
      rw [mem_subseqFreqLimitSet_iff]; refine ⟨φ, hφ, fun a ↦ ?_⟩
      fin_cases a <;> [exact hlim0; exact hlim1]
    rw [subseqFreqLimitSet_gapBinaryWord] at hbin_mem
    obtain ⟨t', ht', ht0, -⟩ := hbin_mem
    have htt' : t' = t := ht0.symm; subst htt'
    exact ⟨t, ht', rfl,
      tendsto_nhds_unique (hlim 1) (tendsto_gapTernaryWord_succ_fin2 hφ hlim1 0),
      tendsto_nhds_unique (hlim 2) (tendsto_gapTernaryWord_succ_fin2 hφ hlim1 1)⟩
  · rintro ⟨t, ht, hf0, hf1, hf2⟩
    have hbin_mem : ![t, 1 - t] ∈ subseqFreqLimitSet gapBinaryWord := by
      rw [subseqFreqLimitSet_gapBinaryWord]; exact ⟨t, ht, rfl, rfl⟩
    obtain ⟨φ, hφ, hlim⟩ := mem_subseqFreqLimitSet_iff.mp hbin_mem
    rw [mem_subseqFreqLimitSet_iff]; refine ⟨φ, hφ, fun a ↦ ?_⟩
    fin_cases a
    · simpa [hf0, letterCountInPrefix_gapTernaryWord_zero] using hlim 0
    · simpa [hf1] using tendsto_gapTernaryWord_succ_fin2 hφ (hlim 1) 0
    · simpa [hf2] using tendsto_gapTernaryWord_succ_fin2 hφ (hlim 1) 1

private lemma fiboWord_letterFreq_linear_comb_eq_zero {a b : ℚ}
    (h : (a : ℝ) * letterFreq fiboWord 0 + (b : ℝ) * letterFreq fiboWord 1 = 0) :
    a = 0 ∧ b = 0 := by
  have hf1_eq : letterFreq fiboWord 1 = 1 - 1 / Real.goldenRatio :=
    hasLetterFreq_fiboWord_one.letterFreq_eq
  have hf1_pos : 0 < letterFreq fiboWord 1 := by
    rw [hf1_eq, one_sub_div Real.goldenRatio_pos.ne']
    exact div_pos (by linarith [Real.one_lt_goldenRatio]) Real.goldenRatio_pos
  have ha : a = 0 := by
    by_contra hne; apply Real.goldenRatio_irrational; refine ⟨-b / a, ?_⟩
    rw [← letterFreq_fiboWord_ratio]; push_cast
    rw [div_eq_div_iff (Rat.cast_ne_zero.mpr hne) hf1_pos.ne']; linarith
  have hb : b = 0 := by
    rw [ha, Rat.cast_zero, zero_mul, zero_add] at h
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hf1_pos.ne')
  exact ⟨ha, hb⟩

/-- `exo:delta_neq_Delta` (3): minimal degree of irrationality `δ_{w'} = 2` for `gapTernaryWord`. -/
theorem minIrratDegree_gapTernaryWord : minIrratDegree gapTernaryWord = 2 := by
  refine le_antisymm ?_ ?_
  · let g : Fin 3 → ℝ := ![(0 : ℝ), letterFreq fiboWord 0, letterFreq fiboWord 1]
    have hg_mem : g ∈ subseqFreqLimitSet gapTernaryWord := by
      rw [subseqFreqLimitSet_gapTernaryWord]
      refine ⟨0, ⟨le_rfl, by norm_num⟩, rfl, by simp [g], by simp [g]⟩
    have hsub : Submodule.span ℚ (Set.range g) ≤
        Submodule.span ℚ (Set.range (letterFreq fiboWord)) := by
      rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; rw [SetLike.mem_coe]
      fin_cases a
      · simp [g]
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (letterFreq fiboWord))) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hdim : freqIrratDim g ≤ 2 := by
      rw [freqIrratDim_def]
      exact (Submodule.finrank_mono hsub).trans (by
        rw [← freqIrratDim_def]
        simpa [Fintype.card_fin] using freqIrratDim_le_card (letterFreq fiboWord))
    exact (minIrratDegree_le_of_mem hg_mem).trans hdim
  · obtain ⟨f, hf, hf_eq⟩ := exists_mem_subseqFreqLimitSet_eq_minIrratDegree gapTernaryWord
    rw [subseqFreqLimitSet_gapTernaryWord] at hf; obtain ⟨t, ht, -, hf1, hf2⟩ := hf
    let g : Fin 2 → ℝ := ![f 1, f 2]
    have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have hli : LinearIndependent ℚ g := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      have hcomb : (1 - t) * ((c 0 : ℝ) * letterFreq fiboWord 0 +
          (c 1 : ℝ) * letterFreq fiboWord 1) = 0 := by
        have : (c 0 : ℝ) * f 1 + (c 1 : ℝ) * f 2 = 0 := by simpa [g, Rat.smul_def] using hc
        rw [hf1, hf2] at this; linarith
      obtain ⟨hc0, hc1⟩ := fiboWord_letterFreq_linear_comb_eq_zero
        ((mul_eq_zero.mp hcomb).resolve_left ht1)
      intro i; fin_cases i <;> [exact hc0; exact hc1]
    have hsub : Submodule.span ℚ (Set.range g) ≤ Submodule.span ℚ (Set.range f) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe]
      fin_cases i <;> [exact Submodule.subset_span ⟨1, rfl⟩; exact Submodule.subset_span ⟨2, rfl⟩]
    have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range f)
    have h2 : 2 ≤ freqIrratDim f := by
      rw [freqIrratDim_def, ← Fintype.card_fin 2, ← finrank_span_eq_card hli]
      exact Submodule.finrank_mono hsub
    omega

/-- `exo:delta_neq_Delta` (3): maximal degree of irrationality `Δ_{w'} = 3` for `gapTernaryWord`. -/
theorem maxIrratDegree_gapTernaryWord : maxIrratDegree gapTernaryWord = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, -, hf_eq⟩ := exists_mem_subseqFreqLimitSet_eq_maxIrratDegree gapTernaryWord
    rw [← hf_eq]; simpa [Fintype.card_fin] using freqIrratDim_le_card f
  · let f₀ : ℝ := letterFreq fiboWord 0; let f₁ : ℝ := letterFreq fiboWord 1
    let badRat : ℚ × ℚ × ℚ → ℝ := fun ⟨a, b, c⟩ ↦
      -((b : ℝ) * f₀ + (c : ℝ) * f₁) / ((a : ℝ) - ((b : ℝ) * f₀ + (c : ℝ) * f₁))
    have hunc : ¬ (Set.Icc (0 : ℝ) (1 / 2)).Countable :=
      Cardinal.Real.Icc_countable_iff.not.mpr (by norm_num)
    have hex : ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), t ∉ Set.range badRat := by
      by_contra! hsub; exact hunc ((Set.countable_range badRat).mono hsub)
    obtain ⟨t, ht, ht_not⟩ := hex
    let f : Fin 3 → ℝ := ![t, (1 - t) * f₀, (1 - t) * f₁]
    have hf_mem : f ∈ subseqFreqLimitSet gapTernaryWord := by
      rw [subseqFreqLimitSet_gapTernaryWord]; exact ⟨t, ht, rfl, rfl, rfl⟩
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
      have hcomb :
          (c 0 : ℝ) * t + (c 1 : ℝ) * ((1 - t) * f₀) + (c 2 : ℝ) * ((1 - t) * f₁) = 0 := by
        simpa [f, Rat.smul_def] using hc
      by_contra! hnz
      have hden : (c 0 : ℝ) - ((c 1 : ℝ) * f₀ + (c 2 : ℝ) * f₁) ≠ 0 := by
        intro hzero
        have hlin : (c 0 : ℝ) = (c 1 : ℝ) * f₀ + (c 2 : ℝ) * f₁ := sub_eq_zero.mp hzero
        have hsum : (c 1 : ℝ) * f₀ + (c 2 : ℝ) * f₁ = 0 := by
          have hsub : ((c 0 : ℝ) - ((c 1 : ℝ) * f₀ + (c 2 : ℝ) * f₁)) * t +
              ((c 1 : ℝ) * f₀ + (c 2 : ℝ) * f₁) = 0 := by
            calc _ = (c 0 : ℝ) * t + (c 1 : ℝ) * ((1 - t) * f₀) +
                    (c 2 : ℝ) * ((1 - t) * f₁) := by ring
              _ = 0 := hcomb
          rwa [hzero, zero_mul, zero_add] at hsub
        obtain ⟨hc1, hc2⟩ := fiboWord_letterFreq_linear_comb_eq_zero hsum
        have hc0 : c 0 = 0 := by
          rw [hc1, hc2, Rat.cast_zero, zero_mul, zero_mul, add_zero] at hlin
          exact Rat.cast_eq_zero.mp hlin
        obtain ⟨i, hi⟩ := hnz; fin_cases i <;> contradiction
      have ht_eq : t = badRat (c 0, c 1, c 2) := by
        dsimp only [badRat]; rw [eq_div_iff hden]; linarith
      exact ht_not ⟨(c 0, c 1, c 2), ht_eq.symm⟩
    have hdim : freqIrratDim f = 3 := by
      rw [freqIrratDim_def, finrank_span_eq_card hli, Fintype.card_fin]
    calc 3 = freqIrratDim f := hdim.symm
      _ ≤ maxIrratDegree gapTernaryWord := le_maxIrratDegree_of_mem hf_mem

/-- `exo:delta_neq_Delta` (3): Tijdeman's original bound (`th:Tij_optimal`) only guarantees
`p_{w'}(n) ≥ n + 2` for `n ≥ 1`. -/
theorem tijdeman_original_bound_gapTernaryWord {n : ℕ} (hn : 1 ≤ n) :
    n + 2 ≤ InfiniteWord.oneSidedComplexity gapTernaryWord n := by
  have hbd := tijdeman_original_complexity_lower_bound isDAry_gapTernaryWord hn
  rw [minIrratDegree_gapTernaryWord] at hbd; omega

/-- `exo:delta_neq_Delta` (3): the Andrieu–Cassaigne strengthened bound (`th:Tij_ameliore`)
guarantees `p_{w'}(n) ≥ 2n + 1` for `n ≥ 1`. -/
theorem andrieu_cassaigne_bound_gapTernaryWord {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 1 ≤ InfiniteWord.oneSidedComplexity gapTernaryWord n := by
  have hbd := andrieu_cassaigne_complexity_lower_bound isDAry_gapTernaryWord hn
  rw [maxIrratDegree_gapTernaryWord] at hbd; omega

/-- Exact comparison of the Tijdeman and Andrieu–Cassaigne bounds on `gapTernaryWord` for `n ≥ 1`.
-/
theorem tijdeman_vs_andrieu_cassaigne_gapTernaryWord {n : ℕ} (hn : 1 ≤ n) :
    (minIrratDegree gapTernaryWord - 1) * (n - 1) + 3 = n + 2 ∧
      (maxIrratDegree gapTernaryWord - 1) * (n - 1) + 3 = 2 * n + 1 := by
  rw [minIrratDegree_gapTernaryWord, maxIrratDegree_gapTernaryWord]; omega

end TernaryWord

end Papers.arxiv_2603_07816
