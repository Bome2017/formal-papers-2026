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

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianFrequencies
public import Papers.arxiv_2603_07816.SturmianStandard

import PaperLib.Combinatorics.Words.FibonacciWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.QuasiSturmian
import Papers.arxiv_2603_07816.RauzyFlowMatrix
import Papers.arxiv_2603_07816.SturmianRotation

/-!
# Counterexamples for Verified Source Discrepancies in `arXiv:2603.07816`

This module formalizes compiling genuine-carrier counterexamples for all verified source
discrepancies
in `Valpo_Lecture.tex` (`arXiv:2603.07816`) under standard Lean
axioms:

1. **Chapter 1 §3.4, Example `ex:def_fibo` (L618–622)**: the displayed prefix table for
   `u_n = s₁ ∘ ... ∘ sₙ(1)` (`dirComp altDirSeq n 0`) omits length `8` (`dirComp altDirSeq 4 0`),
   duplicates `u_5`, and prints the lengths `5`, `13`, `34` of `s₁ ∘ ... ∘ sₙ(2)`
   (`dirComp altDirSeq n 1` for `n = 4, 6, 8`) rather than `8`, `21`, `55`.
2. **Chapter 1 §3.5, Exercise `exo:all_rotations_are_sturmian` (L1083)**: assuming only
   `α ∈ ℝ \ ℚ` without `α ∈ (0, 1)` makes `wRotation y α` constant for `α = √2 > 1` and
   `α = -1 / √2 < 0`, refuting both Sturmianness and injectivity on `[0, 1)`.
3. **Chapter 2 §2, Minimal non-eventually-periodic `d`-ary complexity (L1196)**: the printed
   formula `p_w(n) = n - d - 1` is a sign typo for `p_w(n) = n + d - 1`; for `d ≥ 2`, every
   `d`-ary word violates `p_w(1) = 1 - d - 1`, and every non-eventually-periodic `d`-ary word
   satisfies `n - d - 1 < p_w(n)` for all `n ≥ 1`.
4. **Chapter 3 §3, Theorem of Andrieu and Cassaigne (`sect:comparison_proof_tijdeman`, L1825)**:
   the final claim `(f_v)_{v ∈ L_{n+1}(w)} ∈ ker_K(M)` for `K ∈ {ℚ, ℝ}` fails for `K = ℚ` on
   `fiboWord` at `n = 0` (`m + 1 = 1`), where `f [0] = 1 / φ` is irrational.

## Main declarations

* `erratum_ex_def_fibo_dirComp_four`, `erratum_ex_def_fibo_printed_words`
* `erratum_all_rotations_sqrt_two`, `erratum_all_rotations_neg_inv_sqrt_two`,
  `erratum_all_rotations_not_inj_on_Ico`, `erratum_all_rotations_repaired_inv_sqrt_two`
* `erratum_dary_minimal_complexity_sign_typo`, `erratum_dary_minimal_complexity_witness_ne`
* `irrational_inv_goldenRatio`, `mem_oneSidedLanguageOfLength_fiboWord_zero`,
  `mem_oneSidedLanguageOfLength_fiboWord_one`, `erratum_flowMatrix_rat_kernel_fiboWord`,
  `erratum_flowMatrix_rat_kernel_fiboWord_not_mem_ker_rat`

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
lines 618–622, 1083, 1196, and 1825.
-/

public section

open InfiniteWord Set

namespace Papers.arxiv_2603_07816

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma oneSidedComplexity_const {α : Type*} (a : α) (n : ℕ) :
    InfiniteWord.oneSidedComplexity (fun _ : ℕ ↦ a) n = 1 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hslice : ∀ i : ℕ, InfiniteWord.infSlice (fun _ : ℕ ↦ a) i n = List.replicate n a :=
    fun i ↦ List.ext_getElem (by simp) fun j hj _ ↦ by
      rw [InfiniteWord.length_infSlice] at hj
      simp [InfiniteWord.getElem_infSlice, List.getElem_replicate]
  have hlang :
      InfiniteWord.oneSidedLanguageOfLength (fun _ : ℕ ↦ a) n = {List.replicate n a} := by
    ext u
    simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, hslice, exists_const,
      Set.mem_singleton_iff, eq_comm]
  rw [hlang, Set.ncard_singleton]

/-! ### 1. Erratum at L618–622 (`ex:def_fibo` Prefix Table) -/

section ExDefFiboErratum

private lemma dirComp_altDirSeq_even_step {n : ℕ} (hn : n % 2 = 0) :
    dirComp altDirSeq (n + 1) 0 = dirComp altDirSeq n 0 ∧
      dirComp altDirSeq (n + 1) 1 = dirComp altDirSeq n 0 ++ dirComp altDirSeq n 1 :=
  dirComp_succ_of_eq_zero (by simp [altDirSeq_apply, hn])

private lemma dirComp_altDirSeq_odd_step {n : ℕ} (hn : n % 2 = 1) :
    dirComp altDirSeq (n + 1) 0 = dirComp altDirSeq n 1 ++ dirComp altDirSeq n 0 ∧
      dirComp altDirSeq (n + 1) 1 = dirComp altDirSeq n 1 :=
  dirComp_succ_of_eq_one (by simp [altDirSeq_apply, hn])

private lemma dirComp_altDirSeq_table :
    dirComp altDirSeq 4 0 = [0, 1, 0, 0, 1, 0, 1, 0] ∧
      dirComp altDirSeq 4 1 = [0, 1, 0, 0, 1] ∧
      dirComp altDirSeq 6 1 = [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] ∧
      (dirComp altDirSeq 6 0).length = 21 ∧
      dirComp altDirSeq 8 1 =
        [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0,
          0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] ∧
      (dirComp altDirSeq 8 0).length = 55 := by
  have h00 : dirComp altDirSeq 0 0 = [0] := dirComp_zero altDirSeq 0
  have h01 : dirComp altDirSeq 0 1 = [1] := dirComp_zero altDirSeq 1
  obtain ⟨h10, h11⟩ := dirComp_altDirSeq_even_step (n := 0) (by decide)
  simp only [h00, h01, List.cons_append, List.nil_append] at h10 h11
  obtain ⟨h20, h21⟩ := dirComp_altDirSeq_odd_step (n := 1) (by decide)
  simp only [h10, h11, List.cons_append, List.nil_append] at h20 h21
  obtain ⟨h30, h31⟩ := dirComp_altDirSeq_even_step (n := 2) (by decide)
  simp only [h20, h21, List.cons_append, List.nil_append] at h30 h31
  obtain ⟨h40, h41⟩ := dirComp_altDirSeq_odd_step (n := 3) (by decide)
  simp only [h30, h31, List.cons_append, List.nil_append] at h40 h41
  obtain ⟨h50, h51⟩ := dirComp_altDirSeq_even_step (n := 4) (by decide)
  simp only [h40, h41, List.cons_append, List.nil_append] at h50 h51
  obtain ⟨h60, h61⟩ := dirComp_altDirSeq_odd_step (n := 5) (by decide)
  simp only [h50, h51, List.cons_append, List.nil_append] at h60 h61
  obtain ⟨h70, h71⟩ := dirComp_altDirSeq_even_step (n := 6) (by decide)
  simp only [h60, h61, List.cons_append, List.nil_append] at h70 h71
  obtain ⟨h80, h81⟩ := dirComp_altDirSeq_odd_step (n := 7) (by decide)
  simp only [h70, h71, List.cons_append, List.nil_append] at h80 h81
  refine ⟨h40, h41, h61, ?_, h81, ?_⟩
  · rw [h60]; decide
  · rw [h80]; decide

/-- Erratum (`Valpo_Lecture.tex` L618–622, `ex:def_fibo`): applying the alternating Fibonacci
directive sequence `altDirSeq` to letter `0` (`1` in the paper) gives `dirComp altDirSeq 4 0`
of length `8` rather than `[0, 1, 0, 0, 1]` of length `5`, and gives lengths `21`, `55` at steps
`6`, `8` rather than `13`, `34`. The printed words of lengths `5`, `13`, `34` are instead
`dirComp altDirSeq 4 1`, `dirComp altDirSeq 6 1`, and `dirComp altDirSeq 8 1`. -/
theorem erratum_ex_def_fibo_dirComp_four :
    dirComp altDirSeq 4 0 = [0, 1, 0, 0, 1, 0, 1, 0] ∧
      (dirComp altDirSeq 4 0).length = 8 ∧
      dirComp altDirSeq 4 0 ≠ [0, 1, 0, 0, 1] ∧
      (dirComp altDirSeq 6 0).length = 21 ∧
      (dirComp altDirSeq 6 0).length ≠ 13 ∧
      (dirComp altDirSeq 8 0).length = 55 ∧
      (dirComp altDirSeq 8 0).length ≠ 34 ∧
      dirComp altDirSeq 4 1 = [0, 1, 0, 0, 1] ∧
      (dirComp altDirSeq 4 1).length = 5 ∧
      (dirComp altDirSeq 6 1).length = 13 ∧
      (dirComp altDirSeq 8 1).length = 34 := by
  obtain ⟨h40, h41, h61, h60l, h81, h80l⟩ := dirComp_altDirSeq_table
  refine ⟨h40, by rw [h40]; decide, by rw [h40]; decide, h60l, by omega, h80l, by omega,
    h41, by rw [h41]; decide, by rw [h61]; decide, by rw [h81]; decide⟩

/-- Explicit match between the later words printed in `ex:def_fibo` (L621–622) and
`dirComp altDirSeq 6 1`, `dirComp altDirSeq 8 1`. -/
theorem erratum_ex_def_fibo_printed_words :
    dirComp altDirSeq 6 1 = [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] ∧
      dirComp altDirSeq 8 1 =
        [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0,
          0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  ⟨dirComp_altDirSeq_table.2.2.1, dirComp_altDirSeq_table.2.2.2.2.1⟩

end ExDefFiboErratum

/-! ### 2. Erratum at L1083 (`exo:all_rotations_are_sturmian`, Missing `α ∈ (0, 1)`) -/

section RotationRangeErratum

/-- Erratum (`Valpo_Lecture.tex` L1083, `exo:all_rotations_are_sturmian`): for the irrational
parameter `α = √2 ∉ (0, 1)`, `wRotation y (Real.sqrt 2)` is identically `1` for every starting
point `y : ℝ`. Hence both Sturmianness and injectivity on `[0, 1)` fail. -/
theorem erratum_all_rotations_sqrt_two :
    Irrational (Real.sqrt 2) ∧
      (∀ y : ℝ, wRotation y (Real.sqrt 2) = fun _ ↦ 1) ∧
      ¬ IsSturmian (wRotation 0 (Real.sqrt 2)) ∧
      InfiniteWord.oneSidedComplexity (wRotation 0 (Real.sqrt 2)) 1 = 1 ∧
      wRotation 0 (Real.sqrt 2) = wRotation (1 / 2 : ℝ) (Real.sqrt 2) := by
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hconst : ∀ y : ℝ, wRotation y (Real.sqrt 2) = fun _ ↦ 1 := by
    intro y
    funext n
    rw [wRotation_apply]
    have hge : ¬ Int.fract (y + (n : ℝ) * Real.sqrt 2) < 1 - Real.sqrt 2 := by
      linarith [Int.fract_nonneg (y + (n : ℝ) * Real.sqrt 2), hsqrt]
    simp [hge]
  have hcomp : InfiniteWord.oneSidedComplexity (wRotation 0 (Real.sqrt 2)) 1 = 1 := by
    rw [hconst 0, oneSidedComplexity_const]
  have hnot : ¬ IsSturmian (wRotation 0 (Real.sqrt 2)) := by
    intro hst
    have h2 := (isSturmian_iff.mp hst) 1
    omega
  exact ⟨irrational_sqrt_two, hconst, hnot, hcomp, by rw [hconst 0, hconst (1 / 2 : ℝ)]⟩

/-- Erratum (`Valpo_Lecture.tex` L1083, `exo:all_rotations_are_sturmian`): for the negative
irrational parameter `α = -1 / √2 ∉ (0, 1)`, `wRotation y (-1 / Real.sqrt 2)` is identically `0`
for every `y : ℝ`, and in particular is not Sturmian. -/
theorem erratum_all_rotations_neg_inv_sqrt_two :
    Irrational (-1 / Real.sqrt 2) ∧
      (∀ y : ℝ, wRotation y (-1 / Real.sqrt 2) = fun _ ↦ 0) ∧
      ¬ IsSturmian (wRotation 0 (-1 / Real.sqrt 2)) := by
  have hirr : Irrational (-1 / Real.sqrt 2) := by
    simpa only [Rat.cast_neg, Rat.cast_one] using
      irrational_sqrt_two.ratCast_div (q := (-1 : ℚ)) (by norm_num)
  have hneg : -1 / Real.sqrt 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hconst : ∀ y : ℝ, wRotation y (-1 / Real.sqrt 2) = fun _ ↦ 0 := by
    intro y
    funext n
    rw [wRotation_apply]
    have hlt : Int.fract (y + (n : ℝ) * (-1 / Real.sqrt 2)) < 1 - (-1 / Real.sqrt 2) := by
      linarith [Int.fract_lt_one (y + (n : ℝ) * (-1 / Real.sqrt 2)), hneg]
    simp [hlt]
  have hcomp : InfiniteWord.oneSidedComplexity (wRotation 0 (-1 / Real.sqrt 2)) 1 = 1 := by
    rw [hconst 0, oneSidedComplexity_const]
  have hnot : ¬ IsSturmian (wRotation 0 (-1 / Real.sqrt 2)) := by
    intro hst
    have h2 := (isSturmian_iff.mp hst) 1
    omega
  exact ⟨hirr, hconst, hnot⟩

/-- Explicit failure of part (1) of `exo:all_rotations_are_sturmian` on `[0, 1)` when
`α ∉ (0, 1)`, contrasting with `wRotation_injective_on_Ico` for `α ∈ (0, 1) \ ℚ`. -/
theorem erratum_all_rotations_not_inj_on_Ico :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, ∃ y ∈ Set.Ico (0 : ℝ) 1,
      x ≠ y ∧ Irrational (Real.sqrt 2) ∧
        wRotation x (Real.sqrt 2) = wRotation y (Real.sqrt 2) :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num,
    erratum_all_rotations_sqrt_two.1, erratum_all_rotations_sqrt_two.2.2.2.2⟩

/-- Repaired contrast for `exo:all_rotations_are_sturmian`: for `α = 1 / √2 ∈ (0, 1) \ ℚ`,
both Sturmianness and injectivity of `y ↦ wRotation y α` on `[0, 1)` hold. -/
theorem erratum_all_rotations_repaired_inv_sqrt_two :
    (1 / Real.sqrt 2) ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (1 / Real.sqrt 2) ∧
      (∀ y : ℝ, IsSturmian (wRotation y (1 / Real.sqrt 2))) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ Set.Ico (0 : ℝ) 1, x ≠ y →
        wRotation x (1 / Real.sqrt 2) ≠ wRotation y (1 / Real.sqrt 2)) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hIoo : (1 / Real.sqrt 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hsqrt_pos, (div_lt_one hsqrt_pos).mpr hsqrt_gt⟩
  have hirr : Irrational (1 / Real.sqrt 2) := by
    simpa only [one_div] using irrational_sqrt_two.inv
  exact ⟨hIoo, hirr, fun y ↦ isSturmian_wRotation y hIoo hirr,
    fun _ hx _ hy hne ↦ wRotation_injective_on_Ico hIoo hirr hx hy hne⟩

end RotationRangeErratum

/-! ### 3. Erratum at L1196 (`n - d - 1` Sign Typo for Minimal `d`-ary Complexity) -/

section MinimalComplexityTypoErratum

/-- Erratum (`Valpo_Lecture.tex` L1196): the printed formula `p_w(n) = n - d - 1` is a sign typo
for `p_w(n) = n + d - 1`. For every `d ≥ 2` and every `d`-ary word `w : ℕ → Fin d`, the `n = 1`
case already fails, and when `w` is not eventually periodic we have `(n : ℤ) - d - 1 < p_w(n)`
for every `n ≥ 1`. -/
theorem erratum_dary_minimal_complexity_sign_typo {d : ℕ} (hd : 2 ≤ d)
    (w : ℕ → Fin d) (hw : IsDAry d w) :
    ¬ ((InfiniteWord.oneSidedComplexity w 1 : ℤ) = (1 : ℤ) - (d : ℤ) - 1) ∧
      (¬ InfiniteWord.IsEventuallyPeriodicOneSided w →
        ∀ n : ℕ, 1 ≤ n →
          (n : ℤ) - (d : ℤ) - 1 < (InfiniteWord.oneSidedComplexity w n : ℤ)) := by
  have h1 : InfiniteWord.oneSidedComplexity w 1 = d := isDAry_iff.mp hw
  refine ⟨by omega, fun hne n hn ↦ ?_⟩
  have hge := complexity_ge_add_sub_one_of_not_eventuallyPeriodic hd hw hne hn
  omega

/-- Concrete witness for the L1196 sign typo: for every `d ≥ 2`, there exists a `d`-ary
non-eventually-periodic word `w : ℕ → Fin d` with minimal complexity `n + d - 1`, which strictly
exceeds the misprinted `n - d - 1` for every `n ≥ 1`. -/
theorem erratum_dary_minimal_complexity_witness_ne {d : ℕ} (hd : 2 ≤ d) :
    ∃ w : ℕ → Fin d, IsDAry d w ∧ ¬ InfiniteWord.IsEventuallyPeriodicOneSided w ∧
      ∀ n : ℕ, 1 ≤ n →
        InfiniteWord.oneSidedComplexity w n = n + d - 1 ∧
          (InfiniteWord.oneSidedComplexity w n : ℤ) ≠ (n : ℤ) - (d : ℤ) - 1 := by
  obtain ⟨w, hdw, hnep, hcomp⟩ := exists_non_eventuallyPeriodic_dAry_complexity hd
  refine ⟨w, hdw, hnep, fun n hn ↦ ⟨hcomp n hn, by have := hcomp n hn; omega⟩⟩

end MinimalComplexityTypoErratum

/-! ### 4. Erratum at L1825 (Andrieu–Cassaigne Theorem: `K = ℚ` vs `ℝ` Kernel Membership) -/

section FlowMatrixRationalKernelErratum

/-- The frequency `1 / φ` of letter `0` (`1` in the paper) in `fiboWord` is irrational. -/
theorem irrational_inv_goldenRatio : Irrational (1 / Real.goldenRatio) := by
  simpa only [one_div] using Real.goldenRatio_irrational.inv

/-- `[0]` belongs to the length-`1` factor language of `fiboWord`. -/
theorem mem_oneSidedLanguageOfLength_fiboWord_zero :
    [0] ∈ InfiniteWord.oneSidedLanguageOfLength fiboWord 1 :=
  ⟨0, by simp [InfiniteWord.infSlice_one, fiboWord_apply, List.fibonacciWord_zero]⟩

/-- `[1]` belongs to the length-`1` factor language of `fiboWord`. -/
theorem mem_oneSidedLanguageOfLength_fiboWord_one :
    [1] ∈ InfiniteWord.oneSidedLanguageOfLength fiboWord 1 :=
  ⟨1, by simp [InfiniteWord.infSlice_one, fiboWord_apply, List.fibonacciWord_one]⟩

/-- Erratum (`Valpo_Lecture.tex` L1825, Theorem of Andrieu and Cassaigne): at `n = 0`
(`m + 1 = 1`) for `fiboWord`, the exact length-`1` factor-frequency vector `f` belongs to
`ker_ℝ(flowMatrix ℝ fiboWord 0)`, yet its `[0]`-coordinate `1 / φ` is irrational, so `f` admits no
preimage in `ℚ^{L_1(fiboWord)}` and in particular cannot lie in `ker_ℚ(flowMatrix ℚ fiboWord 0)`.
-/
theorem erratum_flowMatrix_rat_kernel_fiboWord :
    let _ : Fintype (InfiniteWord.oneSidedLanguageOfLength fiboWord 1) :=
      (InfiniteWord.oneSidedLanguageOfLength_finite fiboWord 1).fintype
    let h0 := mem_oneSidedLanguageOfLength_fiboWord_zero
    let h1 := mem_oneSidedLanguageOfLength_fiboWord_one
    let f : InfiniteWord.oneSidedLanguageOfLength fiboWord 1 → ℝ :=
      fun v ↦ if v.1 = [0] then 1 / Real.goldenRatio else 1 - 1 / Real.goldenRatio
    IsDAry 2 fiboWord ∧
      IsSturmian fiboWord ∧
      f ⟨[0], h0⟩ = 1 / Real.goldenRatio ∧
      f ⟨[1], h1⟩ = 1 - 1 / Real.goldenRatio ∧
      (∀ v, HasFactorFreq fiboWord v.1 (f v)) ∧
      f ∈ LinearMap.ker (flowMatrix ℝ fiboWord 0).mulVecLin ∧
      (¬ ∃ q : ℚ, (q : ℝ) = f ⟨[0], h0⟩) ∧
      (¬ ∃ g : InfiniteWord.oneSidedLanguageOfLength fiboWord 1 → ℚ, ∀ v, (g v : ℝ) = f v) := by
  intro _ h0 h1 f
  have hfreq : ∀ v : InfiniteWord.oneSidedLanguageOfLength fiboWord 1,
      HasFactorFreq fiboWord v.1 (f v) := by
    rintro ⟨u, i, hi⟩
    have hu : u = [fiboWord i] := hi.symm.trans (InfiniteWord.infSlice_one fiboWord i)
    dsimp only
    rcases fin2_cases (fiboWord i) with h | h
    · have hu0 : u = [0] := by rw [hu, h]
      have hval : f ⟨u, ⟨i, hi⟩⟩ = 1 / Real.goldenRatio := by simp only [f, hu0, ↓reduceIte]
      rw [hval, hu0]
      exact hasFactorFreq_singleton_iff.mpr hasLetterFreq_fiboWord_zero
    · have hu1 : u = [1] := by rw [hu, h]
      have hval : f ⟨u, ⟨i, hi⟩⟩ = 1 - 1 / Real.goldenRatio := by
        simp only [f, hu1, ite_eq_right_iff]
        intro hne
        exact False.elim ((by decide : ([1] : List (Fin 2)) ≠ [0]) hne)
      rw [hval, hu1]
      exact hasFactorFreq_singleton_iff.mpr hasLetterFreq_fiboWord_one
  have hker : f ∈ LinearMap.ker (flowMatrix ℝ fiboWord 0).mulVecLin :=
    mem_ker_flowMatrix_of_hasFactorFreq fiboWord 0 hfreq
  have hf0 : f ⟨[0], h0⟩ = 1 / Real.goldenRatio := by simp [f]
  have hf1 : f ⟨[1], h1⟩ = 1 - 1 / Real.goldenRatio := by simp [f]
  have hnot_rat0 : ¬ ∃ q : ℚ, (q : ℝ) = f ⟨[0], h0⟩ := by
    rintro ⟨q, hq⟩
    exact irrational_inv_goldenRatio ⟨q, hq.trans hf0⟩
  have hnot_vec :
      ¬ ∃ g : InfiniteWord.oneSidedLanguageOfLength fiboWord 1 → ℚ, ∀ v, (g v : ℝ) = f v := by
    rintro ⟨g, hg⟩
    exact hnot_rat0 ⟨g ⟨[0], h0⟩, hg ⟨[0], h0⟩⟩
  exact ⟨fiboWord_isSturmian.isDAry_two, fiboWord_isSturmian, hf0, hf1, hfreq, hker,
    hnot_rat0, hnot_vec⟩

/-- Direct refutation of rational kernel membership for `fiboWord` at `n = 0`: no element of
`ker_ℚ(flowMatrix ℚ fiboWord 0)` embeds entrywise to the factor-frequency vector `f`. -/
theorem erratum_flowMatrix_rat_kernel_fiboWord_not_mem_ker_rat :
    let _ : Fintype (InfiniteWord.oneSidedLanguageOfLength fiboWord 1) :=
      (InfiniteWord.oneSidedLanguageOfLength_finite fiboWord 1).fintype
    let f : InfiniteWord.oneSidedLanguageOfLength fiboWord 1 → ℝ :=
      fun v ↦ if v.1 = [0] then 1 / Real.goldenRatio else 1 - 1 / Real.goldenRatio
    ¬ ∃ g ∈ LinearMap.ker (flowMatrix ℚ fiboWord 0).mulVecLin, ∀ v, (g v : ℝ) = f v := by
  intro _ f
  rintro ⟨g, -, hg⟩
  exact erratum_flowMatrix_rat_kernel_fiboWord.2.2.2.2.2.2.2 ⟨g, hg⟩

end FlowMatrixRationalKernelErratum

end Papers.arxiv_2603_07816
