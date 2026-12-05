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
public import PaperLib.Dynamics.SymbolicDynamics.Sturmian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianSubshift

import PaperLib.Dynamics.SymbolicDynamics.SturmianFactor
import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
import PaperLib.NumberTheory.Equidistribution.Basic
import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.SturmianFrequencies
import Papers.arxiv_2603_07816.SturmianRenorm
import Papers.arxiv_2603_07816.SturmianStandard

/-!
# Rotation Words, Standardness, and Mirror Invariance for Sturmian Words

Formalizes the rotation-word and combinatorial/dynamical mirror-invariance results from Chapter 1,
Section 3.5 of Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an
introduction to Combinatorics on Words* (`arXiv:2603.07816`, lines 926–1099 of `Valpo_Lecture.tex`)
under standard Lean axioms.

## Main declarations

* Combinatorial mirror invariance (Exercise L926(2)):
  `mem_factors_reverse_of_isSturmian_combinatorial`.
* Rotation words (`exo:sturmian_rotation`, parts 1, 2, 4, 5):
  `count_one_infSlice_wRotation`, `hasLetterFreq_wRotation_one`, `hasLetterFreq_wRotation_zero`,
  `hasLetterFreqs_wRotation`, `wRotation_eq_sturmianUpperSeq`, `isSturmian_wRotation`,
  `forall_prefixWord_isLeftSpecial_wRotation_self`, `wRotation_self_isStandardSturmian`,
  `eq_wRotation_self_of_isStandardSturmian`.
* Frequency irrationality equivalence (`rk:minimal_equiv_irratinality`):
  `irrational_div_iff_irrational_of_add_eq_one`,
  `irrational_freqRatio_iff_irrational_letterFreq_one`.
* Rotation orbit injectivity, non-rotation Sturmians (`exo:all_rotations_are_sturmian`,
  `rk:sturmian_neq_rotation`), and dynamical mirror invariance (Exercise L926(1)):
  `wRotation_injective_on_Ico`, `consWord`, `cons_one_standardSturmian_not_wRotation`,
  `countable_sturmian_not_wRotation`, `mem_factors_reverse_of_isSturmian_dynamical`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Chapter 1 §3.5: Exercise `exo:sturmian_rotation` (parts 1, 2, 4, 5), Exercise
`exo:all_rotations_are_sturmian`, Remark `rk:sturmian_neq_rotation`, the frequency part of
Remark `rk:minimal_equiv_irratinality`, and both parts of the mirror-factor exercise.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2603_07816

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma factor_of_sublist_eq {w : ℕ → Fin 2} {x y l r : List (Fin 2)}
    (hy : y ∈ oneSidedWordFactors w) (heq : y = l ++ x ++ r) :
    x ∈ oneSidedWordFactors w := by
  rw [heq] at hy
  exact mem_oneSidedWordFactors_of_append_left (mem_oneSidedWordFactors_of_append_right hy)

private lemma letterCountInPrefix_eq_count {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) :
    letterCountInPrefix w a n = (infSlice w 0 n).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [infSlice_add, infSlice_one, Nat.zero_add, List.count_append, List.count_singleton]
    by_cases h : w n = a
    · simp [letterCountInPrefix_succ_of_eq h, ih, h]
    · simp [letterCountInPrefix_succ_of_ne h, ih, h]

/-! ### 1. Combinatorial Mirror Invariance (Exercise L926(2)) -/

section CombinatorialMirror

private def centralPalindrome (s : ℕ → Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => commonPrefix s n ++ centralPalindrome s n

private lemma centralPalindrome_spec (s : ℕ → Fin 2) : ∀ n : ℕ,
    (centralPalindrome s n).reverse = centralPalindrome s n ∧
    dirComp s n 0 ++ dirComp s n 1 = centralPalindrome s n ++ [0, 1] ∧
    dirComp s n 1 ++ dirComp s n 0 = centralPalindrome s n ++ [1, 0] ∧
    (dirComp s n 0 ++ centralPalindrome s n).reverse =
      dirComp s n 0 ++ centralPalindrome s n ∧
    (dirComp s n 1 ++ centralPalindrome s n).reverse =
      dirComp s n 1 ++ centralPalindrome s n
  | 0 => by simp [centralPalindrome]
  | n + 1 => by
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := centralPalindrome_spec s n
    set X := dirComp s n 0
    set Y := dirComp s n 1
    set P := centralPalindrome s n
    have hPX : P ++ X.reverse = X ++ P := by
      simpa [List.reverse_append, ih1] using ih4
    have hPY : P ++ Y.reverse = Y ++ P := by
      simpa [List.reverse_append, ih1] using ih5
    rcases fin2_cases (s n) with hsn | hsn
    · have hP1 : centralPalindrome s (n + 1) = X ++ P := by
        simp [centralPalindrome, commonPrefix_def, hsn, X, P]
      obtain ⟨hX1, hY1⟩ := dirComp_succ_of_eq_zero hsn
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hP1]; exact ih4
      · rw [hP1, hX1, hY1, show X ++ (X ++ Y) = X ++ (P ++ [0, 1]) by rw [ih2],
          ← List.append_assoc]
      · rw [hP1, hX1, hY1, List.append_assoc, ih3, ← List.append_assoc]
      · rw [hP1, hX1, List.reverse_append, ih4, List.append_assoc, hPX]
      · rw [hP1, hY1, List.reverse_append, ih4, List.reverse_append, List.append_assoc]
        conv_lhs => rw [← List.append_assoc P Y.reverse X.reverse, hPY]
        simp only [List.append_assoc, hPX, X, Y]
    · have hP1 : centralPalindrome s (n + 1) = Y ++ P := by
        simp [centralPalindrome, commonPrefix_def, hsn, Y, P]
      obtain ⟨hX1, hY1⟩ := dirComp_succ_of_eq_one hsn
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hP1]; exact ih5
      · rw [hP1, hX1, hY1, List.append_assoc, ih2, ← List.append_assoc]
      · rw [hP1, hX1, hY1, show Y ++ (Y ++ X) = Y ++ (P ++ [1, 0]) by rw [ih3],
          ← List.append_assoc]
      · rw [hP1, hX1, List.reverse_append, ih5, List.reverse_append, List.append_assoc]
        conv_lhs => rw [← List.append_assoc P X.reverse Y.reverse, hPX]
        simp only [List.append_assoc, hPY, X, Y]
      · rw [hP1, hY1, List.reverse_append, ih5, List.append_assoc, hPY]

/-- Exercise L926(2) (pure combinatorial proof): for every Sturmian word `w` and every finite
factor `u ∈ L(w)`, the reversed (mirror) word `u.reverse` is also a factor of `w`. -/
theorem mem_factors_reverse_of_isSturmian_combinatorial {w : ℕ → Fin 2} (hw : IsSturmian w)
    {u : List (Fin 2)} (hu : u ∈ oneSidedWordFactors w) :
    u.reverse ∈ oneSidedWordFactors w := by
  obtain ⟨w₀, ⟨hw₀_std, hfac⟩, -⟩ := existsUnique_standardSturmian_same_factors hw
  rw [isStandardSturmian_iff] at hw₀_std
  obtain ⟨s, hs, rfl⟩ := hw₀_std
  rw [hfac] at hu ⊢
  obtain ⟨pos, hpos⟩ := hu
  obtain ⟨N, hN⟩ :=
    tendsto_atTop_atTop.mp (dirComp_length_tendsto_atTop hs 0) (pos + u.length + 2)
  obtain ⟨m, hmN, hsw⟩ := hs.exists_switch N
  have hlen0 : pos + u.length + 2 ≤ (dirComp s m 0).length := hN m hmN
  obtain ⟨hrev, hXY, hYX, -, -⟩ := centralPalindrome_spec s m
  have hlenP : pos + u.length ≤ (centralPalindrome s m).length := by
    have hL := congrArg List.length hXY
    simp only [List.length_append, List.length_cons, List.length_nil] at hL
    omega
  have hcp_pref : centralPalindrome s m <+: commonPrefix s (m + 1) := by
    rw [commonPrefix_def]
    rcases fin2_cases (s m) with hm0 | hm1
    · have hm1 : s (m + 1) = 1 :=
        (fin2_cases _).resolve_left (by rw [hm0] at hsw; exact hsw)
      simp only [hm1, one_ne_zero, ↓reduceIte, (dirComp_succ_of_eq_zero hm0).2, hXY]
      exact List.prefix_append _ _
    · have hm0 : s (m + 1) = 0 :=
        (fin2_cases _).resolve_right (by rw [hm1] at hsw; exact hsw)
      simp only [hm0, ↓reduceIte, (dirComp_succ_of_eq_one hm1).1, hYX]
      exact List.prefix_append _ _
  have hP_eq : prefixWord (standardSturmianWord s hs) (centralPalindrome s m).length =
      centralPalindrome s m := by
    have htake := congrArg (List.take (centralPalindrome s m).length)
      (prefixWord_commonPrefix_eq hs (m + 1))
    obtain ⟨rest, hrest⟩ := hcp_pref
    rw [prefixWord_def, infSlice_take, Nat.min_eq_left (by rw [← hrest, List.length_append]; omega),
      ← prefixWord_def, ← hrest, List.take_left] at htake
    exact htake
  have hP_mem : centralPalindrome s m ∈ oneSidedWordFactors (standardSturmianWord s hs) :=
    ⟨0, by rw [← prefixWord_def, hP_eq]⟩
  have hsplit : centralPalindrome s m =
      infSlice (standardSturmianWord s hs) 0 pos ++
        infSlice (standardSturmianWord s hs) pos u.length ++
        infSlice (standardSturmianWord s hs) (pos + u.length)
          ((centralPalindrome s m).length - (pos + u.length)) := by
    conv_lhs =>
      rw [← hP_eq, prefixWord_def,
        show (centralPalindrome s m).length =
          (pos + u.length) + ((centralPalindrome s m).length - (pos + u.length)) by omega,
        infSlice_add, infSlice_add]
      simp only [Nat.zero_add]
  rw [hpos] at hsplit
  have hrev_eq : centralPalindrome s m =
      (infSlice (standardSturmianWord s hs) (pos + u.length)
          ((centralPalindrome s m).length - (pos + u.length))).reverse ++
        u.reverse ++ (infSlice (standardSturmianWord s hs) 0 pos).reverse := by
    conv_lhs => rw [← hrev, hsplit]
    simp [List.reverse_append, List.append_assoc]
  exact factor_of_sublist_eq hP_mem hrev_eq

end CombinatorialMirror

/-! ### 2. Rotation Words and Exercise `exo:sturmian_rotation` -/

section SturmianRotation

/-- Exact telescoping count of letter `1` in any length-`N` block of `wRotation y α` for
`α ∈ (0, 1)`. -/
theorem count_one_infSlice_wRotation {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (y : ℝ) (j N : ℕ) :
    ((infSlice (wRotation y α) j N).count (1 : Fin 2) : ℤ) =
      ⌊y + ((j + N : ℕ) : ℝ) * α⌋ - ⌊y + (j : ℝ) * α⌋ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [infSlice_add, infSlice_one, List.count_append, List.count_singleton, Nat.cast_add, ih]
    set u : ℝ := y + ((j + N : ℕ) : ℝ) * α
    have hu_succ : y + ((j + (N + 1) : ℕ) : ℝ) * α = u + α := by
      dsimp only [u]; push_cast; ring
    have hfl : u + α = (⌊u⌋ : ℝ) + (Int.fract u + α) := by
      linarith [Int.fract_add_floor u]
    rw [hu_succ, wRotation_apply]
    change _ = ⌊u + α⌋ - ⌊y + (j : ℝ) * α⌋
    have hfr_nn : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hfr_lt : Int.fract u < 1 := Int.fract_lt_one u
    by_cases hlt : Int.fract u < 1 - α
    · have hfl_eq : ⌊u + α⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith [hα.1], by linarith⟩
      have hu_eq : Int.fract (y + ((j + N : ℕ) : ℝ) * α) < 1 - α := hlt
      simp only [hu_eq, ↓reduceIte, hfl_eq]
      have hbeq : ((0 : Fin 2) == 1) = false := rfl
      simp [hbeq]
    · have hfl_eq : ⌊u + α⌋ = ⌊u⌋ + 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith [hα.2]⟩
      have hu_eq : ¬ Int.fract (y + ((j + N : ℕ) : ℝ) * α) < 1 - α := hlt
      simp only [hu_eq, ↓reduceIte, hfl_eq]
      have hbeq : ((1 : Fin 2) == 1) = true := rfl
      simp only [hbeq, ↓reduceIte, Nat.cast_one]
      omega

private lemma abs_count_one_sub_mul_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (y : ℝ) (j N : ℕ) :
    |((infSlice (wRotation y α) j N).count (1 : Fin 2) : ℝ) - (N : ℝ) * α| ≤ 1 := by
  have hcnt : ((infSlice (wRotation y α) j N).count (1 : Fin 2) : ℝ) =
      (⌊y + ((j + N : ℕ) : ℝ) * α⌋ : ℝ) - (⌊y + (j : ℝ) * α⌋ : ℝ) := by
    exact_mod_cast count_one_infSlice_wRotation hα y j N
  have h1 := Int.sub_one_lt_floor (y + ((j + N : ℕ) : ℝ) * α)
  have h2 := Int.floor_le (y + ((j + N : ℕ) : ℝ) * α)
  have h3 := Int.sub_one_lt_floor (y + (j : ℝ) * α)
  have h4 := Int.floor_le (y + (j : ℝ) * α)
  have hdiff : (y + ((j + N : ℕ) : ℝ) * α) - (y + (j : ℝ) * α) = (N : ℝ) * α := by
    push_cast; ring
  rw [hcnt, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Exercise `exo:sturmian_rotation` (1) for letter `1`: `wRotation y α` has frequency `α` for
`1`. -/
theorem hasLetterFreq_wRotation_one (y : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasLetterFreq (wRotation y α) 1 α := by
  rw [hasLetterFreq_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbound := abs_count_one_sub_mul_le hα y 0 N
  rw [Real.norm_eq_abs, letterCountInPrefix_eq_count]
  rw [show ((infSlice (wRotation y α) 0 N).count (1 : Fin 2) : ℝ) / (N : ℝ) - α =
      (((infSlice (wRotation y α) 0 N).count (1 : Fin 2) : ℝ) - (N : ℝ) * α) / (N : ℝ) by
    field_simp [hNR.ne'], abs_div, abs_of_pos hNR]
  exact div_le_div_of_nonneg_right hbound hNR.le

private lemma hasLetterFreq_complement {w : ℕ → Fin 2} {a : Fin 2} {f : ℝ}
    (h : HasLetterFreq w (1 - a) f) : HasLetterFreq w a (1 - f) := by
  rw [hasLetterFreq_iff] at h ⊢
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (letterCountInPrefix w a N : ℝ) + (letterCountInPrefix w (1 - a) N : ℝ) = N := by
    have hs := sum_letterCountInPrefix w N
    rw [Fin.sum_univ_two] at hs
    fin_cases a <;> exact_mod_cast (by simpa [add_comm] using hs)
  field_simp [hNR]; linarith

/-- Exercise `exo:sturmian_rotation` (1) for letter `0`: `wRotation y α` has frequency `1 - α` for
`0`. -/
theorem hasLetterFreq_wRotation_zero (y : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasLetterFreq (wRotation y α) 0 (1 - α) := by
  simpa using hasLetterFreq_complement (a := 0) (hasLetterFreq_wRotation_one y hα)

/-- Exercise `exo:sturmian_rotation` (1): `wRotation y α` admits asymptotic letter frequencies. -/
theorem hasLetterFreqs_wRotation (y : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasLetterFreqs (wRotation y α) := by
  rw [hasLetterFreqs_iff]
  intro a
  fin_cases a
  · exact ⟨1 - α, hasLetterFreq_wRotation_zero y hα⟩
  · exact ⟨α, hasLetterFreq_wRotation_one y hα⟩

private lemma fract_neg_eq (u : ℝ) :
    Int.fract (-u) = if Int.fract u = 0 then 0 else 1 - Int.fract u := by
  split_ifs with h0
  · have hu : u = (⌊u⌋ : ℝ) := by linarith [Int.fract_add_floor u]
    rw [hu, ← Int.cast_neg, Int.fract_intCast]
  · have hpos : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm h0)
    exact Int.fract_eq_iff.mpr ⟨by linarith [Int.fract_lt_one u], by linarith,
      ⟨-⌊u⌋ - 1, by push_cast; linarith [Int.fract_add_floor u]⟩⟩

/-- Exact bridge between `wRotation` and `Dynamics.sturmianUpperSeq`:
for `α ∈ (0, 1)`, `wRotation y α n = if Dynamics.sturmianUpperSeq α (-y) (-n) then 1 else 0`. -/
theorem wRotation_eq_sturmianUpperSeq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (y : ℝ) (n : ℕ) :
    wRotation y α n = if Dynamics.sturmianUpperSeq α (-y) (-(n : ℤ)) then 1 else 0 := by
  rw [wRotation_apply, Dynamics.sturmianUpperSeq_apply, Int.cast_neg, Int.cast_natCast,
    show -y + -(n : ℝ) * α = -(y + (n : ℝ) * α) by ring, fract_neg_eq]
  by_cases h0 : Int.fract (y + (n : ℝ) * α) = 0
  · simp [h0, hα.2]
  · have hpos : 0 < Int.fract (y + (n : ℝ) * α) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
    have hlt1 : Int.fract (y + (n : ℝ) * α) < 1 := Int.fract_lt_one _
    by_cases hlt : Int.fract (y + (n : ℝ) * α) < 1 - α
    · simp [h0, hlt, show ¬ (1 - Int.fract (y + (n : ℝ) * α) ≤ α) by linarith]
    · simp [h0, hlt, sub_pos.mpr hlt1, show 1 - Int.fract (y + (n : ℝ) * α) ≤ α by linarith]

private lemma not_eventuallyPeriodic_of_hasLetterFreq_irrational {w : ℕ → Fin 2} {a : Fin 2}
    {α : ℝ} (hf : HasLetterFreq w a α) (hα : Irrational α) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
  rintro ⟨p, hp, N, hper⟩
  let c : ℕ := (infSlice w N p).count a
  have hcnt : ∀ k : ℕ,
      letterCountInPrefix w a (N + k * p) = letterCountInPrefix w a N + k * c := by
    intro k
    simp only [letterCountInPrefix_eq_count]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, infSlice_add, Nat.zero_add, List.count_append, ih]
      have hslice : infSlice w (N + k * p) p = infSlice w N p :=
        List.ext_getElem (by simp) fun j hj _ ↦ by
          rw [length_infSlice] at hj
          simp only [getElem_infSlice]
          have hadd : ∀ m i : ℕ, N ≤ i → w (i + m * p) = w i := fun m ↦ by
            induction m with
            | zero => intro i _; simp
            | succ m ihm =>
              intro i hi
              rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper (i + m * p) (by omega), ihm i hi]
          rw [show N + k * p + j = (N + j) + k * p by omega, hadd k (N + j) (by omega)]
      rw [hslice]; dsimp only [c]; ring
  rw [hasLetterFreq_iff] at hf
  have hsub : Tendsto (fun k : ℕ ↦ (letterCountInPrefix w a (N + k * p) : ℝ) /
      ((N + k * p : ℕ) : ℝ)) atTop (𝓝 α) :=
    hf.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by nlinarith⟩)
  have hlim : Tendsto (fun k : ℕ ↦ (letterCountInPrefix w a (N + k * p) : ℝ) /
      ((N + k * p : ℕ) : ℝ)) atTop (𝓝 ((c : ℝ) / (p : ℝ))) := by
    have hnum : Tendsto (fun k : ℕ ↦ (letterCountInPrefix w a N : ℝ) / (k : ℝ) + (c : ℝ))
        atTop (𝓝 (0 + (c : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hden : Tendsto (fun k : ℕ ↦ (N : ℝ) / (k : ℝ) + (p : ℝ))
        atTop (𝓝 (0 + (p : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    have hdiv := hnum.div hden (by positivity)
    simp only [zero_add] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]; rw [hcnt k]; push_cast; field_simp [hkR]
  have heq : α = ((c : ℚ) / (p : ℚ) : ℚ) := by
    push_cast; exact tendsto_nhds_unique hsub hlim
  exact hα ⟨(c : ℚ) / (p : ℚ), heq.symm⟩

/-- Exercise `exo:sturmian_rotation` (2): for `α ∈ (0, 1) \ ℚ` and any `y : ℝ`,
`wRotation y α` is a Sturmian word. -/
theorem isSturmian_wRotation (y : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    IsSturmian (wRotation y α) := by
  rw [isSturmian_iff]
  intro n
  have hlo : n + 1 ≤ oneSidedComplexity (wRotation y α) n :=
    complexity_ge_succ_of_not_eventuallyPeriodic
      (not_eventuallyPeriodic_of_hasLetterFreq_irrational
        (hasLetterFreq_wRotation_one y hα) hα_irr) n
  let z : ℤ → Bool := Dynamics.sturmianUpperSeq α (-y)
  have hz_mem : z ∈ Dynamics.sturmianSubshift α :=
    Dynamics.sturmianUpperSeq_mem_sturmianSubshift hα hα_irr (-y)
  let φ : List Bool → List (Fin 2) := fun u ↦ u.reverse.map (if · then (1 : Fin 2) else 0)
  have hcov : oneSidedLanguageOfLength (wRotation y α) n ⊆
      φ '' (Dynamics.sturmianSubshift α).biLanguageOfLength n := by
    rintro u ⟨i, rfl⟩
    refine ⟨biSlice z (-(i : ℤ) - (n : ℤ) + 1) n, ⟨z, hz_mem, -(i : ℤ) - (n : ℤ) + 1, rfl⟩,
      List.ext_getElem (by simp [φ]) fun j hj _ ↦ ?_⟩
    simp only [φ, List.length_map, List.length_reverse, length_biSlice] at hj
    simp only [φ, List.getElem_map, List.getElem_reverse, length_biSlice, getElem_biSlice,
      getElem_infSlice]
    have hcast : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
    have hidx : -(i : ℤ) - (n : ℤ) + 1 + ((n - 1 - j : ℕ) : ℤ) = -((i + j : ℕ) : ℤ) := by
      rw [hcast]; push_cast; ring
    rw [hidx, wRotation_eq_sturmianUpperSeq hα y (i + j)]
  have hhi : oneSidedComplexity (wRotation y α) n ≤ n + 1 := by
    rw [oneSidedComplexity_def, ← Dynamics.biComplexity_sturmianSubshift hα hα_irr n,
      Subshift.biComplexity_def]
    exact (Set.ncard_le_ncard hcov
      (((Dynamics.sturmianSubshift α).biLanguageOfLength_finite n).image φ)).trans
      (Set.ncard_image_le ((Dynamics.sturmianSubshift α).biLanguageOfLength_finite n))
  exact le_antisymm hhi hlo

private lemma exists_nat_fract_mem_Ioo {α : ℝ} (hα : Irrational α) (y : ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, Int.fract (y + (m : ℝ) * α) ∈ Ioo a b := by
  let a' : ℝ := (2 * a + b) / 3
  let b' : ℝ := (a + 2 * b) / 3
  have ha' : 0 ≤ a' := by dsimp [a']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hb' : b' ≤ 1 := by dsimp [b']; linarith
  have heq := (Real.isEquidistributedModOne_nat_mul_add_iff α y).mpr hα
  have hlim := ((Real.isEquidistributedModOne_iff_range _).mp heq) a' b' ha' ha'b' hb'
  have hdiff : 0 < b' - a' := sub_pos.mpr ha'b'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hdiff))
  have hpos_div : (0 : ℝ) < (((Finset.range N).filter fun n : ℕ ↦
      a' ≤ Int.fract ((n : ℝ) * α + y) ∧ Int.fract ((n : ℝ) * α + y) ≤ b').card : ℝ) /
      (N : ℝ) := hN N le_rfl
  have hpos_card : 0 < ((Finset.range N).filter fun n : ℕ ↦
      a' ≤ Int.fract ((n : ℝ) * α + y) ∧ Int.fract ((n : ℝ) * α + y) ≤ b').card := by
    by_contra h0
    have hc0 : ((Finset.range N).filter fun n : ℕ ↦
        a' ≤ Int.fract ((n : ℝ) * α + y) ∧ Int.fract ((n : ℝ) * α + y) ≤ b').card = 0 := by
      omega
    rw [hc0, Nat.cast_zero, zero_div] at hpos_div
    exact lt_irrefl 0 hpos_div
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos_card
  rw [Finset.mem_filter] at hm
  have hm' := hm.2
  rw [add_comm] at hm'
  exact ⟨m, by dsimp [a', b'] at hm'; linarith, by dsimp [a', b'] at hm'; linarith⟩

private lemma fract_nat_add_one_mul_ne_zero {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Int.fract (((k + 1 : ℕ) : ℝ) * α) ≠ 0 := by
  intro h0
  have hfl : ((k + 1 : ℕ) : ℝ) * α = (⌊((k + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
    linarith [Int.fract_add_floor (((k + 1 : ℕ) : ℝ) * α)]
  refine hα ⟨(⌊((k + 1 : ℕ) : ℝ) * α⌋ : ℚ) / ((k + 1 : ℕ) : ℚ), ?_⟩
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hfl hk0 ⊢; rw [div_eq_iff hk0]; linarith

private lemma fract_nat_add_one_mul_ne_one_sub {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Int.fract (((k + 1 : ℕ) : ℝ) * α) ≠ 1 - α := by
  intro h1
  have hf := Int.fract_add_floor (((k + 1 : ℕ) : ℝ) * α)
  have hfl : ((k + 2 : ℕ) : ℝ) * α = ((⌊((k + 1 : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℝ) := by
    push_cast at hf h1 ⊢; linarith
  refine hα ⟨((⌊((k + 1 : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℚ) / ((k + 2 : ℕ) : ℚ), ?_⟩
  have hk0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hfl hk0 ⊢; rw [div_eq_iff hk0]; linarith

private lemma fract_add_eps_eq {u ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : Int.fract u + ε < 1) :
    Int.fract (u + ε) = Int.fract u + ε := by
  refine Int.fract_eq_iff.mpr ⟨by linarith [Int.fract_nonneg u], hε1, ⟨⌊u⌋, ?_⟩⟩
  linarith [Int.fract_add_floor u]

private lemma fract_sub_eps_eq {u ε : ℝ} (hε0 : 0 ≤ Int.fract u - ε) (hε1 : 0 ≤ ε) :
    Int.fract (u - ε) = Int.fract u - ε := by
  refine Int.fract_eq_iff.mpr ⟨hε0, by linarith [Int.fract_lt_one u], ⟨⌊u⌋, ?_⟩⟩
  linarith [Int.fract_add_floor u]

/-- Exercise `exo:sturmian_rotation` (4): every finite prefix of `wRotation α α` is left-special
when `α ∈ (0, 1) \ ℚ`. -/
theorem forall_prefixWord_isLeftSpecial_wRotation_self {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (n : ℕ) :
    IsLeftSpecial (wRotation α α) (prefixWord (wRotation α α) n) := by
  let gap : ℕ → ℝ := fun k ↦
    let r := Int.fract (((k + 1 : ℕ) : ℝ) * α)
    min r (min (1 - r) |r - (1 - α)|)
  have hgap_pos : ∀ k : ℕ, 0 < gap k := fun k ↦ by
    dsimp only [gap]
    have h0 : 0 < Int.fract (((k + 1 : ℕ) : ℝ) * α) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (fract_nat_add_one_mul_ne_zero hα_irr k))
    have h1 : 0 < 1 - Int.fract (((k + 1 : ℕ) : ℝ) * α) :=
      sub_pos.mpr (Int.fract_lt_one _)
    have h2 : 0 < |Int.fract (((k + 1 : ℕ) : ℝ) * α) - (1 - α)| :=
      abs_pos.mpr (sub_ne_zero.mpr (fract_nat_add_one_mul_ne_one_sub hα_irr k))
    exact lt_min h0 (lt_min h1 h2)
  let S : Finset ℝ := insert (min α (1 - α)) ((Finset.range n).image gap)
  have hS_ne : S.Nonempty := ⟨min α (1 - α), Finset.mem_insert_self _ _⟩
  set δ : ℝ := min (1 / 2) (S.min' hS_ne)
  have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦ by
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨k, -, rfl⟩
    · exact lt_min hα.1 (sub_pos.mpr hα.2)
    · exact hgap_pos k
  have hδ_pos : 0 < δ := lt_min (by norm_num) (hS_pos _ (Finset.min'_mem S hS_ne))
  have hδ_le_alpha : δ ≤ α :=
    (min_le_right _ _).trans ((Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans
      (min_le_left _ _))
  have hδ_le_one_sub : δ ≤ 1 - α :=
    (min_le_right _ _).trans ((Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans
      (min_le_right _ _))
  have hδ_le_gap : ∀ k < n, δ ≤ gap k := fun k hk ↦
    (min_le_right _ _).trans
      (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap
        (Finset.mem_range.mpr hk))))
  rw [isLeftSpecial_fin2_iff]
  constructor
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_nat_fract_mem_Ioo hα_irr α 0 δ (le_refl 0) hδ_pos
      ((min_le_left (1 / 2) _).trans (by norm_num))
    set η : ℝ := Int.fract (α + (m : ℝ) * α)
    have hη_eq : η = Int.fract (((m + 1 : ℕ) : ℝ) * α) := by
      dsimp only [η]; congr 1; push_cast; ring
    refine ⟨m, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    rw [length_infSlice, List.length_cons, length_prefixWord] at hj
    rw [getElem_infSlice]
    cases j with
    | zero =>
      rw [Nat.add_zero, wRotation_apply]
      have hlt : Int.fract (α + (m : ℝ) * α) < 1 - α := by
        change η < 1 - α; linarith
      simp [hlt]
    | succ k =>
      have hk : k < n := by omega
      have hgk := hδ_le_gap k hk
      dsimp only [gap] at hgk
      set r := Int.fract (((k + 1 : ℕ) : ℝ) * α)
      have hsum : Int.fract (α + ((m + (k + 1) : ℕ) : ℝ) * α) = r + η := by
        have hcoe : Int.fract (α + ((m + (k + 1) : ℕ) : ℝ) * α) =
            Int.fract (((k + 1 : ℕ) : ℝ) * α + η) := by
          have hreal : α + ((m + (k + 1) : ℕ) : ℝ) * α =
              ((k + 1 : ℕ) : ℝ) * α + (((m + 1 : ℕ) : ℝ) * α) := by push_cast; ring
          rw [hreal, add_comm, ← Int.fract_add_floor (((m + 1 : ℕ) : ℝ) * α), ← hη_eq]
          rw [show (η + (⌊((m + 1 : ℕ) : ℝ) * α⌋ : ℝ)) + ((k + 1 : ℕ) : ℝ) * α =
              (((k + 1 : ℕ) : ℝ) * α + η) + (⌊((m + 1 : ℕ) : ℝ) * α⌋ : ℝ) by ring,
            Int.fract_add_intCast]
        rw [hcoe]
        exact fract_add_eps_eq hm_lo.le (by
          have := (hgk.trans (min_le_right _ _)).trans (min_le_left _ _); linarith)
      simp only [List.getElem_cons_succ, getElem_prefixWord, wRotation_apply, ← Nat.add_assoc]
      rw [show m + k + 1 = m + (k + 1) by omega, hsum,
        show α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring]
      change (if r + η < 1 - α then (0 : Fin 2) else 1) = if r < 1 - α then 0 else 1
      have hgap_abs : η < |r - (1 - α)| := by
        have := (hgk.trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      by_cases hr : r < 1 - α
      · rw [abs_of_neg (sub_neg.mpr hr)] at hgap_abs
        have hlt2 : r + η < 1 - α := by linarith
        simp [hr, hlt2]
      · have hr_gt : 1 - α < r :=
          lt_of_le_of_ne (not_lt.mp hr) (fract_nat_add_one_mul_ne_one_sub hα_irr k).symm
        have hgt2 : ¬ (r + η < 1 - α) := by linarith
        simp [hr, hgt2]
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_nat_fract_mem_Ioo hα_irr α (1 - δ) 1
      (by linarith [(min_le_left (1 / 2) _ : δ ≤ 1 / 2)]) (by linarith) (le_refl 1)
    set η : ℝ := 1 - Int.fract (α + (m : ℝ) * α)
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hη_lt : η < δ := by dsimp only [η]; linarith
    have hη_eq : η = 1 - Int.fract (((m + 1 : ℕ) : ℝ) * α) := by
      dsimp only [η]; congr 2; push_cast; ring
    refine ⟨m, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    rw [length_infSlice, List.length_cons, length_prefixWord] at hj
    rw [getElem_infSlice]
    cases j with
    | zero =>
      rw [Nat.add_zero, wRotation_apply]
      have hge : ¬ Int.fract (α + (m : ℝ) * α) < 1 - α := by linarith
      simp [hge]
    | succ k =>
      have hk : k < n := by omega
      have hgk := hδ_le_gap k hk
      dsimp only [gap] at hgk
      set r := Int.fract (((k + 1 : ℕ) : ℝ) * α)
      have hsum : Int.fract (α + ((m + (k + 1) : ℕ) : ℝ) * α) = r - η := by
        have hcoe : Int.fract (α + ((m + (k + 1) : ℕ) : ℝ) * α) =
            Int.fract (((k + 1 : ℕ) : ℝ) * α - η) := by
          have hf := Int.fract_add_floor (((m + 1 : ℕ) : ℝ) * α)
          have hreal : α + ((m + (k + 1) : ℕ) : ℝ) * α =
              (((k + 1 : ℕ) : ℝ) * α - η) + ((⌊((m + 1 : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℝ) := by
            rw [hη_eq]; push_cast at hf ⊢; linarith
          rw [hreal, Int.fract_add_intCast]
        rw [hcoe]
        exact fract_sub_eps_eq (by
          have : δ ≤ r := hgk.trans (min_le_left _ _); linarith) hη_pos.le
      simp only [List.getElem_cons_succ, getElem_prefixWord, wRotation_apply, ← Nat.add_assoc]
      rw [show m + k + 1 = m + (k + 1) by omega, hsum,
        show α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring]
      change (if r - η < 1 - α then (0 : Fin 2) else 1) = if r < 1 - α then 0 else 1
      have hgap_abs : η < |r - (1 - α)| := by
        have := (hgk.trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      by_cases hr : r < 1 - α
      · have hlt2 : r - η < 1 - α := by linarith
        simp [hr, hlt2]
      · have hr_gt : 1 - α < r :=
          lt_of_le_of_ne (not_lt.mp hr) (fract_nat_add_one_mul_ne_one_sub hα_irr k).symm
        rw [abs_of_pos (sub_pos.mpr hr_gt)] at hgap_abs
        have hge2 : ¬ (r - η < 1 - α) := by linarith
        simp [hr, hge2]

/-- Exercise `exo:sturmian_rotation` (5): for `α ∈ (0, 1) \ ℚ`, `wRotation α α` is a standard
Sturmian word. -/
theorem wRotation_self_isStandardSturmian {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    IsStandardSturmian (wRotation α α) :=
  (isStandardSturmian_iff_forall_prefixWord_isLeftSpecial (isSturmian_wRotation α hα hα_irr)).mpr
    (forall_prefixWord_isLeftSpecial_wRotation_self hα hα_irr)

/-- Helper for `rk:minimal_equiv_irratinality`: when `f₀ + f₁ = 1` and `f₁ ≠ 0`, `f₀ / f₁` is
irrational iff `f₁` is irrational. -/
theorem irrational_div_iff_irrational_of_add_eq_one {f₀ f₁ : ℝ} (hsum : f₀ + f₁ = 1)
    (hf₁ : f₁ ≠ 0) :
    Irrational (f₀ / f₁) ↔ Irrational f₁ := by
  have heq : f₀ / f₁ = f₁⁻¹ - 1 := by field_simp [hf₁]; linarith
  rw [heq]
  constructor
  · intro h ⟨q, hq⟩
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hf₁ hq.symm
    exact h ⟨q⁻¹ - 1, by push_cast; rw [← hq]⟩
  · intro h ⟨q, hq⟩
    have hq1 : q + 1 ≠ 0 := by
      intro h0
      have hinv : f₁⁻¹ = 0 := by linarith [show (q : ℝ) + 1 = 0 by exact_mod_cast h0]
      exact hf₁ (inv_eq_zero.mp hinv)
    refine h ⟨(q + 1)⁻¹, ?_⟩
    push_cast
    have hinv : f₁⁻¹ = (q : ℝ) + 1 := by linarith
    rw [← hinv, inv_inv]

/-- Remark `rk:minimal_equiv_irratinality` (frequency equivalence): if `w` has letter frequencies
summing to `1` with `0 < letterFreq w 1`, then `Irrational (letterFreq w 0 / letterFreq w 1)` iff
`Irrational (letterFreq w 1)`. -/
theorem irrational_freqRatio_iff_irrational_letterFreq_one {w : ℕ → Fin 2}
    (hfreq : HasLetterFreqs w) (hf1 : 0 < letterFreq w 1) :
    Irrational (letterFreq w 0 / letterFreq w 1) ↔ Irrational (letterFreq w 1) := by
  have hsum : letterFreq w 0 + letterFreq w 1 = 1 := by
    have hs := sum_eq_one_of_mem_subseqFreqLimitSet
      (show letterFreq w ∈ subseqFreqLimitSet w by
        rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hfreq]; exact Set.mem_singleton _)
    simpa [Fin.sum_univ_two] using hs
  exact irrational_div_iff_irrational_of_add_eq_one hsum hf1.ne'

/-- Exercise `exo:sturmian_rotation` (5) (uniqueness): every standard Sturmian word `w` equals
`wRotation (letterFreq w 1) (letterFreq w 1)`. -/
theorem eq_wRotation_self_of_isStandardSturmian {w : ℕ → Fin 2} (hw : IsStandardSturmian w) :
    w = wRotation (letterFreq w 1) (letterFreq w 1) := by
  have hst := hw.isSturmian
  set α : ℝ := letterFreq w 1
  have hsum : letterFreq w 0 + α = 1 := by
    have hs := sum_eq_one_of_mem_subseqFreqLimitSet
      (show letterFreq w ∈ subseqFreqLimitSet w by
        rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hst.hasLetterFreqs]
        exact Set.mem_singleton _)
    simpa [Fin.sum_univ_two, α] using hs
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨hst.letterFreq_pos 1, by linarith [hst.letterFreq_pos 0]⟩
  have hα_irr : Irrational α :=
    (irrational_freqRatio_iff_irrational_letterFreq_one hst.hasLetterFreqs hα.1).mp
      hst.irrational_freqRatio
  set w' := wRotation α α
  have hw'_std : IsStandardSturmian w' := wRotation_self_isStandardSturmian hα hα_irr
  have hrat' : letterFreq w' 0 / letterFreq w' 1 = letterFreq w 0 / α := by
    rw [(hasLetterFreq_wRotation_zero α hα).letterFreq_eq,
      (hasLetterFreq_wRotation_one α hα).letterFreq_eq, show 1 - α = letterFreq w 0 by linarith]
  obtain ⟨w₀, -, huniq⟩ := existsUnique_standardSturmian_freqRatio
    (div_pos (hst.letterFreq_pos 0) hα.1) hst.irrational_freqRatio
  exact (huniq w ⟨hw, rfl⟩).trans (huniq w' ⟨hw'_std, hrat'⟩).symm

end SturmianRotation

/-! ### 3. Orbit Injectivity, Non-Rotation Sturmians, and Dynamical Mirror Invariance -/

section NonRotationAndMirror

/-- Exercise `exo:all_rotations_are_sturmian` (1): for `α ∈ (0, 1) \ ℚ`, the map
`y ↦ wRotation y α` is injective on `[0, 1)`. -/
theorem wRotation_injective_on_Ico {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (hne : x ≠ y) :
    wRotation x α ≠ wRotation y α := by
  wlog hlt : x < y generalizing x y
  · exact (this hy hx hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  set δ : ℝ := y - x
  have hδ0 : 0 < δ := sub_pos.mpr hlt
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith [hx.1, hy.2]
  set a : ℝ := max 0 (1 - α - δ)
  set b : ℝ := min (1 - α) (1 - δ)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hab : a < b := lt_min
    (max_lt (sub_pos.mpr hα.2) (by linarith [hα.1, hδ0]))
    (max_lt (sub_pos.mpr hδ1) (by linarith [hα.1]))
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (by linarith [hα.1])
  obtain ⟨n, hna, hnb⟩ := exists_nat_fract_mem_Ioo hα_irr x a b ha0 hab hb1
  have hrx_lt : Int.fract (x + (n : ℝ) * α) < 1 - α :=
    hnb.trans_le (min_le_left _ _)
  have hrx_lt_d : Int.fract (x + (n : ℝ) * α) < 1 - δ :=
    hnb.trans_le (min_le_right _ _)
  have hry_eq : Int.fract (y + (n : ℝ) * α) = Int.fract (x + (n : ℝ) * α) + δ := by
    have hreal : y + (n : ℝ) * α =
        (Int.fract (x + (n : ℝ) * α) + δ) + (⌊x + (n : ℝ) * α⌋ : ℝ) := by
      dsimp only [δ]; linarith [Int.fract_add_floor (x + (n : ℝ) * α)]
    rw [hreal, Int.fract_add_intCast]
    exact Int.fract_eq_iff.mpr ⟨by linarith [Int.fract_nonneg (x + (n : ℝ) * α)],
      by linarith, ⟨0, by simp⟩⟩
  have hry_gt : 1 - α < Int.fract (y + (n : ℝ) * α) := by
    rw [hry_eq]; have := (le_max_right 0 (1 - α - δ)).trans_lt hna; linarith
  intro heq
  have hn := congrFun heq n
  rw [wRotation_apply, wRotation_apply] at hn
  simp only [hrx_lt, ↓reduceIte, not_lt.mpr hry_gt.le] at hn
  exact Fin.zero_ne_one hn

/-- Prepending a single letter `a` to an infinite word `w : ℕ → α`. -/
def consWord {α : Type*} (a : α) (w : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => w n

theorem consWord_def {α : Type*} (a : α) (w : ℕ → α) :
    consWord a w = fun n ↦ match n with | 0 => a | n + 1 => w n := by rfl

@[simp]
theorem consWord_zero {α : Type*} (a : α) (w : ℕ → α) : consWord a w 0 = a := by rfl

@[simp]
theorem consWord_succ {α : Type*} (a : α) (w : ℕ → α) (n : ℕ) :
    consWord a w (n + 1) = w n := by rfl

/-- Exercise `exo:all_rotations_are_sturmian` (2): for `α ∈ (0, 1) \ ℚ`, `2 · wRotation α α`
(encoded as `consWord 1 (wRotation α α)`) is Sturmian with letter frequency `α` for `1`, yet is
not of the form `wRotation y α` for any `y : ℝ`. -/
theorem cons_one_standardSturmian_not_wRotation {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    let w := consWord 1 (wRotation α α)
    IsSturmian w ∧ letterFreq w 1 = α ∧ ¬ ∃ y : ℝ, w = wRotation y α := by
  intro w
  set w₀ := wRotation α α
  have hw₀_st := isSturmian_wRotation α hα hα_irr
  have hw₀_std := wRotation_self_isStandardSturmian hα hα_irr
  have hfac : oneSidedWordFactors w = oneSidedWordFactors w₀ := by
    ext u
    constructor
    · rintro ⟨pos, hpos⟩
      cases pos with
      | zero =>
        cases u with
        | nil => exact ⟨0, by simp⟩
        | cons a v =>
          have hv : v = prefixWord w₀ v.length := by
            refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
            have hget := congrArg (·[j + 1]?) hpos
            rw [List.getElem?_eq_getElem (by simp [hj]),
              List.getElem?_eq_getElem (by simp [hj])] at hget
            simp only [getElem_infSlice, zero_add, List.getElem_cons_succ,
              Option.some.injEq] at hget
            dsimp only [w] at hget
            rw [getElem_prefixWord, ← hget, consWord_succ]
          have ha : a = 1 := by
            have h0 := congrArg (·[0]?) hpos
            rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h0
            simp only [getElem_infSlice, add_zero, List.getElem_cons_zero,
              Option.some.injEq] at h0
            exact h0.symm
          rw [ha, hv]
          exact (isLeftSpecial_fin2_iff.mp
            (forall_prefixWord_isLeftSpecial_wRotation_self hα hα_irr v.length)).2
      | succ k =>
        refine ⟨k, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
        rw [length_infSlice] at hj
        have hget := congrArg (·[j]?) hpos
        rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hj] at hget
        simp only [getElem_infSlice, Option.some.injEq] at hget
        rw [getElem_infSlice, ← hget, show k + 1 + j = (k + j) + 1 by omega]; rfl
    · rintro ⟨pos, hpos⟩
      refine ⟨pos + 1, List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
      rw [length_infSlice] at hj
      have hget := congrArg (·[j]?) hpos
      rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hj] at hget
      simp only [getElem_infSlice, Option.some.injEq] at hget
      dsimp only [w]
      rw [getElem_infSlice, show pos + 1 + j = (pos + j) + 1 by omega, consWord_succ]
      exact hget
  have hw_st : IsSturmian w := by
    rw [isSturmian_iff]
    intro n
    have hlang : oneSidedLanguageOfLength w n = oneSidedLanguageOfLength w₀ n := by
      ext u; simp only [mem_oneSidedLanguageOfLength_iff_factors, hfac]
    rw [oneSidedComplexity_def, hlang, ← oneSidedComplexity_def]
    exact isSturmian_iff.mp hw₀_st n
  have hfreq : letterFreq w 1 = α := by
    have hf1 : HasLetterFreq w 1 α := by
      rw [hasLetterFreq_iff, tendsto_iff_norm_sub_tendsto_zero]
      have hdiff : ∀ N : ℕ, 1 ≤ N →
          letterCountInPrefix w 1 N = 1 + letterCountInPrefix w₀ 1 (N - 1) := fun N hN ↦ by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
        rw [Nat.add_sub_cancel]
        rw [letterCountInPrefix_eq_count, letterCountInPrefix_eq_count,
          show M + 1 = 1 + M by omega, infSlice_add, infSlice_one, zero_add, List.count_append,
          List.count_singleton]
        have hslice : infSlice w 1 M = infSlice w₀ 0 M :=
          List.ext_getElem (by simp) fun j hj _ ↦ by
            simp only [getElem_infSlice, zero_add, show 1 + j = j + 1 by omega]; rfl
        rw [hslice]
        have hbeq : (w 0 == (1 : Fin 2)) = true := rfl
        simp only [hbeq, ↓reduceIte]
      have hrew : Tendsto (fun N : ℕ ↦ ‖((1 + letterCountInPrefix w₀ 1 (N - 1) : ℕ) : ℝ) /
          (N : ℝ) - α‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) +
            ((letterCountInPrefix w₀ 1 (N - 1) : ℝ) / ((N - 1 : ℕ) : ℝ)) *
              (((N - 1 : ℕ) : ℝ) / (N : ℝ))) atTop (𝓝 (0 + α * 1)) := by
          have hsub : Tendsto (fun N : ℕ ↦ (letterCountInPrefix w₀ 1 (N - 1) : ℝ) /
              ((N - 1 : ℕ) : ℝ)) atTop (𝓝 α) := by
            have := (hasLetterFreq_iff.mp (hasLetterFreq_wRotation_one α hα)).comp
              (tendsto_atTop_atTop.mpr fun B ↦ ⟨B + 1, fun m hm ↦ by omega⟩ :
                Tendsto (fun N : ℕ ↦ N - 1) atTop atTop)
            exact this
          have hrat : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
            have ht : Tendsto (fun N : ℕ ↦ 1 - (1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
            rw [sub_zero] at ht
            refine ht.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0]
          exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hsub.mul hrat)
        rw [mul_one, zero_add] at h1
        rw [tendsto_iff_norm_sub_tendsto_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN1 : (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        push_cast; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp [hN0, hN1]
      refine hrew.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hdiff N hN]
    exact hf1.letterFreq_eq
  refine ⟨hw_st, hfreq, ?_⟩
  rintro ⟨y, hy⟩
  set y' : ℝ := Int.fract y
  have hy'_Ico : y' ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hw_eq_y' : w = wRotation y' α := by
    rw [hy]; funext n
    simp only [wRotation_apply, y']
    have hfr : Int.fract (Int.fract y + (n : ℝ) * α) = Int.fract (y + (n : ℝ) * α) := by
      rw [show y + (n : ℝ) * α = (Int.fract y + (n : ℝ) * α) + (⌊y⌋ : ℝ) by
          linarith [Int.fract_add_floor y],
        Int.fract_add_intCast]
    rw [hfr]
  have hshift : wRotation (Int.fract (y' + α)) α = wRotation α α := by
    funext n
    have h1 : wRotation (Int.fract (y' + α)) α n = shiftWord 1 (wRotation y' α) n := by
      rw [shiftWord_apply, wRotation_apply, wRotation_apply]
      have hfr : Int.fract (Int.fract (y' + α) + (n : ℝ) * α) =
          Int.fract (y' + ((n + 1 : ℕ) : ℝ) * α) := by
        rw [show y' + ((n + 1 : ℕ) : ℝ) * α =
            (Int.fract (y' + α) + (n : ℝ) * α) + (⌊y' + α⌋ : ℝ) by
            push_cast; linarith [Int.fract_add_floor (y' + α)],
          Int.fract_add_intCast]
      rw [hfr]
    rw [h1, ← hw_eq_y']
    simp [w, shiftWord_apply, consWord_succ]
  have hy'_add : Int.fract (y' + α) = α := by
    by_contra hne
    exact wRotation_injective_on_Ico hα hα_irr
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨hα.1.le, hα.2⟩ hne hshift
  have hy'0 : y' = 0 := by
    have hfl : y' + α = α + (⌊y' + α⌋ : ℝ) := by
      linarith [Int.fract_add_floor (y' + α), hy'_add]
    have hfl_eq : (⌊y' + α⌋ : ℝ) = y' := by linarith
    have h0 : (0 : ℤ) ≤ ⌊y' + α⌋ := by
      exact_mod_cast (by linarith [hy'_Ico.1] : (0 : ℝ) ≤ (⌊y' + α⌋ : ℝ))
    have h1 : ⌊y' + α⌋ < 1 := by
      exact_mod_cast (by linarith [hy'_Ico.2] : (⌊y' + α⌋ : ℝ) < 1)
    have hfl0 : ⌊y' + α⌋ = 0 := by omega
    linarith [show (⌊y' + α⌋ : ℝ) = 0 by exact_mod_cast hfl0]
  have h0 := congrFun hw_eq_y' 0
  rw [hy'0, wRotation_apply] at h0
  simp only [Nat.cast_zero, zero_mul, add_zero, Int.fract_zero, w, consWord_zero,
    sub_pos.mpr hα.2, ↓reduceIte] at h0
  exact absurd h0 (by decide)

/-- Remark `rk:sturmian_neq_rotation`: for every irrational frequency `α ∈ (0, 1) \ ℚ`, only
countably many Sturmian words with frequency `α` for letter `1` fail to be of the form
`wRotation y α`. -/
theorem countable_sturmian_not_wRotation {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    Set.Countable {w : ℕ → Fin 2 |
      IsSturmian w ∧ letterFreq w 1 = α ∧ ¬ ∃ y : ℝ, w = wRotation y α} := by
  let g : ℤ → ℕ → Fin 2 := fun m k ↦
    if Dynamics.sturmianCircleLower α (m • (α : UnitAddCircle)) (-(k : ℤ)) then 1 else 0
  refine (Set.countable_range g).mono ?_
  rintro w ⟨hw, hfreq, hnot⟩
  obtain ⟨w₁, ⟨hw₁_std, hfac₁⟩, -⟩ := existsUnique_standardSturmian_same_factors hw
  have hw₁_rot : w₁ = wRotation (letterFreq w₁ 1) (letterFreq w₁ 1) :=
    eq_wRotation_self_of_isStandardSturmian hw₁_std
  have hβ_pos : 0 < letterFreq w₁ 1 := hw₁_std.isSturmian.letterFreq_pos 1
  have hβ_lt1 : letterFreq w₁ 1 < 1 := by
    have hs := sum_eq_one_of_mem_subseqFreqLimitSet
      (show letterFreq w₁ ∈ subseqFreqLimitSet w₁ by
        rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hw₁_std.isSturmian.hasLetterFreqs]
        exact Set.mem_singleton _)
    rw [Fin.sum_univ_two] at hs
    linarith [hw₁_std.isSturmian.letterFreq_pos 0]
  have hβ : letterFreq w₁ 1 ∈ Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_lt1⟩
  have hfreq_eq : α = letterFreq w₁ 1 := by
    have hw_f : HasLetterFreq w 1 (letterFreq w₁ 1) := by
      rw [hasLetterFreq_iff, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hpref_mem : prefixWord w N ∈ oneSidedWordFactors w₁ := by
        rw [← hfac₁]; exact ⟨0, by rw [length_prefixWord, prefixWord_def]⟩
      obtain ⟨j, hj⟩ := hpref_mem
      rw [length_prefixWord, hw₁_rot] at hj
      have hcnt_eq : letterCountInPrefix w 1 N =
          (infSlice (wRotation (letterFreq w₁ 1) (letterFreq w₁ 1)) j N).count (1 : Fin 2) := by
        rw [letterCountInPrefix_eq_count, ← prefixWord_def, hj]
      have hbound := abs_count_one_sub_mul_le hβ (letterFreq w₁ 1) j N
      rw [Real.norm_eq_abs, hcnt_eq, show
          ((infSlice (wRotation (letterFreq w₁ 1) (letterFreq w₁ 1)) j N).count 1 : ℝ) / (N : ℝ) -
            letterFreq w₁ 1 =
          (((infSlice (wRotation (letterFreq w₁ 1) (letterFreq w₁ 1)) j N).count 1 : ℝ) -
            (N : ℝ) * letterFreq w₁ 1) / (N : ℝ) by field_simp [hNR.ne'],
        abs_div, abs_of_pos hNR]
      exact div_le_div_of_nonneg_right hbound hNR.le
    exact hfreq.symm.trans hw_f.letterFreq_eq
  rw [← hfreq_eq] at hw₁_rot
  have hfac_eq : oneSidedWordFactors w = oneSidedWordFactors (wRotation α α) := by
    rwa [← hw₁_rot]
  have hseq : ∀ N : ℕ, ∃ y : ℤ → Bool, y ∈ Dynamics.sturmianSubshift α ∧
      ∀ k ≤ N, y (-(k : ℤ)) = decide (w k = 1) := fun N ↦ by
    have hmem : prefixWord w (N + 1) ∈ oneSidedWordFactors (wRotation α α) := by
      rw [← hfac_eq]; exact ⟨0, by rw [length_prefixWord, prefixWord_def]⟩
    obtain ⟨i, hi⟩ := hmem
    rw [length_prefixWord] at hi
    let z₀ : ℤ → Bool := Dynamics.sturmianUpperSeq α (-α)
    have hz₀ : z₀ ∈ Dynamics.sturmianSubshift α :=
      Dynamics.sturmianUpperSeq_mem_sturmianSubshift hα hα_irr (-α)
    refine ⟨shift (-((i : ℤ))) z₀, (Dynamics.sturmianSubshift α).mapsTo (-((i : ℤ))) hz₀,
      fun k hk ↦ ?_⟩
    rw [shift_apply]
    have hget := congrArg (·[k]?) hi
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by rw [length_prefixWord]; omega)] at hget
    simp only [getElem_infSlice, getElem_prefixWord, Option.some.injEq] at hget
    have hidx : (-(i : ℤ)) + (-(k : ℤ)) = -((i + k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]
    have hrot := wRotation_eq_sturmianUpperSeq hα α (i + k)
    have hwk : w k = if z₀ (-((i + k : ℕ) : ℤ)) then 1 else 0 := hget.symm.trans hrot
    rw [hwk]
    cases z₀ (-((i + k : ℕ) : ℤ)) <;> decide
  choose ys hys hy_eq using hseq
  have hcomp : IsCompact (Dynamics.sturmianSubshift α : Set (ℤ → Bool)) :=
    (Dynamics.sturmianSubshift α).isClosed.isCompact
  obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hys
  have hz_eq : ∀ k : ℕ, w k = if z (-(k : ℤ)) then 1 else 0 := fun k ↦ by
    have hlimk : Tendsto (fun n ↦ ys (φ n) (-(k : ℤ))) atTop (𝓝 (z (-(k : ℤ)))) :=
      (continuous_apply (-(k : ℤ))).continuousAt.tendsto.comp hφ_lim
    rw [nhds_discrete, tendsto_pure] at hlimk
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlimk
    let M := max N k
    have hk_le : k ≤ φ M := (le_max_right N k).trans (hφ_mono.id_le M)
    have hzk : z (-(k : ℤ)) = ys (φ M) (-(k : ℤ)) := (hN M (le_max_left N k)).symm
    rw [hzk, hy_eq (φ M) k hk_le]
    rcases fin2_cases (w k) with hwk | hwk <;> simp [hwk]
  have hrange := (Dynamics.sturmianSubshift_eq_range_union hα hα_irr) ▸ hz_mem
  have hnot_upper : ∀ t : AddCircle (1 : ℝ), z ≠ Dynamics.sturmianCircleUpper α t := by
    intro t hzt
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (-t)
    have hneg_y : ((-y : ℝ) : AddCircle (1 : ℝ)) = t := by
      rw [AddCircle.coe_neg, hy, neg_neg]
    apply hnot
    refine ⟨y, funext fun k ↦ ?_⟩
    rw [hz_eq k, hzt, ← hneg_y, Dynamics.sturmianCircleUpper_coe,
      wRotation_eq_sturmianUpperSeq hα y k]
  rcases hrange with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht_zm : t ∈ AddSubgroup.zmultiples (α : AddCircle (1 : ℝ)) := by
      by_contra ht_not
      exact hnot_upper t (ht.symm.trans
        (Dynamics.sturmianCircleLower_eq_upper_of_not_mem_zmultiples ht_not))
    obtain ⟨m, hm⟩ := ht_zm
    refine ⟨m, funext fun k ↦ ?_⟩
    rw [hz_eq k, ← ht, ← hm]
  · exact absurd ht.symm (hnot_upper t)

/-- Exercise L926(1) (dynamical proof via circle rotation): for any Sturmian word `w` and
factor `u ∈ L(w)`, `u.reverse ∈ L(w)`. -/
theorem mem_factors_reverse_of_isSturmian_dynamical {w : ℕ → Fin 2} (hw : IsSturmian w)
    {u : List (Fin 2)} (hu : u ∈ oneSidedWordFactors w) :
    u.reverse ∈ oneSidedWordFactors w := by
  obtain ⟨w₀, ⟨hw₀_std, hfac⟩, -⟩ := existsUnique_standardSturmian_same_factors hw
  have hw₀_st := hw₀_std.isSturmian
  set α : ℝ := letterFreq w₀ 1
  have hsum : letterFreq w₀ 0 + α = 1 := by
    have hs := sum_eq_one_of_mem_subseqFreqLimitSet
      (show letterFreq w₀ ∈ subseqFreqLimitSet w₀ by
        rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hw₀_st.hasLetterFreqs]
        exact Set.mem_singleton _)
    simpa [Fin.sum_univ_two, α] using hs
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨hw₀_st.letterFreq_pos 1, by linarith [hw₀_st.letterFreq_pos 0]⟩
  have hα_irr : Irrational α :=
    (irrational_freqRatio_iff_irrational_letterFreq_one hw₀_st.hasLetterFreqs hα.1).mp
      hw₀_st.irrational_freqRatio
  have hw₀_eq : w₀ = wRotation α α := eq_wRotation_self_of_isStandardSturmian hw₀_std
  rw [hfac, hw₀_eq] at hu ⊢
  obtain ⟨pos, hpos⟩ := hu
  rcases Nat.eq_zero_or_pos u.length with hlen0 | hlen_pos
  · rw [List.length_eq_zero_iff.mp hlen0, List.reverse_nil]; exact ⟨0, by simp⟩
  set m : ℕ := u.length
  let z₀ : ℝ := Int.fract (1 - α - ((pos + m : ℕ) : ℝ) * α)
  let s : ℕ → ℝ := fun k ↦ Int.fract (z₀ + (k : ℝ) * α)
  have hs_ne0 : ∀ k < m, s k ≠ 0 := fun k hk h0 ↦ by
    let j : ℕ := m - 1 - k
    have hnat : pos + m = (pos + j + 1) + k := by omega
    have hmul : ((pos + m : ℕ) : ℝ) * α = ((pos + j + 1 : ℕ) : ℝ) * α + (k : ℝ) * α := by
      rw [hnat, Nat.cast_add, add_mul]
    have hcoe : Int.fract (z₀ + (k : ℝ) * α) =
        Int.fract (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) := by
      have hreal : z₀ + (k : ℝ) * α = (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) -
          (⌊1 - α - ((pos + m : ℕ) : ℝ) * α⌋ : ℝ) := by
        dsimp only [z₀]
        have hf := Int.fract_add_floor (1 - α - ((pos + m : ℕ) : ℝ) * α)
        linarith
      rw [hreal, sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast]
    change Int.fract (z₀ + (k : ℝ) * α) = 0 at h0
    rw [hcoe] at h0
    have hfl : 1 - α - ((pos + j + 1 : ℕ) : ℝ) * α =
        (⌊1 - α - ((pos + j + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
      linarith [Int.fract_add_floor (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α)]
    refine hα_irr ⟨((1 - ⌊1 - α - ((pos + j + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℚ) /
        ((pos + j + 2 : ℕ) : ℚ), ?_⟩
    have hd : ((pos + j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hfl hd ⊢; rw [div_eq_iff hd]; linarith
  have hs_ne_one_sub : ∀ k < m, s k ≠ 1 - α := fun k hk h1 ↦ by
    let j : ℕ := m - 1 - k
    have hnat : pos + m = (pos + j + 1) + k := by omega
    have hmul : ((pos + m : ℕ) : ℝ) * α = ((pos + j + 1 : ℕ) : ℝ) * α + (k : ℝ) * α := by
      rw [hnat, Nat.cast_add, add_mul]
    have hcoe : Int.fract (z₀ + (k : ℝ) * α) =
        Int.fract (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) := by
      have hreal : z₀ + (k : ℝ) * α = (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) -
          (⌊1 - α - ((pos + m : ℕ) : ℝ) * α⌋ : ℝ) := by
        dsimp only [z₀]
        have hf := Int.fract_add_floor (1 - α - ((pos + m : ℕ) : ℝ) * α)
        linarith
      rw [hreal, sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast]
    change Int.fract (z₀ + (k : ℝ) * α) = 1 - α at h1
    rw [hcoe] at h1
    have hfl : 1 - α - ((pos + j + 1 : ℕ) : ℝ) * α =
        1 - α + (⌊1 - α - ((pos + j + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
      linarith [Int.fract_add_floor (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α)]
    refine hα_irr ⟨((-⌊1 - α - ((pos + j + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℚ) /
        ((pos + j + 1 : ℕ) : ℚ), ?_⟩
    have hd : ((pos + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hfl hd ⊢; rw [div_eq_iff hd]; linarith
  let gap : ℕ → ℝ := fun k ↦ min (1 - s k) |s k - (1 - α)|
  have hgap_pos : ∀ k ∈ Finset.range m, 0 < gap k := fun k hk ↦ by
    have hkm := Finset.mem_range.mp hk
    exact lt_min (sub_pos.mpr (Int.fract_lt_one _))
      (abs_pos.mpr (sub_ne_zero.mpr (hs_ne_one_sub k hkm)))
  let S : Finset ℝ := insert (1 - z₀) ((Finset.range m).image gap)
  have hS_ne : S.Nonempty := ⟨1 - z₀, Finset.mem_insert_self _ _⟩
  set δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    have hm_S : ∀ x ∈ S, 0 < x := fun x hx ↦ by
      rw [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨k, hk, rfl⟩
      · exact sub_pos.mpr (Int.fract_lt_one _)
      · exact hgap_pos k hk
    exact hm_S _ (Finset.min'_mem S hS_ne)
  have hδ_le_z0 : δ ≤ 1 - z₀ := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  obtain ⟨N, hN_lo, hN_hi⟩ := exists_nat_fract_mem_Ioo hα_irr α z₀ (z₀ + δ)
    (Int.fract_nonneg _) (by linarith) (by linarith)
  set η : ℝ := Int.fract (α + (N : ℝ) * α) - z₀
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_lt : η < δ := by dsimp only [η]; linarith
  refine ⟨N, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
  rw [length_infSlice, List.length_reverse] at hk
  have hkm : k < m := hk
  let j : ℕ := m - 1 - k
  have hjm : j < m := by omega
  have hnat : pos + m = (pos + j + 1) + k := by omega
  have hmul : ((pos + m : ℕ) : ℝ) * α = ((pos + j + 1 : ℕ) : ℝ) * α + (k : ℝ) * α := by
    rw [hnat, Nat.cast_add, add_mul]
  have hgk : δ ≤ gap k :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap
      (Finset.mem_range.mpr hkm)))
  have hs_sum : Int.fract (α + ((N + k : ℕ) : ℝ) * α) = s k + η := by
    have hreal : α + ((N + k : ℕ) : ℝ) * α =
        (z₀ + (k : ℝ) * α + η) + (⌊α + (N : ℝ) * α⌋ : ℝ) := by
      dsimp only [η]
      have hf := Int.fract_add_floor (α + (N : ℝ) * α)
      push_cast; linarith
    have hfr1 : Int.fract (z₀ + (k : ℝ) * α + η) = s k + η :=
      fract_add_eps_eq hη_pos.le (by
        have := hgk.trans (min_le_left _ _); linarith)
    rw [hreal, Int.fract_add_intCast, hfr1]
  have hs_eq_rev : s k = Int.fract (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) := by
    dsimp only [s, z₀]
    have hreal : Int.fract (1 - α - ((pos + m : ℕ) : ℝ) * α) + (k : ℝ) * α =
        (1 - α - ((pos + j + 1 : ℕ) : ℝ) * α) -
          (⌊1 - α - ((pos + m : ℕ) : ℝ) * α⌋ : ℝ) := by
      have hf := Int.fract_add_floor (1 - α - ((pos + m : ℕ) : ℝ) * α)
      linarith
    rw [hreal, sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast]
  set r := Int.fract (((pos + j + 1 : ℕ) : ℝ) * α)
  have hr_pos : 0 < r :=
    lt_of_le_of_ne (Int.fract_nonneg _)
      (Ne.symm (fract_nat_add_one_mul_ne_zero hα_irr (pos + j)))
  have hr_lt1 : r < 1 := Int.fract_lt_one _
  have hr_ne : r ≠ 1 - α := fract_nat_add_one_mul_ne_one_sub hα_irr (pos + j)
  have hget_u : u[j] = wRotation α α (pos + j) := by
    have hget := congrArg (·[j]?) hpos
    rw [List.getElem?_eq_getElem (by simp [m, hjm]), List.getElem?_eq_getElem hjm] at hget
    simp only [getElem_infSlice, Option.some.injEq] at hget
    exact hget.symm
  rw [getElem_infSlice, List.getElem_reverse]
  change wRotation α α (N + k) = u[j]
  rw [hget_u, wRotation_apply, wRotation_apply, hs_sum]
  have hpos_j : α + ((pos + j : ℕ) : ℝ) * α = ((pos + j + 1 : ℕ) : ℝ) * α := by
    push_cast; ring
  rw [hpos_j]
  change (if s k + η < 1 - α then (0 : Fin 2) else 1) = if r < 1 - α then 0 else 1
  have hs_abs : η < |s k - (1 - α)| := (hgk.trans (min_le_right _ _)).trans_lt' hη_lt
  by_cases hlt_r : r < 1 - α
  · have hs_val : s k = 1 - α - r := by
      rw [hs_eq_rev]
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hr_pos, hα.1],
        ⟨-⌊((pos + j + 1 : ℕ) : ℝ) * α⌋, ?_⟩⟩
      rw [Int.cast_neg]; linarith [Int.fract_add_floor (((pos + j + 1 : ℕ) : ℝ) * α)]
    have hs_lt : s k < 1 - α := by linarith
    rw [abs_of_neg (sub_neg.mpr hs_lt)] at hs_abs
    have hsη_lt : s k + η < 1 - α := by linarith
    simp [hlt_r, hsη_lt]
  · have hr_gt : 1 - α < r := lt_of_le_of_ne (not_lt.mp hlt_r) hr_ne.symm
    have hs_val : s k = 2 - α - r := by
      rw [hs_eq_rev]
      refine Int.fract_eq_iff.mpr ⟨by linarith [hr_lt1, hα.2], by linarith [hr_gt],
        ⟨-⌊((pos + j + 1 : ℕ) : ℝ) * α⌋ - 1, ?_⟩⟩
      rw [Int.cast_sub, Int.cast_neg, Int.cast_one]
      linarith [Int.fract_add_floor (((pos + j + 1 : ℕ) : ℝ) * α)]
    have hs_gt : 1 - α < s k := by linarith
    have hsη_gt : ¬ (s k + η < 1 - α) := by linarith
    simp [hlt_r, hsη_gt]

end NonRotationAndMirror

end Papers.arxiv_2603_07816
