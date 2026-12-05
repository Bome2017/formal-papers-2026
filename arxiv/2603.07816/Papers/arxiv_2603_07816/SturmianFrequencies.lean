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

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Combinatorics.Words.FibonacciWord
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_07816.ContinuedFractions
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianRenorm

import PaperLib.Combinatorics.Words.InfiniteWord
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2603_07816.MorseHedlund

/-!
# Sturmian Letter Frequencies, Continued Fractions, and the Fibonacci Word

Formalizes the second half of Chapter 1, Section 3.3 of Mélodie Andrieu's lecture notes *Infinite
Words with very Low Factor Complexity: an introduction to Combinatorics on Words*
(`arXiv:2603.07816`, lines 437–451 and 506–589 of `Valpo_Lecture.tex`) under standard Lean axioms.

## Main declarations

* Frequencies & continued fractions (`exo:not_one_half`, `th:connection_CF`):
  `IsSturmian.subseqFreq_pos_and_lt`, `IsSturmian.subseqFreq_ne_half`,
  `IsSturmian.subseqFreq_renormLetter`, `IsSturmian.hasLetterFreqs`, `IsSturmian.letterFreq_pos`,
  `IsSturmian.letterFreq_ne_half`, `IsSturmian.posCFQuot_freqRatio_eq_runLengthSeq`,
  `IsSturmian.irrational_freqRatio`, `IsSturmian.freqRatio_eq_infEvalInt`,
  `IsSturmian.rationallyIndependent_letterFreq`.
* Fibonacci word (`ex:fibo_derivations`, `ex:fibonacci_frequencies`): `fiboWord`, `fiboWord_def`,
  `fiboWord_apply`, `sturmianTypeOne_fiboWord`, `exo_resubstitute_part1_fibo`,
  `sturmianRenorm_fiboWord`, `sturmianRenorm_sq_fiboWord`, `sturmianRenormType_fiboWord`,
  `runLengthSeq_fiboWord`, `hasLetterFreq_fiboWord_one`, `hasLetterFreq_fiboWord_zero`,
  `hasLetterFreqs_fiboWord`, `letterFreq_fiboWord_ratio`.

## Source correspondence

Lines 437–451 and 506–589 of `Valpo_Lecture.tex`: `ex:fibo_derivations` (L437–451),
`th:connection_CF` (L506–583), `ex:fibonacci_frequencies` (L521–523), and
`exo:not_one_half` (L586–588).

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Exercise `exo:not_one_half` and Theorem `th:connection_CF` -/

section ConnectionCF

private lemma letterCountInPrefix_fin2 (w : ℕ → Fin 2) (a : Fin 2) (n : ℕ) :
    letterCountInPrefix w a n = (prefixWord w n).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixWord_succ, List.count_append, List.count_singleton]; by_cases h : w n = a
    · rw [letterCountInPrefix_succ_of_eq h, ih]; simp [h]
    · rw [letterCountInPrefix_succ_of_ne h, ih]; simp [h]

private lemma letterCountInPrefix_add_fin2 (w : ℕ → Fin 2) (a : Fin 2) (m k : ℕ) :
    letterCountInPrefix w a (m + k) = letterCountInPrefix w a m + (infSlice w m k).count a := by
  rw [letterCountInPrefix_fin2, letterCountInPrefix_fin2, prefixWord_def, prefixWord_def,
    infSlice_add, Nat.zero_add, List.count_append]

private lemma letterCountInPrefix_add_sub_fin2 (w : ℕ → Fin 2) (i : Fin 2) (n : ℕ) :
    letterCountInPrefix w i n + letterCountInPrefix w (1 - i) n = n := by
  have hsum := sum_letterCountInPrefix w n; rw [Fin.sum_univ_two] at hsum
  fin_cases i <;> [exact hsum; simpa [add_comm] using hsum]

private def adjPairCount (i : Fin 2) : List (Fin 2) → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if a = i ∧ b = i then 1 else 0) + adjPairCount i (b :: rest)

private lemma adjPairCount_append_ge (i : Fin 2) (l₁ l₂ : List (Fin 2)) :
    adjPairCount i l₁ + adjPairCount i l₂ ≤ adjPairCount i (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp [adjPairCount]
  | cons a rest ih =>
    cases rest with
    | nil => cases l₂ <;> simp [adjPairCount]
    | cons b r => simp only [List.cons_append, adjPairCount] at ih ⊢; omega

private lemma one_le_adjPairCount_of_exists (i : Fin 2) :
    ∀ (l : List (Fin 2)) (t : ℕ) (ht : t + 1 < l.length), l[t] = i → l[t + 1] = i →
      1 ≤ adjPairCount i l
  | [], _, ht, _, _ | [_], _, ht, _, _ => by simp at ht
  | _ :: _ :: _, 0, _, h0, h1 => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1; simp [adjPairCount, h0, h1]
  | _ :: b :: rest, t + 1, ht, h0, h1 => by
    have := one_le_adjPairCount_of_exists i (b :: rest) t (Nat.lt_of_succ_lt_succ ht) h0 h1
    simp only [adjPairCount]; omega

private lemma count_sub_add_adjPairCount_le (i : Fin 2) :
    ∀ (l : List (Fin 2)),
      (∀ (t : ℕ) (ht : t + 1 < l.length), ¬ (l[t] = 1 - i ∧ l[t + 1] = 1 - i)) →
      l.count (1 - i) + adjPairCount i l ≤ l.count i + if l.head? = some (1 - i) then 1 else 0
  | [], _ => by simp [adjPairCount]
  | [a], _ => by fin_cases i <;> fin_cases a <;> decide
  | a :: b :: rest, hno => by
    have ih := count_sub_add_adjPairCount_le i (b :: rest) fun t ht ↦
      hno (t + 1) (by simp only [List.length_cons] at ht ⊢; omega)
    have h01 := hno 0 (by simp); simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [adjPairCount] at h01 ih ⊢ <;> omega

private lemma subseq_lower_bound_of_div (F : ℕ → ℝ) {φ : ℕ → ℕ} {L C : ℝ} {N : ℕ}
    (hN : 0 < N) (hφ : StrictMono φ)
    (hlim : Tendsto (fun l ↦ F (φ l) / (φ l : ℝ)) atTop (𝓝 L))
    (hbound : ∀ n, ((n / N : ℕ) : ℝ) ≤ F n + C) : (1 : ℝ) / (N : ℝ) ≤ L := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine le_of_tendsto_of_tendsto (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / (N : ℝ))).sub
      ((tendsto_one_div_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (C + 1))) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hφ_le := hφ.id_le l
  dsimp only [id_eq] at hφ_le
  have hφR : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : (φ l : ℝ) ≤ ((φ l / N : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) := by
    exact_mod_cast (by have := Nat.div_add_mod (φ l) N; have := Nat.mod_lt (φ l) hN; nlinarith :
      φ l ≤ (φ l / N) * N + N)
  have hR2 : (φ l : ℝ) / (N : ℝ) ≤ ((φ l / N : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ hNR]; linarith
  have hR3 := hbound (φ l); rw [le_div_iff₀ hφR]
  have hR4 : (((N : ℝ)⁻¹) - (C + 1) * ((φ l : ℝ)⁻¹)) * (φ l : ℝ) =
      (φ l : ℝ) / (N : ℝ) - (C + 1) := by field_simp [hNR.ne', hφR.ne']
  linarith

/-- Exercise `exo:not_one_half` (sharp subsequential-limit form): for any Sturmian word `w` of type
`i = sturmianTypeBit w`, every subsequential frequency limit `f ∈ subseqFreqLimitSet w` satisfies
`0 < f (1 - i) < f i`. -/
theorem IsSturmian.subseqFreq_pos_and_lt {w : ℕ → Fin 2} (hw : IsSturmian w)
    {f : Fin 2 → ℝ} (hf : f ∈ subseqFreqLimitSet w) :
    0 < f (1 - sturmianTypeBit w) ∧ f (1 - sturmianTypeBit w) < f (sturmianTypeBit w) := by
  set i := sturmianTypeBit w; have hno := hw.double_one_sub_typeBit_not_mem_factors
  obtain ⟨φ, hφ, hlim⟩ := mem_subseqFreqLimitSet_iff.mp hf; refine ⟨?_, ?_⟩
  · obtain ⟨G, hG_pos, hG⟩ := letter_bounded_gaps hw (1 - i)
    have hq_le : ∀ q, q ≤ letterCountInPrefix w (1 - i) (q * G) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, letterCountInPrefix_add_fin2]; obtain ⟨k, hk1, hk2, hk3⟩ := hG (q * G)
        have : 1 ≤ (infSlice w (q * G) G).count (1 - i) := List.count_pos_iff.mpr
          (List.mem_iff_getElem.mpr ⟨k - q * G, by simp; omega, by
            rw [getElem_infSlice, Nat.add_sub_cancel' hk1, hk3]⟩); omega
    exact lt_of_lt_of_le (by positivity) (subseq_lower_bound_of_div
      (fun n ↦ (letterCountInPrefix w (1 - i) n : ℝ)) (C := 0) hG_pos hφ (hlim (1 - i)) fun n ↦ by
        rw [add_zero]; exact_mod_cast (by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.div_mul_le_self n G)
          have := hq_le (n / G); conv_rhs => rw [hd, letterCountInPrefix_add_fin2]
          omega : n / G ≤ letterCountInPrefix w (1 - i) n))
  · obtain ⟨R, hR⟩ := hw.isUniformlyRecurrent [i, i] hw.double_typeBit_mem_factors
    have : 2 ≤ R := by obtain ⟨k, -, hk2, -⟩ := hR 0; simp at hk2; omega
    let N : ℕ := 2 * R
    have hblk : ∀ pos, (infSlice w pos N).count (1 - i) + 1 ≤ (infSlice w pos N).count i :=
      fun pos ↦ by
        have hadj : ∀ p, 1 ≤ adjPairCount i (infSlice w p R) := fun p ↦ by
          obtain ⟨k, hk1, hk2, hk3⟩ := hR p
          rw [List.length_cons, List.length_singleton] at hk2 hk3; rw [infSlice_two] at hk3
          exact one_le_adjPairCount_of_exists i _ (k - p) (by simp; omega)
            (by rw [getElem_infSlice, Nat.add_sub_cancel' hk1]; exact (List.cons.inj hk3).1)
            (by rw [getElem_infSlice, show p + (k - p + 1) = k + 1 by omega]
                exact (List.cons.inj (List.cons.inj hk3).2).1)
        have hsplit : infSlice w pos N = infSlice w pos R ++ infSlice w (pos + R) R := by
          rw [← infSlice_add]; congr 1; omega
        have : 2 ≤ adjPairCount i (infSlice w pos N) := by
          rw [hsplit]; have := hadj pos; have := hadj (pos + R)
          have := adjPairCount_append_ge i (infSlice w pos R) (infSlice w (pos + R) R); omega
        have hcnt := count_sub_add_adjPairCount_le i (infSlice w pos N) fun t _ ↦ by
          rw [getElem_infSlice, getElem_infSlice, ← Nat.add_assoc]
          exact no_adj_of_not_mem_factors hno (pos + t)
        split_ifs at hcnt <;> omega
    have hq_diff : ∀ q, letterCountInPrefix w (1 - i) (q * N) + q ≤
        letterCountInPrefix w i (q * N) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, letterCountInPrefix_add_fin2, letterCountInPrefix_add_fin2]
        have := hblk (q * N); omega
    have hlb : (1 : ℝ) / (N : ℝ) ≤ f i - f (1 - i) := subseq_lower_bound_of_div
      (fun n ↦ (letterCountInPrefix w i n : ℝ) - (letterCountInPrefix w (1 - i) n : ℝ))
      (C := 1) (by omega) hφ (by simpa [sub_div] using (hlim i).sub (hlim (1 - i))) fun n ↦ by
        have hdiv : (n / N) * N + n % N = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n N
        have hi_add := letterCountInPrefix_add_fin2 w i ((n / N) * N) (n % N)
        have hj_add := letterCountInPrefix_add_fin2 w (1 - i) ((n / N) * N) (n % N)
        rw [hdiv] at hi_add hj_add; have := hq_diff (n / N)
        have h2 := count_sub_add_adjPairCount_le i (infSlice w ((n / N) * N) (n % N)) fun t _ ↦ by
          rw [getElem_infSlice, getElem_infSlice, ← Nat.add_assoc]
          exact no_adj_of_not_mem_factors hno _
        have hR : (letterCountInPrefix w (1 - i) n : ℝ) + ((n / N : ℕ) : ℝ) ≤
            (letterCountInPrefix w i n : ℝ) + 1 := by
          exact_mod_cast (by split_ifs at h2 <;> omega :
            letterCountInPrefix w (1 - i) n + n / N ≤ letterCountInPrefix w i n + 1)
        linarith
    linarith [show (0 : ℝ) < (1 : ℝ) / (N : ℝ) by positivity]

/-- Exercise `exo:not_one_half` (subsequential form): no subsequential frequency limit of a
Sturmian word takes the value `1 / 2`. -/
theorem IsSturmian.subseqFreq_ne_half {w : ℕ → Fin 2} (hw : IsSturmian w)
    {f : Fin 2 → ℝ} (hf : f ∈ subseqFreqLimitSet w) (a : Fin 2) : f a ≠ 1 / 2 := by
  have hs : f 0 + f 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_subseqFreqLimitSet hf
  have hlt := (hw.subseqFreq_pos_and_lt hf).2
  have hsum : f (sturmianTypeBit w) + f (1 - sturmianTypeBit w) = 1 := by
    generalize sturmianTypeBit w = i at *
    fin_cases i <;> [simpa using hs; simpa [add_comm] using hs]
  rcases fin2_eq_or_eq_one_sub (sturmianTypeBit w) a with rfl | rfl <;> linarith

private lemma count_substList_sigmaBit_self (i : Fin 2) (u : List (Fin 2)) :
    (substList (sigmaBit i) u).count i = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.count_append, ih, List.length_cons]
    fin_cases i <;> fin_cases a <;> simp <;> omega

private lemma count_substList_sigmaBit_sub (i : Fin 2) (u : List (Fin 2)) :
    (substList (sigmaBit i) u).count (1 - i) = u.count (1 - i) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.count_append, ih, List.count_cons]
    fin_cases i <;> fin_cases a <;> simp <;> omega

private lemma exists_strictMono_subseq_of_tendsto_atTop {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ StrictMono (u ∘ θ) := by
  classical
  have hstep : ∀ k, ∃ N, ∀ m ≥ N, k < u m := fun k ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hu (k + 1)
    exact ⟨N, fun m hm ↦ by have := hN m hm; omega⟩
  let θ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (Nat.find (hstep (u prev)))
  exact ⟨θ, strictMono_nat_of_lt_succ fun _ ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    strictMono_nat_of_lt_succ fun n ↦ Nat.find_spec (hstep (u (θ n))) _ (le_max_right _ _)⟩

private lemma tendsto_div_of_abs_sub_le {a b φ : ℕ → ℕ} {L C : ℝ} (hφ : StrictMono φ)
    (hb : Tendsto (fun l ↦ (b l : ℝ) / (φ l : ℝ)) atTop (𝓝 L))
    (hclose : ∀ᶠ l in atTop, |(a l : ℝ) - (b l : ℝ)| ≤ C) :
    Tendsto (fun l ↦ (a l : ℝ) / (φ l : ℝ)) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun l ↦ (a l : ℝ) / (φ l : ℝ) - (b l : ℝ) / (φ l : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [mul_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul C)
    filter_upwards [hclose, eventually_ge_atTop 1] with l hcl hl
    have hφ_le := hφ.id_le l
    dsimp only [id_eq] at hφ_le
    have hφR : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]; rw [← sub_div, abs_div, abs_of_pos hφR, mul_one_div]
    exact div_le_div_of_nonneg_right hcl hφR.le
  simpa using hdiff.add hb

private lemma tendsto_complement_freq {w : ℕ → Fin 2} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (i : Fin 2) {L : ℝ}
    (h : Tendsto (fun l ↦ (letterCountInPrefix w (1 - i) (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun l ↦ (letterCountInPrefix w i (φ l) : ℝ) / (φ l : ℝ)) atTop (𝓝 (1 - L)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hφ_le := hφ.id_le l
  dsimp only [id_eq] at hφ_le
  have hφ0 : (φ l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (letterCountInPrefix w i (φ l) : ℝ) +
      (letterCountInPrefix w (1 - i) (φ l) : ℝ) = (φ l : ℝ) := by
    exact_mod_cast letterCountInPrefix_add_sub_fin2 w i (φ l)
  field_simp [hφ0]; linarith

private lemma abs_natCast_sub_le {x y c : ℕ} (h1 : y ≤ x) (h2 : x ≤ y + c) :
    |(x : ℝ) - (y : ℝ)| ≤ (c : ℝ) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have : (y : ℝ) ≤ x := Nat.cast_le.mpr h1; linarith
  · have : (x : ℝ) ≤ (y : ℝ) + c := by exact_mod_cast h2
    linarith

private lemma subseqFreq_renormLetter_aux {w : ℕ → Fin 2} {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) {f : Fin 2 → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) (hf_sub_pos : 0 < f (1 - i)) (hf_lt : f (1 - i) < f i) :
    let f' : Fin 2 → ℝ := fun a ↦ if a = i then (f i - f (1 - i)) / f i else f (1 - i) / f i
    f' ∈ subseqFreqLimitSet (renormLetter i w) ∧ f' i / f' (1 - i) = f i / f (1 - i) - 1 := by
  dsimp only; have hf_i_pos : 0 < f i := hf_sub_pos.trans hf_lt
  obtain ⟨φ, hφ, hlim⟩ := mem_subseqFreqLimitSet_iff.mp hf; let d : ℕ := if w 0 = i then 0 else 1
  have hcnt_i : ∀ m, letterCountInPrefix w i (renormPos i w m + 1) + d = m + 1 := fun m ↦ by
    have h1 := congrArg (List.count i) (substList_prefixWord_renormLetter hno m)
    rw [count_substList_sigmaBit_self, length_prefixWord, List.count_append,
      ← letterCountInPrefix_fin2] at h1
    by_cases h0 : w 0 = i <;> simp only [d, h0, ↓reduceIte, List.count_nil, List.count_singleton,
      beq_self_eq_true, Nat.zero_add] at h1 ⊢ <;> omega
  have hcnt_sub : ∀ m, letterCountInPrefix w (1 - i) (renormPos i w m + 1) =
      letterCountInPrefix (renormLetter i w) (1 - i) (m + 1) := fun m ↦ by
    have h1 := congrArg (List.count (1 - i)) (substList_prefixWord_renormLetter hno m)
    rw [count_substList_sigmaBit_sub, List.count_append, ← letterCountInPrefix_fin2,
      ← letterCountInPrefix_fin2] at h1
    by_cases h0 : w 0 = i
    · simp only [h0, ↓reduceIte, List.count_nil, Nat.zero_add] at h1; exact h1.symm
    · simp only [h0, ↓reduceIte, List.count_singleton,
        beq_eq_false_iff_ne.mpr (fin2_ne_one_sub i).symm, Bool.false_eq_true, Nat.zero_add] at h1
      exact h1.symm
  classical let idx : ℕ → ℕ := fun n ↦ (exists_renormPos_ge_le_succ i w (n - 1)).choose
  have hidx : ∀ n, n - 1 ≤ renormPos i w (idx n) ∧ renormPos i w (idx n) ≤ (n - 1) + 1 :=
    fun n ↦ (exists_renormPos_ge_le_succ i w (n - 1)).choose_spec
  have hcnt_close : ∀ a n, 1 ≤ n →
      letterCountInPrefix w a n ≤ letterCountInPrefix w a (renormPos i w (idx n) + 1) ∧
        letterCountInPrefix w a (renormPos i w (idx n) + 1) ≤ letterCountInPrefix w a n + 1 := by
    intro a n hn; have ⟨_, _⟩ := hidx n
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (show n ≤ renormPos i w (idx n) + 1 by omega)
    rw [hδ, letterCountInPrefix_add_fin2]
    have := List.count_le_length (a := a) (l := infSlice w n δ); rw [length_infSlice] at this; omega
  let ψ₀ : ℕ → ℕ := fun l ↦ idx (φ l) + 1
  have hψ_ratio : Tendsto (fun l ↦ (ψ₀ l : ℝ) / (φ l : ℝ)) atTop (𝓝 (f i)) := by
    refine tendsto_div_of_abs_sub_le (C := 2) hφ (hlim i) ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hφ_le := hφ.id_le l
    dsimp only [id_eq] at hφ_le
    have hψ0 : ψ₀ l = idx (φ l) + 1 := rfl
    have ⟨_, _⟩ := hcnt_close i (φ l) (by omega)
    have := hcnt_i (idx (φ l)); have : d ≤ 1 := by simp only [d]; split_ifs <;> omega
    exact_mod_cast abs_natCast_sub_le (c := 2) (by omega) (by omega)
  have hψ_top : Tendsto ψ₀ atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    have hev := (hψ_ratio.eventually (lt_mem_nhds (half_lt_self hf_i_pos))).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop (Nat.ceil ((B : ℝ) / (f i / 2)) + 1)))
    obtain ⟨L, hL⟩ := eventually_atTop.mp hev; refine ⟨L, fun l hl ↦ ?_⟩; obtain ⟨h1, h2⟩ := hL l hl
    have hφR : (0 : ℝ) < (φ l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (f i / 2) * (φ l : ℝ) < (ψ₀ l : ℝ) := by rwa [lt_div_iff₀ hφR] at h1
    have hceil : (B : ℝ) / (f i / 2) ≤ (φ l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((B : ℝ) / (f i / 2)) ≤ φ l by omega))
    have hB : (B : ℝ) ≤ (f i / 2) * (φ l : ℝ) := by
      rwa [div_le_iff₀ (half_pos hf_i_pos), mul_comm] at hceil
    exact_mod_cast (hB.trans_lt hmul).le
  obtain ⟨θ, hθ, hψ_mono⟩ := exists_strictMono_subseq_of_tendsto_atTop hψ_top
  have hsub_num : Tendsto (fun l ↦
      (letterCountInPrefix (renormLetter i w) (1 - i) (ψ₀ (θ l)) : ℝ) / (φ (θ l) : ℝ))
      atTop (𝓝 (f (1 - i))) := by
    refine tendsto_div_of_abs_sub_le (C := 1) (hφ.comp hθ)
      ((hlim (1 - i)).comp hθ.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hφθ_le := (hφ.comp hθ).id_le l
    dsimp only [id_eq, Function.comp_apply] at hφθ_le
    have hψ0 : ψ₀ (θ l) = idx (φ (θ l)) + 1 := rfl
    have ⟨_, _⟩ := hcnt_close (1 - i) (φ (θ l)) (by omega)
    have hsub_eq := hcnt_sub (idx (φ (θ l)))
    rw [← hψ0] at hsub_eq
    exact_mod_cast abs_natCast_sub_le (c := 1) (by omega) (by omega)
  have hlim_sub : Tendsto (fun l ↦
      (letterCountInPrefix (renormLetter i w) (1 - i) (ψ₀ (θ l)) : ℝ) / (ψ₀ (θ l) : ℝ))
      atTop (𝓝 (f (1 - i) / f i)) := by
    refine (hsub_num.div (hψ_ratio.comp hθ.tendsto_atTop) hf_i_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hφθ_le := (hφ.comp hθ).id_le l
    dsimp only [id_eq, Function.comp_apply] at hφθ_le
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _
  have hlim_i : Tendsto (fun l ↦
      (letterCountInPrefix (renormLetter i w) i (ψ₀ (θ l)) : ℝ) / (ψ₀ (θ l) : ℝ))
      atTop (𝓝 ((f i - f (1 - i)) / f i)) := by
    rw [show (f i - f (1 - i)) / f i = 1 - f (1 - i) / f i by field_simp [hf_i_pos.ne']]
    exact tendsto_complement_freq hψ_mono i hlim_sub
  refine ⟨mem_subseqFreqLimitSet_iff.mpr ⟨ψ₀ ∘ θ, hψ_mono, fun a ↦ ?_⟩, ?_⟩
  · rcases fin2_eq_or_eq_one_sub i a with rfl | rfl
    · simpa using hlim_i
    · simpa [fin2_ne_one_sub i] using hlim_sub
  · simp only [↓reduceIte, fin2_ne_one_sub i, div_div_div_cancel_right₀ hf_i_pos.ne', sub_div]
    rw [div_self hf_sub_pos.ne']

/-- Renormalization frequency-ratio law on subsequential limits: if `w` is Sturmian of type
`i = sturmianTypeBit w` and `f ∈ subseqFreqLimitSet w`, then the transformed frequency vector
`f'(i) = (f i - f (1 - i)) / f i`, `f'(1 - i) = f (1 - i) / f i` belongs to
`subseqFreqLimitSet (renormLetter i w)` and satisfies `f' i / f' (1 - i) = f i / f (1 - i) - 1`. -/
theorem IsSturmian.subseqFreq_renormLetter {w : ℕ → Fin 2} (hw : IsSturmian w)
    {f : Fin 2 → ℝ} (hf : f ∈ subseqFreqLimitSet w) :
    let i := sturmianTypeBit w
    let f' : Fin 2 → ℝ := fun a ↦ if a = i then (f i - f (1 - i)) / f i else f (1 - i) / f i
    f' ∈ subseqFreqLimitSet (arxiv_2603_07816.renormLetter i w) ∧
      f' i / f' (1 - i) = f i / f (1 - i) - 1 :=
  subseqFreq_renormLetter_aux hw.double_one_sub_typeBit_not_mem_factors hf
    (hw.subseqFreq_pos_and_lt hf).1 (hw.subseqFreq_pos_and_lt hf).2

private lemma subseqFreq_iterate_run {z : ℕ → Fin 2} (hz : IsSturmian z) {i : Fin 2} {m : ℕ}
    (hrun : ∀ r < m, sturmianRenormType z r = i)
    {g : Fin 2 → ℝ} (hg : g ∈ subseqFreqLimitSet z) :
    ∃ g' ∈ subseqFreqLimitSet (sturmianRenorm^[m] z),
      g' i / g' (1 - i) = g i / g (1 - i) - (m : ℝ) := by
  induction m with
  | zero => exact ⟨g, hg, by simp⟩
  | succ m ih =>
    obtain ⟨gm, hgm, hrat⟩ := ih fun r hr ↦ hrun r (by omega)
    have htb : sturmianTypeBit (sturmianRenorm^[m] z) = i := by
      rw [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add]; exact hrun m (by omega)
    obtain ⟨hmem, hstep⟩ := (hz.sturmianRenorm_iterate m).subseqFreq_renormLetter hgm
    rw [Function.iterate_succ_apply', sturmianRenorm_eq_renormLetter, htb]
    simp only [htb, ↓reduceIte, fin2_ne_one_sub i] at hmem hstep
    exact ⟨_, hmem, by simp only [↓reduceIte, fin2_ne_one_sub i]; push_cast; linarith⟩

private lemma subseqFreq_runBlock_step {w : ℕ → Fin 2} (hw : IsSturmian w) (k : ℕ)
    {g : Fin 2 → ℝ}
    (hg : g ∈ subseqFreqLimitSet (sturmianRenorm^[runBoundary (sturmianRenormType w) k] w)) :
    ∃ g' ∈ subseqFreqLimitSet (sturmianRenorm^[runBoundary (sturmianRenormType w) (k + 1)] w),
      g' (runBlockLetter k) / g' (1 - runBlockLetter k) =
        g (runBlockLetter k) / g (1 - runBlockLetter k) -
          (runLengthSeq (sturmianRenormType w) k : ℝ) ∧
      0 < g' (runBlockLetter k) / g' (1 - runBlockLetter k) ∧
      g' (runBlockLetter k) / g' (1 - runBlockLetter k) < 1 := by
  have hle := (runBoundary_mem_of_frequently hw.renormType_frequently k).1
  have hrun : ∀ r < runLengthSeq (sturmianRenormType w) k,
      sturmianRenormType (sturmianRenorm^[runBoundary (sturmianRenormType w) k] w) r =
        runBlockLetter k := fun r hr ↦ by
    rw [sturmianRenormType_iterate, Nat.add_comm]; rw [runLengthSeq_def] at hr; by_contra hne
    have : runBoundary (sturmianRenormType w) (k + 1) ≤
        runBoundary (sturmianRenormType w) k + r := by
      rw [runBoundary_succ]; exact Nat.sInf_le ⟨by omega, hne⟩
    omega
  obtain ⟨g', hg', hrat⟩ := subseqFreq_iterate_run (hw.sturmianRenorm_iterate _) hrun hg
  have hwk1 : sturmianRenorm^[runLengthSeq (sturmianRenormType w) k]
      (sturmianRenorm^[runBoundary (sturmianRenormType w) k] w) =
      sturmianRenorm^[runBoundary (sturmianRenormType w) (k + 1)] w := by
    rw [← Function.iterate_add_apply, runLengthSeq_def, Nat.sub_add_cancel hle]
  rw [hwk1] at hg'
  have htb1 : sturmianTypeBit (sturmianRenorm^[runBoundary (sturmianRenormType w) (k + 1)] w) =
      1 - runBlockLetter k := by
    rw [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add,
      runBoundary_apply_succ_of_frequently hw.renormType_frequently k, runBlockLetter_succ]
  have ⟨hpos, hlt⟩ := (hw.sturmianRenorm_iterate _).subseqFreq_pos_and_lt hg'
  rw [htb1, fin2_one_sub_one_sub] at hpos hlt
  exact ⟨g', hg', hrat, div_pos hpos (hpos.trans hlt), (div_lt_one (hpos.trans hlt)).mpr hlt⟩

private lemma posCFQuot_subseqFreq_block {w : ℕ → Fin 2} (hw : IsSturmian w) :
    ∀ (n k : ℕ) (g : Fin 2 → ℝ),
      g ∈ subseqFreqLimitSet (sturmianRenorm^[runBoundary (sturmianRenormType w) k] w) →
      posCFQuot (g (runBlockLetter k) / g (1 - runBlockLetter k)) n =
        runLengthSeq (sturmianRenormType w) (k + n) := fun n ↦ by
  induction n with
  | zero =>
    intro k g hg; obtain ⟨g', -, hrat, hpos, hlt⟩ := subseqFreq_runBlock_step hw k hg
    rw [posCFQuot_zero, Nat.add_zero, Nat.floor_eq_iff (by linarith)]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    intro k g hg; obtain ⟨g', hg', hrat, hpos, hlt⟩ := subseqFreq_runBlock_step hw k hg
    have hfl : ⌊g (runBlockLetter k) / g (1 - runBlockLetter k)⌋ =
        (runLengthSeq (sturmianRenormType w) k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract (g (runBlockLetter k) / g (1 - runBlockLetter k)) =
        g' (runBlockLetter k) / g' (1 - runBlockLetter k) := by
      rw [Int.fract, hfl]; push_cast; linarith
    have hinv : (Int.fract (g (runBlockLetter k) / g (1 - runBlockLetter k)))⁻¹ =
        g' (runBlockLetter (k + 1)) / g' (1 - runBlockLetter (k + 1)) := by
      rw [hfr, inv_div, runBlockLetter_succ, fin2_one_sub_one_sub]
    rw [← posCFQuot_inv_fract, hinv, show k + (n + 1) = (k + 1) + n by omega]
    exact ih (k + 1) g' hg'

private lemma subseqFreq_pos_of_mem {w : ℕ → Fin 2} (hw : IsSturmian w)
    {f : Fin 2 → ℝ} (hf : f ∈ subseqFreqLimitSet w) (a : Fin 2) : 0 < f a := by
  have ⟨h1, h2⟩ := hw.subseqFreq_pos_and_lt hf
  rcases fin2_eq_or_eq_one_sub (sturmianTypeBit w) a with rfl | rfl <;> linarith

private lemma pos_and_irrational_of_mem_subseqFreqLimitSet {w : ℕ → Fin 2} (hw : IsSturmian w)
    {f : Fin 2 → ℝ} (hf : f ∈ subseqFreqLimitSet w) :
    0 < f 0 / f 1 ∧ Irrational (f 0 / f 1) ∧
      ∀ n, posCFQuot (f 0 / f 1) n = runLengthSeq (sturmianRenormType w) n := by
  have hpos := div_pos (subseqFreq_pos_of_mem hw hf 0) (subseqFreq_pos_of_mem hw hf 1)
  have hcf : ∀ n, posCFQuot (f 0 / f 1) n = runLengthSeq (sturmianRenormType w) n := fun n ↦ by
    simpa [runBlockLetter_zero] using
      posCFQuot_subseqFreq_block hw n 0 f (by simpa [runBoundary_zero] using hf)
  refine ⟨hpos, ?_, hcf⟩
  rintro ⟨q, hq⟩; obtain ⟨N, hN⟩ := (cfDigit_eventually_zero_iff_rat hpos).mpr ⟨q, hq⟩
  have hz := hN N le_rfl; rw [hcf] at hz
  have := hw.one_le_runLengthSeq (k := N + 1) (by omega); omega

private lemma subseqFreqLimitSet_subsingleton {w : ℕ → Fin 2} (hw : IsSturmian w) :
    (subseqFreqLimitSet w).Subsingleton := fun f₁ hf₁ f₂ hf₂ ↦ by
  have ⟨hp1, hi1, hcf1⟩ := pos_and_irrational_of_mem_subseqFreqLimitSet hw hf₁
  have ⟨hp2, hi2, hcf2⟩ := pos_and_irrational_of_mem_subseqFreqLimitSet hw hf₂
  let x₁ : {x : ℝ // 0 < x ∧ Irrational x} := ⟨f₁ 0 / f₁ 1, hp1, hi1⟩
  let x₂ : {x : ℝ // 0 < x ∧ Irrational x} := ⟨f₂ 0 / f₂ 1, hp2, hi2⟩
  have hx : x₁ = x₂ := posIrratCFEquiv.injective (Prod.ext
    (by rw [posIrratCFEquiv_apply_fst_eq_posCFQuot, posIrratCFEquiv_apply_fst_eq_posCFQuot]
        exact (hcf1 0).trans (hcf2 0).symm)
    (funext fun k ↦ PNat.eq
      (by rw [posIrratCFEquiv_apply_snd_eq_posCFQuot, posIrratCFEquiv_apply_snd_eq_posCFQuot]
          exact (hcf1 (k + 1)).trans (hcf2 (k + 1)).symm)))
  have hrat : f₁ 0 / f₁ 1 = f₂ 0 / f₂ 1 := congrArg Subtype.val hx
  have hs1 : f₁ 0 + f₁ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_subseqFreqLimitSet hf₁
  have hs2 : f₂ 0 + f₂ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_subseqFreqLimitSet hf₂
  rw [div_eq_div_iff (subseqFreq_pos_of_mem hw hf₁ 1).ne'
    (subseqFreq_pos_of_mem hw hf₂ 1).ne'] at hrat
  have h1 : f₁ 0 * f₂ 1 + f₁ 1 * f₂ 1 = f₂ 1 := by rw [← add_mul, hs1, one_mul]
  have h2 : f₂ 0 * f₁ 1 + f₁ 1 * f₂ 1 = f₁ 1 := by
    rw [mul_comm (f₁ 1) (f₂ 1), ← add_mul, hs2, one_mul]
  have hf1_eq : f₁ 1 = f₂ 1 := by linarith
  funext a; fin_cases a <;> [change f₁ 0 = f₂ 0; exact hf1_eq]; linarith

private lemma hasLetterFreqs_of_subseqFreqLimitSet_subsingleton {α : Type*} [Finite α]
    {w : ℕ → α} (hsub : (subseqFreqLimitSet w).Subsingleton) : HasLetterFreqs w := by
  obtain ⟨f, hf⟩ := subseqFreqLimitSet_nonempty w
  let u : ℕ → α → ℝ := fun n a ↦ (letterCountInPrefix w a n : ℝ) / (n : ℝ)
  have hlim : Tendsto u atTop (𝓝 f) := by
    by_contra hnot; rw [tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨U, hU_open, hfU, hfreq⟩ := hnot
    have hex : ∀ N, ∃ n ≥ N, u n ∉ U := fun N ↦ by
      by_contra! hall; exact hfreq (eventually_atTop.mpr ⟨N, hall⟩)
    classical
    let φ : ℕ → ℕ := Nat.rec (Nat.find (hex 1)) fun _ prev ↦ Nat.find (hex (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.find_spec (hex (φ n + 1))).1
    have hφ_notU : ∀ l, u (φ l) ∉ U := fun l ↦ by
      cases l with
      | zero => exact (Nat.find_spec (hex 1)).2
      | succ l => exact (Nat.find_spec (hex (φ l + 1))).2
    have hmem : ∀ l, u (φ l) ∈ Set.univ.pi (fun _ : α ↦ Set.Icc (0 : ℝ) 1) := fun l a _ ↦
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast letterCountInPrefix_le w a (φ l))
        (Nat.cast_nonneg _)⟩
    obtain ⟨g, -, ψ, hψ, hg_lim⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hmem
    have hg_mem : g ∈ subseqFreqLimitSet w := mem_subseqFreqLimitSet_iff.mpr
      ⟨φ ∘ ψ, hφ_mono.comp hψ, fun a ↦ (tendsto_pi_nhds.mp hg_lim) a⟩
    rw [hsub hg_mem hf] at hg_lim
    obtain ⟨L, hL⟩ := eventually_atTop.mp (hg_lim.eventually (hU_open.mem_nhds hfU))
    exact hφ_notU (ψ L) (hL L le_rfl)
  rw [hasLetterFreqs_iff]; exact fun a ↦ ⟨f a, hasLetterFreq_iff.mpr ((tendsto_pi_nhds.mp hlim) a)⟩

/-- Theorem `th:connection_CF` (i): every Sturmian word admits asymptotic letter frequencies. -/
theorem IsSturmian.hasLetterFreqs {w : ℕ → Fin 2} (hw : IsSturmian w) : HasLetterFreqs w :=
  hasLetterFreqs_of_subseqFreqLimitSet_subsingleton (subseqFreqLimitSet_subsingleton hw)

private lemma letterFreq_mem_subseqFreqLimitSet {w : ℕ → Fin 2} (hw : IsSturmian w) :
    letterFreq w ∈ subseqFreqLimitSet w := by
  rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hw.hasLetterFreqs]
  exact Set.mem_singleton _

/-- Every letter frequency of a Sturmian word on `Fin 2` is strictly positive. -/
theorem IsSturmian.letterFreq_pos {w : ℕ → Fin 2} (hw : IsSturmian w) (a : Fin 2) :
    0 < letterFreq w a := subseqFreq_pos_of_mem hw (letterFreq_mem_subseqFreqLimitSet hw) a

/-- Exercise `exo:not_one_half`: no Sturmian word has letter frequency `1 / 2`. -/
theorem IsSturmian.letterFreq_ne_half {w : ℕ → Fin 2} (hw : IsSturmian w) (a : Fin 2) :
    letterFreq w a ≠ 1 / 2 := hw.subseqFreq_ne_half (letterFreq_mem_subseqFreqLimitSet hw) a

/-- Theorem `th:connection_CF` (ii): the continued-fraction partial quotients of `f_1 / f_2`
coincide with the run-length sequence `(b_k)` of `w`. -/
theorem IsSturmian.posCFQuot_freqRatio_eq_runLengthSeq {w : ℕ → Fin 2} (hw : IsSturmian w)
    (k : ℕ) :
    posCFQuot (letterFreq w 0 / letterFreq w 1) k = runLengthSeq (sturmianRenormType w) k :=
  (pos_and_irrational_of_mem_subseqFreqLimitSet hw (letterFreq_mem_subseqFreqLimitSet hw)).2.2 k

/-- Theorem `th:connection_CF` (iii): the frequency ratio `f_1 / f_2` of a Sturmian word is
irrational. -/
theorem IsSturmian.irrational_freqRatio {w : ℕ → Fin 2} (hw : IsSturmian w) :
    Irrational (letterFreq w 0 / letterFreq w 1) :=
  (pos_and_irrational_of_mem_subseqFreqLimitSet hw (letterFreq_mem_subseqFreqLimitSet hw)).2.1

/-- Theorem `th:connection_CF` (ii) (infinite continued-fraction evaluation form):
`f_1 / f_2 = [b_0; b_1, b_2, ...]`. -/
theorem IsSturmian.freqRatio_eq_infEvalInt {w : ℕ → Fin 2} (hw : IsSturmian w) :
    letterFreq w 0 / letterFreq w 1 = GenContFract.infEvalInt
      (runLengthSeq (sturmianRenormType w) 0 : ℤ) (runLengthSeq (sturmianRenormType w)) := by
  rw [← infEval_posCFQuot_eq (div_pos (hw.letterFreq_pos 0) (hw.letterFreq_pos 1)).le
    hw.irrational_freqRatio, GenContFract.infEval_def,
    funext hw.posCFQuot_freqRatio_eq_runLengthSeq]

/-- The letter frequencies of any Sturmian word on `Fin 2` are `ℚ`-linearly independent. -/
theorem IsSturmian.rationallyIndependent_letterFreq {w : ℕ → Fin 2} (hw : IsSturmian w) :
    AreRationallyIndependent (letterFreq w) := by
  rw [areRationallyIndependent_iff, Fintype.linearIndependent_iff]; intro c hsum
  rw [Fin.sum_univ_two] at hsum
  have hcomb : (c 0 : ℝ) * letterFreq w 0 + (c 1 : ℝ) * letterFreq w 1 = 0 := by
    simpa [Rat.smul_def] using hsum
  have hc0 : c 0 = 0 := by
    by_contra hne; apply hw.irrational_freqRatio; refine ⟨-c 1 / c 0, ?_⟩
    push_cast; rw [div_eq_div_iff (Rat.cast_ne_zero.mpr hne) (hw.letterFreq_pos 1).ne']; linarith
  have hc1 : c 1 = 0 := by
    rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hcomb
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right (hw.letterFreq_pos 1).ne')
  intro a; fin_cases a <;> assumption

end ConnectionCF

/-! ### 2. Examples `ex:fibo_derivations` and `ex:fibonacci_frequencies` -/

section FibonacciExamples

/-- The Fibonacci word `1211212112112...` encoded on `Fin 2` (`0 = 1`, `1 = 2`) from
`List.fibonacciWord`. -/
def fiboWord (n : ℕ) : Fin 2 := if List.fibonacciWord n then 1 else 0

/-- Definitional expansion of `fiboWord`. -/
theorem fiboWord_def : fiboWord = fun n ↦ if List.fibonacciWord n then 1 else 0 := by rfl

@[simp]
theorem fiboWord_apply (n : ℕ) :
    fiboWord n = if List.fibonacciWord n then 1 else 0 := by rfl

/-- The Fibonacci word is of Sturmian type `1` (`[0, 0] ∈ L(fiboWord)`). -/
theorem sturmianTypeOne_fiboWord : sturmianTypeOne fiboWord := by
  rw [sturmianTypeOne_iff]; exact ⟨2, by
    rw [List.length_cons, List.length_singleton, infSlice_two, fiboWord_apply, fiboWord_apply,
      List.fibonacciWord_two, List.fibonacciWord_three]; rfl⟩

/-- Exercise `exo:resubstitute` (1) (paper hint): `S(w_fibo) ≠ σ₁(R₁(S(w_fibo)))`. -/
theorem exo_resubstitute_part1_fibo :
    shiftWord 1 fiboWord ≠
      substInf sigma1 sigma1_ne_nil (renormLetter 0 (shiftWord 1 fiboWord)) := by
  intro heq; have h0 := congrFun heq 0
  rw [shiftWord_apply, Nat.zero_add, fiboWord_apply, List.fibonacciWord_one,
    ← substInf_congr (sigmaBit_ne_nil 0) sigma1_ne_nil sigmaBit_zero, substInf_sigmaBit_zero] at h0
  exact (by decide : (1 : Fin 2) ≠ 0) (by simp at h0)

private def fiboSubstFin2 : Fin 2 → List (Fin 2)
  | 0 => [0, 1] | 1 => [0]

private lemma map_fibonacciSubst : ∀ ω : List Bool,
    (List.fibonacciSubst ω).map (if · then (1 : Fin 2) else 0) =
      substList fiboSubstFin2 (ω.map (if · then (1 : Fin 2) else 0))
  | [] => (substList_nil _).symm
  | b :: ω => by
    cases b <;> simp [List.fibonacciSubst_cons, substList_cons, fiboSubstFin2, map_fibonacciSubst ω]

private lemma substList_fiboSubst_prefix (n : ℕ) :
    substList fiboSubstFin2 (prefixWord fiboWord (Nat.fib (n + 2))) =
      prefixWord fiboWord (Nat.fib (n + 3)) := by
  have hpre : ∀ m, prefixWord fiboWord m =
      (List.ofFn (fun i : Fin m ↦ List.fibonacciWord i)).map (if · then (1 : Fin 2) else 0) :=
    fun m ↦ List.ext_getElem (by simp) fun j hj _ ↦ by
      rw [length_prefixWord] at hj; simp [getElem_prefixWord, fiboWord_apply]
  rw [hpre, hpre, ← map_fibonacciSubst, List.fibonacciSubst_ofFn_fibonacciWord]

private lemma substInf_sigma1_sigma2_fiboWord :
    substInf sigma1 sigma1_ne_nil (substInf sigma2 sigma2_ne_nil fiboWord) = fiboWord := by
  have hcomp : (fun a ↦ substList sigma1 (sigma2 a)) =
      (fun a ↦ substList fiboSubstFin2 (fiboSubstFin2 a)) :=
    funext fun a ↦ by fin_cases a <;> simp [fiboSubstFin2]
  have hsq : ∀ n, substList (fun a ↦ substList sigma1 (sigma2 a))
      (prefixWord fiboWord (Nat.fib (n + 2))) = prefixWord fiboWord (Nat.fib (n + 4)) := fun n ↦ by
    rw [hcomp, ← substList_comp, substList_fiboSubst_prefix n, substList_fiboSubst_prefix (n + 1)]
  rw [substInf_substInf]; funext n
  have hlt_fib : ∀ n, n < Nat.fib (n + 2) := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      have hfib : Nat.fib (n + 2) < Nat.fib (n + 1 + 2) :=
        Nat.fib_add_two_strictMono (show n < n + 1 by omega)
      omega
  have hlen : n < (substList (fun a ↦ substList sigma1 (sigma2 a))
      (prefixWord fiboWord (Nat.fib (n + 2)))).length := by
    rw [hsq n, length_prefixWord]
    have := hlt_fib n; have := Nat.fib_mono (show n + 2 ≤ n + 4 by omega); omega
  rw [substInf_eq_getElem _ fiboWord hlen]; simp only [hsq n, getElem_prefixWord]

private lemma substList_sigmaBit_no_adj (i : Fin 2) (u : List (Fin 2)) (t : ℕ) :
    ¬ ((substList (sigmaBit i) u)[t]? = some (1 - i) ∧
      (substList (sigmaBit i) u)[t + 1]? = some (1 - i)) := by
  induction u generalizing t with
  | nil => simp
  | cons a u ih =>
    rcases fin2_eq_or_eq_one_sub i a with rfl | rfl
    · rw [substList_cons, sigmaBit_self, List.singleton_append]
      cases t with
      | zero => rintro ⟨h0, -⟩; exact fin2_ne_one_sub _ (Option.some.inj h0).symm
      | succ s => exact ih s
    · rw [substList_cons, sigmaBit_one_sub, List.cons_append, List.singleton_append]
      cases t with
      | zero => rintro ⟨h0, -⟩; exact fin2_ne_one_sub _ (Option.some.inj h0).symm
      | succ s =>
        cases s with
        | succ r => exact ih r
        | zero =>
          rintro ⟨-, h2⟩
          cases u with
          | nil => simp at h2
          | cons b u' =>
            rcases fin2_eq_or_eq_one_sub i b with rfl | rfl <;>
              (simp [substList_cons, sigmaBit_self, sigmaBit_one_sub] at h2
               exact fin2_ne_one_sub _ h2.symm)

private lemma double_sub_not_mem_substInf_sigmaBit (i : Fin 2) (u : ℕ → Fin 2) :
    [1 - i, 1 - i] ∉ oneSidedWordFactors (substInf (sigmaBit i) (sigmaBit_ne_nil i) u) := by
  rintro ⟨k, hk⟩; rw [List.length_cons, List.length_singleton, infSlice_two] at hk
  have hlt1 : k + 1 < (substList (sigmaBit i) (prefixWord u (k + 2))).length := by
    have := le_substPrefixLen_of_nonempty (sigmaBit_ne_nil i) u (k + 2)
    rw [substPrefixLen_def] at this; omega
  exact substList_sigmaBit_no_adj i (prefixWord u (k + 2)) k
    ⟨by rw [List.getElem?_eq_getElem (by omega), ← substInf_eq_getElem (sigmaBit_ne_nil i) u
        (by omega), (List.cons.inj hk).1],
      by rw [List.getElem?_eq_getElem hlt1, ← substInf_eq_getElem (sigmaBit_ne_nil i) u hlt1,
        (List.cons.inj (List.cons.inj hk).2).1]⟩

/-- Example `ex:fibo_derivations`: `R(w_fibo) = R_1(w_fibo) = σ_2(w_fibo)`. -/
theorem sturmianRenorm_fiboWord :
    sturmianRenorm fiboWord = substInf sigma2 sigma2_ne_nil fiboWord := by
  rw [sturmianRenorm_of_typeOne sturmianTypeOne_fiboWord]
  conv_lhs => rw [← substInf_sigma1_sigma2_fiboWord]
  rw [← substInf_congr (sigmaBit_ne_nil 0) sigma1_ne_nil sigmaBit_zero]
  exact renormLetter_substInf 0 (substInf sigma2 sigma2_ne_nil fiboWord)

private lemma not_sturmianTypeOne_fiboRenorm :
    ¬ sturmianTypeOne (substInf sigma2 sigma2_ne_nil fiboWord) := by
  rw [sturmianTypeOne_iff, ← substInf_congr (sigmaBit_ne_nil 1) sigma2_ne_nil sigmaBit_one]
  exact double_sub_not_mem_substInf_sigmaBit 1 fiboWord

/-- Example `ex:fibo_derivations`: `R^2(w_fibo) = w_fibo`. -/
theorem sturmianRenorm_sq_fiboWord : sturmianRenorm^[2] fiboWord = fiboWord := by
  rw [Function.iterate_succ_apply', Function.iterate_one, sturmianRenorm_fiboWord,
    sturmianRenorm_of_not_typeOne not_sturmianTypeOne_fiboRenorm,
    ← substInf_congr (sigmaBit_ne_nil 1) sigma2_ne_nil sigmaBit_one]
  exact renormLetter_substInf 1 fiboWord

private lemma sturmianRenorm_iterate_fiboWord (n : ℕ) :
    sturmianRenorm^[n] fiboWord =
      if n % 2 = 0 then fiboWord else substInf sigma2 sigma2_ne_nil fiboWord := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp only [h, show (n + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero, sturmianRenorm_fiboWord]
    · simp only [h, show (n + 1) % 2 = 0 by omega, ↓reduceIte, one_ne_zero]
      have h2 := sturmianRenorm_sq_fiboWord
      rwa [Function.iterate_succ_apply', Function.iterate_one, sturmianRenorm_fiboWord] at h2

/-- Example `ex:fibo_derivations`: the renormalization-type sequence of `fiboWord` alternates
`0, 1, 0, 1, ...`. -/
theorem sturmianRenormType_fiboWord (n : ℕ) :
    sturmianRenormType fiboWord n = if n % 2 = 0 then 0 else 1 := by
  classical rw [sturmianRenormType_def, sturmianRenorm_iterate_fiboWord]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp only [h, ↓reduceIte, sturmianTypeOne_fiboWord]
  · simp only [h, one_ne_zero, ↓reduceIte, not_sturmianTypeOne_fiboRenorm]

private lemma runBlockLetter_eq_ite (n : ℕ) : runBlockLetter n = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [runBlockLetter_succ, ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [h, show (n + 1) % 2 = (n % 2 + 1) % 2 by omega]

/-- Example `ex:fibo_derivations`: the run-length sequence of `fiboWord` is identically `1`. -/
theorem runLengthSeq_fiboWord (k : ℕ) : runLengthSeq (sturmianRenormType fiboWord) k = 1 := by
  have hbd : ∀ n, runBoundary (sturmianRenormType fiboWord) n = n := fun n ↦ by
    induction n with
    | zero => exact runBoundary_zero _
    | succ n ih =>
      rw [runBoundary_succ, ih]
      have hne_succ : sturmianRenormType fiboWord (n + 1) ≠ runBlockLetter n := by
        rw [sturmianRenormType_fiboWord, ← runBlockLetter_eq_ite, runBlockLetter_succ]
        exact fin2_ne_one_sub _
      refine le_antisymm (Nat.sInf_le ⟨Nat.le_succ n, hne_succ⟩)
        (le_csInf ⟨n + 1, Nat.le_succ n, hne_succ⟩ fun m ⟨hnm, hne⟩ ↦ by
          by_contra hlt
          have hm : m = n := by omega
          rw [hm] at hne
          exact hne ((sturmianRenormType_fiboWord n).trans (runBlockLetter_eq_ite n).symm))
  rw [runLengthSeq_def, hbd (k + 1), hbd k, Nat.add_sub_cancel_left]

/-- The frequency of letter `1` (paper letter `2`) in `fiboWord` is `1 - 1 / φ`. -/
theorem hasLetterFreq_fiboWord_one : HasLetterFreq fiboWord 1 (1 - 1 / Real.goldenRatio) := by
  rw [hasLetterFreq_iff]; refine List.tendsto_fibonacciWord_density.congr fun n ↦ ?_
  classical rw [letterCountInPrefix_eq_card_filter]; congr 1
  exact_mod_cast congrArg Finset.card (by
    ext k; simp only [Finset.mem_filter, fiboWord_apply, and_congr_right_iff]
    intro _; cases List.fibonacciWord k <;> simp)

/-- The frequency of letter `0` (paper letter `1`) in `fiboWord` is `1 / φ`. -/
theorem hasLetterFreq_fiboWord_zero : HasLetterFreq fiboWord 0 (1 / Real.goldenRatio) := by
  rw [hasLetterFreq_iff, show (1 : ℝ) / Real.goldenRatio = 1 - (1 - 1 / Real.goldenRatio) by ring]
  exact tendsto_complement_freq strictMono_id 0 (hasLetterFreq_iff.mp hasLetterFreq_fiboWord_one)

/-- The Fibonacci word admits asymptotic letter frequencies. -/
theorem hasLetterFreqs_fiboWord : HasLetterFreqs fiboWord := by
  rw [hasLetterFreqs_iff]; intro a; fin_cases a
  · exact ⟨1 / Real.goldenRatio, hasLetterFreq_fiboWord_zero⟩
  · exact ⟨1 - 1 / Real.goldenRatio, hasLetterFreq_fiboWord_one⟩

/-- Example `ex:fibonacci_frequencies`: the letter-frequency ratio `f_1 / f_2` of the Fibonacci
word equals the golden ratio `φ`. -/
theorem letterFreq_fiboWord_ratio :
    letterFreq fiboWord 0 / letterFreq fiboWord 1 = Real.goldenRatio := by
  rw [hasLetterFreq_fiboWord_zero.letterFreq_eq, hasLetterFreq_fiboWord_one.letterFreq_eq]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hden : (1 : ℝ) - 1 / Real.goldenRatio ≠ 0 := by
    rw [one_sub_div hφ]; exact div_ne_zero (by linarith [Real.one_lt_goldenRatio]) hφ
  rw [div_eq_iff hden, one_sub_div hφ, mul_div_assoc', div_eq_div_iff hφ hφ]
  nlinarith [Real.goldenRatio_sq]

end FibonacciExamples

end Papers.arxiv_2603_07816
