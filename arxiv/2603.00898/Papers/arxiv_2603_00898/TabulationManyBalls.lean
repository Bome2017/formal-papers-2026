module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00898.TabulationCond
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pătraşcu–Thorup Many-Balls Concentration Bound, Part 2 (Section 2.3.2)

This module gives an unconditional proof under standard Lean axioms of Part 2 of **Theorem 2.5**
(`thm:tab-chernoff`, `main.tex:379`) of Hutton and Melrod, *High Probability Work Efficient
Parallel Algorithms* (`arXiv:2603.00898`): when `n ≥ 2` balls are hashed by `c`-character simple
tabulation hashing into `m = 2 ^ w ≤ n^{1 - 1/(2c)}` bins, for every constant `γ > 0`, every bin
simultaneously satisfies `|L(b) - n / m| ≤ O(√((n / m) log^c n))` with probability at least
`1 - n^{-γ}`.

## Main results

* `Papers.arxiv_2603_00898.patrascu_thorup_many_balls` (`thm:tab-chernoff`, `main.tex:379`).
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability Cslib.BitString MeasureTheory
open scoped BigOperators ENNReal

universe u

/-! ### Private Auxiliary Lemmas -/

private theorem bitString_add_add_right' {w : ℕ} (a b : Cslib.BitString w) : (a + b) + b = a := by
  funext k
  change Bool.xor (Bool.xor (a k) (b k)) (b k) = a k
  cases a k <;> cases b k <;> rfl

private theorem eq_of_removeNth_eq' {c : ℕ} {α : Type*} (i : Fin (c + 1))
    {x₁ x₂ : Fin (c + 1) → α} (hi : x₁ i = x₂ i) (hrem : i.removeNth x₁ = i.removeNth x₂) :
    x₁ = x₂ := by
  funext j
  by_cases hj : j = i
  · subst hj; exact hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hrem k

private theorem tabProb_empty' {c w : ℕ} {α : Type*} [Fintype α] :
    tabProb (c := c) (w := w) (α := α) ∅ = 0 := by
  classical
  have h : (∅ : Set (SimpleTabSeed c α w)) = {T | False} := by ext; simp
  rw [h, tabProb_eq_card_div]
  simp

private theorem tabProb_union_le' {c w : ℕ} {α : Type*} [Fintype α]
    (E₁ E₂ : Set (SimpleTabSeed c α w)) :
    tabProb (E₁ ∪ E₂) ≤ tabProb E₁ + tabProb E₂ := by
  classical
  have hcover : E₁ ∪ E₂ ⊆ ⋃ b ∈ ({true, false} : Finset Bool), if b then E₁ else E₂ := by
    intro T hT
    rcases hT with h1 | h2
    · exact Set.mem_iUnion₂.mpr ⟨true, by simp, by simpa using h1⟩
    · exact Set.mem_iUnion₂.mpr ⟨false, by simp, by simpa using h2⟩
  have h1 := (tabProb_mono hcover).trans (tabProb_biUnion_le ({true, false} : Finset Bool)
    fun b => if b then E₁ else E₂)
  simpa using h1

private theorem unif_union_toReal_le {w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (E₁ E₂ : Set (α → Fin (2 ^ w))) :
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure (E₁ ∪ E₂)).toReal ≤
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure E₁).toReal +
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure E₂).toReal := by
  have hsub := measure_union_le (μ := (PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure)
    E₁ E₂
  have hne1 := PMF.toOuterMeasure_ne_top (PMF.uniformOfFintype (α → Fin (2 ^ w))) E₁
  have hne2 := PMF.toOuterMeasure_ne_top (PMF.uniformOfFintype (α → Fin (2 ^ w))) E₂
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsub
  rwa [ENNReal.toReal_add hne1 hne2] at hle

private theorem unif_biUnion_toReal_le {w : ℕ} {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (E : ι → Set (α → Fin (2 ^ w))) :
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hu : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext t; simp
    rw [hu]
    linarith [unif_union_toReal_le (E a) (⋃ i ∈ s, E i)]

private theorem unif_mono_toReal {w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {E₁ E₂ : Set (α → Fin (2 ^ w))} (h : E₁ ⊆ E₂) :
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure E₁).toReal ≤
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure E₂).toReal :=
  ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (OuterMeasure.mono _ h)

/-- Base case `c = 1` upper-tail helper for `queryLoad`. -/
private theorem base_one_query_upper {w : ℕ} {α : Type*} [Fintype α]
    {S : Finset (Fin 1 → α)} {q : Fin 1 → α} (hq : q ∉ S)
    (hSne : 0 < S.card) {dev : ℝ} (hdev : 0 ≤ dev) :
    let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    tabProb {T : SimpleTabSeed 1 α w | μ + dev ≤ (queryLoad T S q id : ℝ)} ≤
      Real.exp (-chernoffPhi μ dev) := by
  classical
  intro μ
  have hqS : ∀ x ∈ S, x 0 ≠ q 0 := by
    intro x hx h0
    apply hq
    have hxeq : x = q := funext fun j => by fin_cases j; exact h0
    exact hxeq ▸ hx
  have hload : ∀ (T' : SimpleTabSeed 0 α w) (a : α), a ≠ q 0 → ∀ b : Fin (2 ^ w),
      simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) b ≤ 1 := by
    intro T' a _ b
    calc simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) b
        ≤ ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth).card :=
          Finset.card_filter_le _ _
      _ ≤ Fintype.card (Fin 0 → α) := Finset.card_le_univ _
      _ = 1 := by simp
  have h := tabProb_le_of_split (0 : Fin 1)
    (E := {T : SimpleTabSeed 1 α w | μ + dev ≤ (queryLoad T S q id : ℝ)})
    (Bad := ∅) (bound := Real.exp (-chernoffPhi μ dev)) (Real.exp_pos _).le fun T' _ => by
    have hc := (simpleTab_cond_chernoff (M := 1) le_rfl (0 : Fin 1) S q hqS id T'
      (hload T') hdev hSne).1
    rw [Nat.cast_one, div_one] at hc
    exact hc
  rw [tabProb_empty' (c := 0)] at h
  linarith

private theorem card_image_removeNth_filter {c : ℕ} {α : Type*} [DecidableEq α]
    (i : Fin (c + 1)) (S : Finset (Fin (c + 1) → α)) (a : α) :
    ((S.filter fun x => x i = a).image i.removeNth).card = (S.filter fun x => x i = a).card :=
  Finset.card_image_of_injOn fun _ hx₁ _ hx₂ heq =>
    eq_of_removeNth_eq' i ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq

/-- Conditional per-bin step when `m = 2^w ≤ n` and `T'` satisfies the `c_ih`-slice deviation
bound: splits slices into large (Hoeffding) and small (Chernoff). -/
private theorem cond_manyBalls_bin_le {c_ih w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C_ih lam : ℝ} (hC_ih : 1 ≤ C_ih) (hlam : 1 ≤ lam)
    (S : Finset (Fin (c_ih + 1) → α)) (hS : 1 ≤ S.card)
    (T' : SimpleTabSeed c_ih α w) (b : Fin (2 ^ w))
    (hgood : ∀ (a : α) (y : Fin (2 ^ w)),
      let sl := (S.filter fun x => x 0 = a).image (0 : Fin (c_ih + 1)).removeNth
      |(simpleTabLoad T' sl y : ℝ) - (sl.card : ℝ) / ((2 ^ w : ℕ) : ℝ)| ≤
        C_ih * max (Real.sqrt (((sl.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) * lam ^ c_ih)) (lam ^ c_ih)) :
    let n : ℝ := (S.card : ℝ)
    let m : ℝ := ((2 ^ w : ℕ) : ℝ)
    let dev : ℝ := 12 * (1 + C_ih) * max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1))
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | dev < |(simpleTabLoad ((splitTabSeed (0 : Fin (c_ih + 1))).symm (T', t)) S b : ℝ) -
        n / m|}).toReal ≤ 4 * Real.exp (-lam) := by
  intro n m dev
  let i₀ : Fin (c_ih + 1) := 0
  let sliceOf (a : α) : Finset (Fin c_ih → α) := (S.filter fun x => x i₀ = a).image i₀.removeNth
  have hslice_card : ∀ a : α, (sliceOf a).card = (S.filter fun x => x i₀ = a).card :=
    card_image_removeNth_filter i₀ S
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast hS
  have hlam_pos : 0 < lam := by linarith
  have hlam_pow_ge1 : 1 ≤ lam ^ c_ih := one_le_pow₀ hlam
  have hlam_pow_pos : 0 < lam ^ c_ih := by linarith
  have hlam_succ : lam ^ (c_ih + 1) = lam ^ c_ih * lam := pow_succ lam c_ih
  let M : ℕ := Nat.ceil ((1 + C_ih) * lam ^ c_ih)
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : (1 + C_ih) * lam ^ c_ih ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 * (1 + C_ih) * lam ^ c_ih := by
    have hlt : (M : ℝ) < (1 + C_ih) * lam ^ c_ih + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (1 + C_ih) * lam ^ c_ih := by nlinarith
    linarith
  let S_large := S.filter fun x => lam ^ c_ih ≤ ((sliceOf (x i₀)).card : ℝ) / m
  let S_small := S.filter fun x => ((sliceOf (x i₀)).card : ℝ) / m < lam ^ c_ih
  let dev1 : ℝ := 2 * C_ih * Real.sqrt ((n / m) * lam ^ (c_ih + 1))
  let dev2 : ℝ := 8 * (1 + C_ih) * max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1))
  have hdev1_pos : 0 < dev1 := by dsimp only [dev1]; positivity
  have hdev2_pos : 0 < dev2 := by
    have : 0 < max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    dsimp only [dev2]; positivity
  have hdev_ge_sum : dev1 + dev2 ≤ dev := by
    have h1 : dev1 ≤ 2 * C_ih * max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have hmax_nn : 0 ≤ max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1)) := by
      positivity
    dsimp only [dev, dev2]; nlinarith
  have hcard_split : (S.card : ℝ) = (S_large.card : ℝ) + (S_small.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => lam ^ c_ih ≤ ((sliceOf (x i₀)).card : ℝ) / m)
    have hsmall_eq : S_small =
        S.filter (fun x => ¬(lam ^ c_ih ≤ ((sliceOf (x i₀)).card : ℝ) / m)) := by
      ext x; simp [S_small, not_le]
    rw [← hsmall_eq] at h
    exact_mod_cast h.symm
  have hload_split : ∀ t : α → Fin (2 ^ w),
      (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) =
        (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) +
        (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) := by
    intro t
    norm_cast
    unfold simpleTabLoad
    have h := Finset.card_filter_add_card_filter_not
      (s := S.filter fun x => simpleTabHash ((splitTabSeed i₀).symm (T', t)) x = b)
      (p := fun x => lam ^ c_ih ≤ ((sliceOf (x i₀)).card : ℝ) / m)
    rw [← h]
    congr 1
    · congr 1; ext x; simp [S_large]; tauto
    · congr 1; ext x; simp [S_small, not_le]; tauto
  -- 1. Large slices: Hoeffding
  have hhoeff : ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
        {t | dev1 ≤ |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) -
          (S_large.card : ℝ) / m|}).toReal ≤ 2 * Real.exp (-lam) := by
    rcases Nat.eq_zero_or_pos S_large.card with hlg0 | hlg_pos
    · have hempty : S_large = ∅ := Finset.card_eq_zero.mp hlg0
      have hE : {t : α → Fin (2 ^ w) | dev1 ≤
          |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) -
            (S_large.card : ℝ) / m|} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hempty, simpleTabLoad, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
          zero_div, sub_self, abs_zero]
        exact hdev1_pos
      rw [hE]
      simp only [measure_empty, ENNReal.toReal_zero]
      positivity
    · let Δ : α → ℝ := fun a =>
        if lam ^ c_ih ≤ ((sliceOf a).card : ℝ) / m then
          C_ih * Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)
        else 0
      have hΔ_valid : ∀ (a : α) (y : Fin (2 ^ w)),
          |(simpleTabLoad T' ((S_large.filter fun x => x i₀ = a).image i₀.removeNth) y : ℝ) -
            ((S_large.filter fun x => x i₀ = a).card : ℝ) / m| ≤ Δ a := by
        intro a y
        by_cases hlg : lam ^ c_ih ≤ ((sliceOf a).card : ℝ) / m
        · have hfilt : S_large.filter (fun x => x i₀ = a) = S.filter (fun x => x i₀ = a) := by
            ext x; simp only [S_large, Finset.mem_filter]
            exact ⟨fun ⟨⟨hxS, _⟩, hxa⟩ => ⟨hxS, hxa⟩,
              fun ⟨hxS, hxa⟩ => ⟨⟨hxS, hxa ▸ hlg⟩, hxa⟩⟩
          rw [hfilt, ← hslice_card a]
          dsimp only [Δ]
          rw [ite_eq_left hlg]
          have hmax_eq : max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) =
              Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih) := by
            rw [max_eq_left_iff]
            calc lam ^ c_ih = Real.sqrt ((lam ^ c_ih) * (lam ^ c_ih)) :=
                  (Real.sqrt_mul_self hlam_pow_pos.le).symm
              _ ≤ Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlg hlam_pow_pos.le)
          have hg := hgood a y
          dsimp only at hg
          change |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m| ≤
            C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) at hg
          rw [hmax_eq] at hg
          exact hg
        · have hempty : S_large.filter (fun x => x i₀ = a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxa
            exact hlg (hxa ▸ (Finset.mem_filter.mp hx).2)
          simp [hempty, simpleTabLoad, Δ, hlg]
      have hsum_pos : 0 < ∑ a : α, (2 * Δ a) ^ 2 := by
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hlg_pos
        have hlg0 := (Finset.mem_filter.mp hx₀).2
        have hterm_pos : 0 < (2 * Δ (x₀ i₀)) ^ 2 := by
          dsimp only [Δ]
          rw [ite_eq_left hlg0]
          have hsq_pos : 0 < Real.sqrt ((((sliceOf (x₀ i₀)).card : ℝ) / m) * lam ^ c_ih) :=
            Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le hlam_pow_pos hlg0) hlam_pow_pos)
          positivity
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun a => (2 * Δ a) ^ 2) (fun a _ => sq_nonneg _)
            (Finset.mem_univ (x₀ i₀)))
      have hsum_Δ : ∑ a : α, (2 * Δ a) ^ 2 ≤ 4 * C_ih ^ 2 * ((n / m) * lam ^ c_ih) := by
        have heach_Δ : ∀ a : α, (2 * Δ a) ^ 2 ≤
            4 * C_ih ^ 2 * ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih) := by
          intro a
          dsimp only [Δ]
          split_ifs with hlg
          · rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring_nf; rfl
          · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
        calc ∑ a : α, (2 * Δ a) ^ 2
            ≤ ∑ a : α, (4 * C_ih ^ 2 * ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) :=
              Finset.sum_le_sum fun a _ => heach_Δ a
          _ = 4 * C_ih ^ 2 * ((∑ a : α, ((sliceOf a).card : ℝ)) / m * lam ^ c_ih) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
          _ = 4 * C_ih ^ 2 * ((n / m) * lam ^ c_ih) := by
              have hsum_sl : ∑ a : α, (sliceOf a).card = S.card := by
                simp_rw [hslice_card]
                have hpart : S = Finset.univ.biUnion fun a : α => S.filter fun x => x i₀ = a := by
                  ext x; simp
                conv_rhs => rw [hpart]
                rw [Finset.card_biUnion]
                intro a₁ _ a₂ _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
              have hsum_r : ∑ a : α, ((sliceOf a).card : ℝ) = n := by
                dsimp only [n]; exact_mod_cast hsum_sl
              rw [hsum_r]
      have hh := simpleTab_cond_fixedBin_hoeffding i₀ S_large b T' Δ hΔ_valid (dev := dev1)
        hdev1_pos.le
      refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hdev1_sq : dev1 ^ 2 = 4 * C_ih ^ 2 * ((n / m) * lam ^ (c_ih + 1)) := by
        dsimp only [dev1]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show -2 * dev1 ^ 2 / ∑ a : α, (2 * Δ a) ^ 2 =
        -(2 * dev1 ^ 2 / ∑ a : α, (2 * Δ a) ^ 2) by ring, neg_le_neg_iff,
        le_div_iff₀ hsum_pos, hdev1_sq, hlam_succ]
      nlinarith
  -- 2. Small slices: Chernoff
  have hsmall : ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
        {t | dev2 ≤ |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) -
          (S_small.card : ℝ) / m|}).toReal ≤ 2 * Real.exp (-lam) := by
    rcases Nat.eq_zero_or_pos S_small.card with hsm0 | hsm_pos
    · have hempty : S_small = ∅ := Finset.card_eq_zero.mp hsm0
      have hE : {t : α → Fin (2 ^ w) | dev2 ≤
          |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) -
            (S_small.card : ℝ) / m|} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hempty, simpleTabLoad, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
          zero_div, sub_self, abs_zero]
        exact hdev2_pos
      rw [hE]
      simp only [measure_empty, ENNReal.toReal_zero]
      positivity
    · have hload_sm : ∀ (a : α) (y : Fin (2 ^ w)),
          simpleTabLoad T' ((S_small.filter fun x => x i₀ = a).image i₀.removeNth) y ≤ M := by
        intro a y
        by_cases hsm : ((sliceOf a).card : ℝ) / m < lam ^ c_ih
        · have hfilt : S_small.filter (fun x => x i₀ = a) = S.filter (fun x => x i₀ = a) := by
            ext x; simp only [S_small, Finset.mem_filter]
            exact ⟨fun ⟨⟨hxS, _⟩, hxa⟩ => ⟨hxS, hxa⟩,
              fun ⟨hxS, hxa⟩ => ⟨⟨hxS, hxa ▸ hsm⟩, hxa⟩⟩
          rw [hfilt]
          have hmax_eq : max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) =
              lam ^ c_ih := by
            rw [max_eq_right_iff]
            calc Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)
                ≤ Real.sqrt ((lam ^ c_ih) * (lam ^ c_ih)) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsm.le hlam_pow_pos.le)
              _ = lam ^ c_ih := Real.sqrt_mul_self hlam_pow_pos.le
          have hg := hgood a y
          dsimp only at hg
          change |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m| ≤
            C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) at hg
          rw [hmax_eq] at hg
          have hle : (simpleTabLoad T' (sliceOf a) y : ℝ) ≤ (M : ℝ) := by
            have h1 := (abs_sub_le_iff.mp hg).1
            linarith
          exact_mod_cast hle
        · have hempty : S_small.filter (fun x => x i₀ = a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxa
            exact hsm (hxa ▸ (Finset.mem_filter.mp hx).2)
          simp [hempty, simpleTabLoad]
      have hc := simpleTab_cond_fixedBin_chernoff hM_pos i₀ S_small b T' hload_sm
        hdev2_pos.le hsm_pos
      set μs := (S_small.card : ℝ) / m
      have hμs_pos : 0 < μs := div_pos (Nat.cast_pos.mpr hsm_pos) hm_pos
      have hμs_le : μs ≤ n / m := div_le_div_of_nonneg_right
        (by dsimp only [n]; exact_mod_cast Finset.card_filter_le _ _) hm_pos.le
      have hdev2_ge_lam : 8 * (1 + C_ih) * lam ^ (c_ih + 1) ≤ dev2 :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      have hdev2_sq : 64 * (1 + C_ih) ^ 2 * ((n / m) * lam ^ (c_ih + 1)) ≤ dev2 ^ 2 := by
        have h1 : 8 * (1 + C_ih) * Real.sqrt ((n / m) * lam ^ (c_ih + 1)) ≤ dev2 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
        linarith
      have hU_exp : Real.exp (-dev2 ^ 2 / ((M : ℝ) * (2 * μs + dev2))) ≤ Real.exp (-lam) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have hden_pos : 0 < (M : ℝ) * (2 * μs + dev2) :=
          mul_pos hM_pos_r (add_pos (mul_pos two_pos hμs_pos) hdev2_pos)
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
        have hnm_nn : 0 ≤ n / m := div_nonneg hn_pos.le hm_pos.le
        by_cases hcmp : dev2 ≤ 2 * μs
        · calc lam * ((M : ℝ) * (2 * μs + dev2))
              ≤ lam * ((M : ℝ) * (4 * (n / m))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ?_ hM_pos_r.le) hlam_pos.le
                linarith
            _ ≤ lam * ((2 * (1 + C_ih) * lam ^ c_ih) * (4 * (n / m))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hM_le (mul_nonneg (by norm_num) hnm_nn)) hlam_pos.le
            _ = 8 * (1 + C_ih) * ((n / m) * lam ^ (c_ih + 1)) := by
                rw [hlam_succ]; ring
            _ ≤ 64 * (1 + C_ih) ^ 2 * ((n / m) * lam ^ (c_ih + 1)) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hnm_nn (pow_nonneg hlam_pos.le _))
                nlinarith
            _ ≤ dev2 ^ 2 := hdev2_sq
        · push Not at hcmp
          calc lam * ((M : ℝ) * (2 * μs + dev2))
              ≤ lam * ((M : ℝ) * (2 * dev2)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ?_ hM_pos_r.le) hlam_pos.le
                linarith
            _ = (2 * (M : ℝ) * lam) * dev2 := by ring
            _ ≤ (4 * (1 + C_ih) * lam ^ (c_ih + 1)) * dev2 := by
                refine mul_le_mul_of_nonneg_right ?_ hdev2_pos.le
                have h1 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 2)) hlam_pos.le
                rw [hlam_succ]; linarith
            _ ≤ dev2 * dev2 := by
                refine mul_le_mul_of_nonneg_right ?_ hdev2_pos.le
                have : 0 ≤ (1 + C_ih) * lam ^ (c_ih + 1) :=
                  mul_nonneg (by linarith) (pow_nonneg hlam_pos.le _)
                linarith
            _ = dev2 ^ 2 := (sq dev2).symm
      have hL_exp : Real.exp (-dev2 ^ 2 / (2 * (M : ℝ) * μs)) ≤ Real.exp (-lam) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have hden_pos : 0 < 2 * (M : ℝ) * μs := mul_pos (mul_pos two_pos hM_pos_r) hμs_pos
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
        have hnm_nn : 0 ≤ n / m := div_nonneg hn_pos.le hm_pos.le
        calc lam * (2 * (M : ℝ) * μs)
            ≤ lam * (2 * (2 * (1 + C_ih) * lam ^ c_ih) * (n / m)) := by
              refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hμs_le hμs_pos.le
                (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hlam_pow_pos.le))
          _ = 4 * (1 + C_ih) * ((n / m) * lam ^ (c_ih + 1)) := by
              rw [hlam_succ]; ring
          _ ≤ 64 * (1 + C_ih) ^ 2 * ((n / m) * lam ^ (c_ih + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hnm_nn (pow_nonneg hlam_pos.le _))
              nlinarith
          _ ≤ dev2 ^ 2 := hdev2_sq
      have hsub : {t : α → Fin (2 ^ w) | dev2 ≤
            |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) - μs|} ⊆
          {t | μs + dev2 ≤ (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ)} ∪
          {t | (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) ≤ μs - dev2} := by
        intro t ht
        have ht' : dev2 ≤
            |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) - μs| := ht
        rcases le_abs.mp ht' with h1 | h2
        · exact Or.inl (by change μs + dev2 ≤ _; linarith)
        · exact Or.inr (by change _ ≤ μs - dev2; linarith)
      exact (unif_mono_toReal hsub).trans ((unif_union_toReal_le _ _).trans (by linarith [hc.1,
        hc.2]))
  -- Combine large and small slice bounds
  have hsub_b : {t : α → Fin (2 ^ w) |
        dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m|} ⊆
      {t | dev1 ≤ |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) -
        (S_large.card : ℝ) / m|} ∪
      {t | dev2 ≤ |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) -
        (S_small.card : ℝ) / m|} := by
    intro t ht
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m| ≤
        |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) - (S_large.card : ℝ) / m| +
        |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) -
          (S_small.card : ℝ) / m| := by
      have hsplit_eq : (simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m =
          ((simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_large b : ℝ) -
            (S_large.card : ℝ) / m) +
          ((simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S_small b : ℝ) -
            (S_small.card : ℝ) / m) := by
        rw [hload_split t]
        have hn_eq : n / m = (S_large.card : ℝ) / m + (S_small.card : ℝ) / m := by
          dsimp only [n]; rw [hcard_split, add_div]
        linarith
      rw [hsplit_eq]
      exact abs_add_le _ _
    have : dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m| := ht
    linarith
  exact (unif_mono_toReal hsub_b).trans ((unif_union_toReal_le _ _).trans (by linarith))

/-- Conditional step when `m = 2^w > n`: every slice has max load `≤ M` under `T'`, and any
violating bin is nonempty so a union bound over `x ∈ S` suffices. -/
private theorem cond_manyBalls_sparse_le {c_ih w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C_ih lam : ℝ} (hC_ih : 1 ≤ C_ih) (hlam : 1 ≤ lam)
    (S : Finset (Fin (c_ih + 1) → α)) (hS : 1 ≤ S.card) (hmn : S.card < 2 ^ w)
    (T' : SimpleTabSeed c_ih α w)
    (hgood : ∀ (a : α) (y : Fin (2 ^ w)),
      let sl := (S.filter fun x => x 0 = a).image (0 : Fin (c_ih + 1)).removeNth
      |(simpleTabLoad T' sl y : ℝ) - (sl.card : ℝ) / ((2 ^ w : ℕ) : ℝ)| ≤
        C_ih * max (Real.sqrt (((sl.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) * lam ^ c_ih)) (lam ^ c_ih)) :
    let n : ℝ := (S.card : ℝ)
    let m : ℝ := ((2 ^ w : ℕ) : ℝ)
    let dev : ℝ := 12 * (1 + C_ih) * max (Real.sqrt ((n / m) * lam ^ (c_ih + 1))) (lam ^ (c_ih + 1))
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | ∃ b : Fin (2 ^ w),
        dev < |(simpleTabLoad ((splitTabSeed (0 : Fin (c_ih + 1))).symm (T', t)) S b : ℝ) -
          n / m|}).toReal ≤ n * Real.exp (-lam) := by
  intro n m dev
  let i₀ : Fin (c_ih + 1) := 0
  let sliceOf (a : α) : Finset (Fin c_ih → α) := (S.filter fun x => x i₀ = a).image i₀.removeNth
  have hslice_card : ∀ a : α, (sliceOf a).card = (S.filter fun x => x i₀ = a).card :=
    card_image_removeNth_filter i₀ S
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast hS
  have hnm_lt : n / m < 1 := (div_lt_one hm_pos).mpr (by dsimp only [n, m]; exact_mod_cast hmn)
  have hlam_pos : 0 < lam := by linarith
  have hlam_pow_ge1 : 1 ≤ lam ^ c_ih := one_le_pow₀ hlam
  have hlam_pow_pos : 0 < lam ^ c_ih := by linarith
  have hlam_succ : lam ^ (c_ih + 1) = lam ^ c_ih * lam := pow_succ lam c_ih
  have hdev_ge_lam : 12 * (1 + C_ih) * lam ^ (c_ih + 1) ≤ dev :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  let M : ℕ := Nat.ceil ((1 + C_ih) * lam ^ c_ih)
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : (1 + C_ih) * lam ^ c_ih ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 * (1 + C_ih) * lam ^ c_ih := by
    have hlt : (M : ℝ) < (1 + C_ih) * lam ^ c_ih + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (1 + C_ih) * lam ^ c_ih := by nlinarith
    linarith
  have hslice_le_M : ∀ (a : α) (y : Fin (2 ^ w)), simpleTabLoad T' (sliceOf a) y ≤ M := by
    intro a y
    have hcard_lt : ((sliceOf a).card : ℝ) / m < lam ^ c_ih := by
      have hle : ((sliceOf a).card : ℝ) / m ≤ n / m := by
        rw [hslice_card]
        exact div_le_div_of_nonneg_right
          (by dsimp only [n]; exact_mod_cast Finset.card_filter_le _ _) hm_pos.le
      linarith
    have hmax_eq : max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) =
        lam ^ c_ih := by
      rw [max_eq_right_iff]
      calc Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)
          ≤ Real.sqrt ((lam ^ c_ih) * (lam ^ c_ih)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard_lt.le hlam_pow_pos.le)
        _ = lam ^ c_ih := Real.sqrt_mul_self hlam_pow_pos.le
    have hg := hgood a y
    dsimp only at hg
    change |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m| ≤
      C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) at hg
    rw [hmax_eq] at hg
    have hle : (simpleTabLoad T' (sliceOf a) y : ℝ) ≤ (M : ℝ) := by
      have h1 := (abs_sub_le_iff.mp hg).1
      linarith
    exact_mod_cast hle
  have hcover_x : {t : α → Fin (2 ^ w) | ∃ b : Fin (2 ^ w),
        dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m|} ⊆
      ⋃ x ∈ S,
        {t | (((S.filter fun y => y i₀ ≠ x i₀).card : ℝ) / m) + 4 * (M : ℝ) * lam ≤
          (queryLoad ((splitTabSeed i₀).symm (T', t))
            (S.filter fun y => y i₀ ≠ x i₀) x id : ℝ)} := by
    intro t ⟨b, hb⟩
    have hdev_gt1 : 1 < dev := by
      have h1 : 1 ≤ lam ^ (c_ih + 1) := one_le_pow₀ hlam
      nlinarith
    have hpos_b : 0 < simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b := by
      by_contra h0
      have hzero : simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b = 0 := by omega
      rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (div_pos hn_pos hm_pos)] at hb
      linarith
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_b
    rcases Finset.mem_filter.mp hx with ⟨hxS, hbx⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hxS, ?_⟩
    let T := (splitTabSeed i₀).symm (T', t)
    have hsplit_load : simpleTabLoad T S b =
        simpleTabLoad T (S.filter fun y => y i₀ = x i₀) b +
        queryLoad T (S.filter fun y => y i₀ ≠ x i₀) x id := by
      simp_rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
      rw [id_eq, hbx]
      have h := (Finset.card_filter_add_card_filter_not
        (s := S.filter fun y => simpleTabHash T y = b)
        (p := fun y => y i₀ = x i₀)).symm
      rw [h]
      congr 1
      · congr 1; ext y; simp; tauto
      · congr 1; ext y; simp; tauto
    have hsame_le_M : simpleTabLoad T (S.filter fun y => y i₀ = x i₀) b ≤ M := by
      let yTarget := equivFin w ((equivFin w).symm b + (equivFin w).symm (t (x i₀)))
      have hle_eq : simpleTabLoad T (S.filter fun y => y i₀ = x i₀) b =
          simpleTabLoad T' (sliceOf (x i₀)) yTarget := by
        simp_rw [simpleTabLoad_eq_card_filter]
        dsimp only [sliceOf]
        have hinj : Set.InjOn i₀.removeNth
            ((S.filter fun y => y i₀ = x i₀) : Set (Fin (c_ih + 1) → α)) := fun y₁ hy₁ y₂ hy₂ heq =>
          eq_of_removeNth_eq' i₀
            ((Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm) heq
        rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
        congr 1; ext y
        simp only [Finset.mem_filter]
        refine and_congr_right fun hy => ?_
        have hyi : y i₀ = x i₀ := hy.2
        constructor
        · intro h
          apply (equivFin w).symm.injective
          dsimp only [T, yTarget] at h ⊢
          rw [Equiv.symm_apply_apply, ← h, simpleTabHash_split, hyi, bitString_add_add_right']
        · intro h
          apply (equivFin w).symm.injective
          dsimp only [T]
          rw [simpleTabHash_split, hyi]
          have h' := congrArg (equivFin w).symm h
          dsimp only [yTarget] at h'
          rw [Equiv.symm_apply_apply] at h'
          rw [h', bitString_add_add_right']
      rw [hle_eq]
      exact hslice_le_M (x i₀) yTarget
    have hgt : n / m + dev < (simpleTabLoad T S b : ℝ) := by
      rcases lt_abs.mp hb with h1 | h2
      · linarith
      · have : (0 : ℝ) ≤ (simpleTabLoad T S b : ℝ) := Nat.cast_nonneg _
        linarith
    have hdiff_mu : ((S.filter fun y => y i₀ ≠ x i₀).card : ℝ) / m ≤ n / m :=
      div_le_div_of_nonneg_right
        (by dsimp only [n]; exact_mod_cast Finset.card_filter_le _ _) hm_pos.le
    have hM_bound : (M : ℝ) + 4 * (M : ℝ) * lam ≤ dev := by
      have h1 : (M : ℝ) ≤ 2 * (1 + C_ih) * lam ^ (c_ih + 1) := by
        rw [hlam_succ]; nlinarith
      have h2 : 4 * (M : ℝ) * lam ≤ 8 * (1 + C_ih) * lam ^ (c_ih + 1) := by
        rw [hlam_succ]; nlinarith
      nlinarith
    have hsame_r : (simpleTabLoad T (S.filter fun y => y i₀ = x i₀) b : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hsame_le_M
    rw [hsplit_load, Nat.cast_add] at hgt
    change _ ≤ _
    linarith
  have heach_x : ∀ x ∈ S,
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
        {t | (((S.filter fun y => y i₀ ≠ x i₀).card : ℝ) / m) + 4 * (M : ℝ) * lam ≤
          (queryLoad ((splitTabSeed i₀).symm (T', t))
            (S.filter fun y => y i₀ ≠ x i₀) x id : ℝ)}).toReal ≤ Real.exp (-lam) := by
    intro x _
    set R := S.filter fun y => y i₀ ≠ x i₀
    rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
    · have hempty : R = ∅ := Finset.card_eq_zero.mp hR0
      have hE : {t : α → Fin (2 ^ w) | ((R.card : ℝ) / m) + 4 * (M : ℝ) * lam ≤
          (queryLoad ((splitTabSeed i₀).symm (T', t)) R x id : ℝ)} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          hempty, queryLoad_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_add]
        positivity
      rw [hE]
      simp only [measure_empty, ENNReal.toReal_zero]
      positivity
    · have hload_R : ∀ a : α, a ≠ x i₀ → ∀ y : Fin (2 ^ w),
          simpleTabLoad T' ((R.filter fun z => z i₀ = a).image i₀.removeNth) y ≤ M := by
        intro a _ y
        have hsub : (R.filter fun z => z i₀ = a).image i₀.removeNth ⊆ sliceOf a :=
          Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hslice_le_M a y)
      have hc := (simpleTab_cond_chernoff hM_pos i₀ R x (fun z hz => (Finset.mem_filter.mp hz).2)
        id T' hload_R (dev := 4 * (M : ℝ) * lam) (by positivity) hRpos).1
      refine hc.trans (Real.exp_le_exp.mpr ?_)
      set μR := (R.card : ℝ) / m
      have hμR_pos : 0 < μR := div_pos (Nat.cast_pos.mpr hRpos) hm_pos
      have hμR_lt1 : μR < 1 := lt_of_le_of_lt
        (div_le_div_of_nonneg_right
          (by dsimp only [n]; exact_mod_cast Finset.card_filter_le _ _) hm_pos.le) hnm_lt
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hq := sq_div_two_mul_add_le_chernoffPhi hμR_pos (by positivity : 0 ≤ 4 * (M : ℝ) * lam)
      have hge : lam * (M : ℝ) ≤ (4 * (M : ℝ) * lam) ^ 2 / (2 * μR + 4 * (M : ℝ) * lam) := by
        rw [le_div_iff₀ (by positivity)]
        have hMlam : 1 ≤ (M : ℝ) * lam := by nlinarith
        have h2 : 2 * μR + 4 * (M : ℝ) * lam ≤ 6 * ((M : ℝ) * lam) := by linarith
        calc lam * (M : ℝ) * (2 * μR + 4 * (M : ℝ) * lam)
            ≤ lam * (M : ℝ) * (6 * ((M : ℝ) * lam)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (4 * (M : ℝ) * lam) ^ 2 := by nlinarith [sq_nonneg ((M : ℝ) * lam)]
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      exact hge.trans hq
  calc ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
          {t | ∃ b : Fin (2 ^ w),
            dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m|}).toReal
      ≤ ∑ x ∈ S, ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
          {t | (((S.filter fun y => y i₀ ≠ x i₀).card : ℝ) / m) + 4 * (M : ℝ) * lam ≤
            (queryLoad ((splitTabSeed i₀).symm (T', t))
              (S.filter fun y => y i₀ ≠ x i₀) x id : ℝ)}).toReal :=
        (unif_mono_toReal hcover_x).trans (unif_biUnion_toReal_le S _)
    _ ≤ ∑ _x ∈ S, Real.exp (-lam) := Finset.sum_le_sum heach_x
    _ = n * Real.exp (-lam) := by simp [n]

/-- Core inductive all-bin concentration theorem for Part 2 of Pătraşcu–Thorup (`main.tex:379`). -/
private theorem simpleTab_allBins_dev_ind (c : ℕ) (hc : 1 ≤ c) :
    ∃ (C_c B_c : ℝ), 1 ≤ C_c ∧ 1 ≤ B_c ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)), 1 ≤ S.card →
        ∀ {lam : ℝ}, 1 ≤ lam →
        let n : ℝ := (S.card : ℝ)
        let m : ℝ := ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
          C_c * max (Real.sqrt ((n / m) * lam ^ c)) (lam ^ c) <
            |(simpleTabLoad T S b : ℝ) - n / m|} ≤
          B_c * n ^ c * Real.exp (-lam) := by
  induction c with
  | zero => omega
  | succ c_prev ih =>
    cases c_prev with
    | zero =>
      refine ⟨4, 4, by norm_num, by norm_num, ?_⟩
      intro w α _ _ S hS lam hlam n m
      have hm_pos : 0 < m := by dsimp only [m]; positivity
      have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast hS
      have hμ_pos : 0 < n / m := div_pos hn_pos hm_pos
      let dev : ℝ := 4 * max (Real.sqrt ((n / m) * lam ^ 1)) (lam ^ 1)
      have hdev_ge_lam : 4 * lam ≤ dev := by
        dsimp only [dev]; rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      have hdev_ge_sqrt : 4 * Real.sqrt ((n / m) * lam) ≤ dev := by
        dsimp only [dev]; rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      have hdev_pos : 0 < dev := by linarith
      have hload1 : ∀ (T' : SimpleTabSeed 0 α w) (a : α) (y : Fin (2 ^ w)),
          simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) y ≤ 1 := by
        intro T' a y
        calc simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) y
            ≤ ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth).card :=
              Finset.card_filter_le _ _
          _ ≤ Fintype.card (Fin 0 → α) := Finset.card_le_univ _
          _ = 1 := by simp
      by_cases hmn : (2 ^ w) ≤ S.card
      · have hcover : {T : SimpleTabSeed 1 α w |
            ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|} ⊆
            ⋃ b ∈ (Finset.univ : Finset (Fin (2 ^ w))),
              ({T | n / m + dev ≤ (simpleTabLoad T S b : ℝ)} ∪
               {T | (simpleTabLoad T S b : ℝ) ≤ n / m - dev}) := by
          intro T ⟨b, hb⟩
          refine Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, ?_⟩
          rcases lt_abs.mp hb with h1 | h2
          · exact Or.inl (show n / m + dev ≤ _ by linarith)
          · exact Or.inr (show _ ≤ n / m - dev by linarith)
        have heach : ∀ b : Fin (2 ^ w),
            tabProb ({T : SimpleTabSeed 1 α w | n / m + dev ≤ (simpleTabLoad T S b : ℝ)} ∪
              {T | (simpleTabLoad T S b : ℝ) ≤ n / m - dev}) ≤ 2 * Real.exp (-lam) := by
          intro b
          have hU := tabProb_le_of_split (0 : Fin 1)
            (E := {T : SimpleTabSeed 1 α w | n / m + dev ≤ (simpleTabLoad T S b : ℝ)})
            (Bad := ∅) (bound := Real.exp (-dev ^ 2 / (((1 : ℕ) : ℝ) * (2 * (n / m) + dev))))
            (Real.exp_pos _).le fun T' _ =>
              (simpleTab_cond_fixedBin_chernoff (M := 1) le_rfl (0 : Fin 1) S b T'
                (hload1 T') hdev_pos.le hS).1
          have hL := tabProb_le_of_split (0 : Fin 1)
            (E := {T : SimpleTabSeed 1 α w | (simpleTabLoad T S b : ℝ) ≤ n / m - dev})
            (Bad := ∅) (bound := Real.exp (-dev ^ 2 / (2 * ((1 : ℕ) : ℝ) * (n / m))))
            (Real.exp_pos _).le fun T' _ =>
              (simpleTab_cond_fixedBin_chernoff (M := 1) le_rfl (0 : Fin 1) S b T'
                (hload1 T') hdev_pos.le hS).2
          rw [tabProb_empty' (c := 0)] at hU hL
          have hsq : 16 * ((n / m) * lam) ≤ dev ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hdev_ge_sqrt 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at this
            linarith
          have hU_exp : Real.exp (-dev ^ 2 / (((1 : ℕ) : ℝ) * (2 * (n / m) + dev))) ≤
              Real.exp (-lam) := by
            refine Real.exp_le_exp.mpr ?_
            simp only [Nat.cast_one, one_mul]
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by linarith)]
            by_cases hcmp : dev ≤ 2 * (n / m)
            · nlinarith
            · nlinarith
          have hL_exp : Real.exp (-dev ^ 2 / (2 * ((1 : ℕ) : ℝ) * (n / m))) ≤
              Real.exp (-lam) := by
            refine Real.exp_le_exp.mpr ?_
            simp only [Nat.cast_one, mul_one]
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
            nlinarith
          exact (tabProb_union_le' _ _).trans (by linarith)
        have hm_le_n : m ≤ n := by dsimp only [n, m]; exact_mod_cast hmn
        calc tabProb {T | ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|}
            ≤ ∑ b : Fin (2 ^ w), tabProb ({T | n / m + dev ≤ (simpleTabLoad T S b : ℝ)} ∪
                {T | (simpleTabLoad T S b : ℝ) ≤ n / m - dev}) :=
              (tabProb_mono hcover).trans (tabProb_biUnion_le Finset.univ _)
          _ ≤ ∑ _b : Fin (2 ^ w), (2 * Real.exp (-lam)) := Finset.sum_le_sum fun b _ => heach b
          _ = m * (2 * Real.exp (-lam)) := by simp [m]
          _ ≤ 4 * n ^ 1 * Real.exp (-lam) := by rw [pow_one]; nlinarith [Real.exp_pos (-lam)]
      · have hnm_lt : n / m < 1 :=
          (div_lt_one hm_pos).mpr (by dsimp only [n, m]; exact_mod_cast (not_le.mp hmn))
        have hcover : {T : SimpleTabSeed 1 α w |
            ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|} ⊆
            ⋃ x ∈ S, {T | ((S.erase x).card : ℝ) / m + 3 * lam ≤
              (queryLoad T (S.erase x) x id : ℝ)} := by
          intro T ⟨b, hb⟩
          have hpos_b : 0 < simpleTabLoad T S b := by
            by_contra h0
            have hzero : simpleTabLoad T S b = 0 := by omega
            rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ_pos] at hb
            linarith
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_b
          rcases Finset.mem_filter.mp hx with ⟨hxS, hbx⟩
          refine Set.mem_iUnion₂.mpr ⟨x, hxS, ?_⟩
          have hload_split : simpleTabLoad T S b = 1 + queryLoad T (S.erase x) x id := by
            simp_rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
            rw [id_eq, hbx]
            have hins : S.filter (fun y => simpleTabHash T y = b) =
                insert x ((S.erase x).filter (fun y => simpleTabHash T y = b)) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro ⟨hyS, hyb⟩
                by_cases hyx : y = x
                · exact Or.inl hyx
                · exact Or.inr ⟨⟨hyx, hyS⟩, hyb⟩
              · rintro (rfl | ⟨⟨_, hyS⟩, hyb⟩)
                · exact ⟨hxS, hbx⟩
                · exact ⟨hyS, hyb⟩
            have hnot : x ∉ (S.erase x).filter (fun y => simpleTabHash T y = b) := by simp
            rw [hins, Finset.card_insert_of_notMem hnot, add_comm]
          have hle_mu : ((S.erase x).card : ℝ) / m ≤ n / m :=
            div_le_div_of_nonneg_right
              (by dsimp only [n]; exact_mod_cast Finset.card_erase_le) hm_pos.le
          have hgt : n / m + dev < (simpleTabLoad T S b : ℝ) := by
            rcases lt_abs.mp hb with h1 | h2
            · linarith
            · have : (0 : ℝ) ≤ (simpleTabLoad T S b : ℝ) := Nat.cast_nonneg _
              linarith
          rw [hload_split, Nat.cast_add, Nat.cast_one] at hgt
          change _ ≤ _
          linarith
        have heach : ∀ x ∈ S,
            tabProb {T : SimpleTabSeed 1 α w |
              ((S.erase x).card : ℝ) / m + 3 * lam ≤ (queryLoad T (S.erase x) x id : ℝ)} ≤
              Real.exp (-lam) := by
          intro x _
          rcases Nat.eq_zero_or_pos (S.erase x).card with h0 | hpos
          · have hempty : S.erase x = ∅ := Finset.card_eq_zero.mp h0
            have hE : {T : SimpleTabSeed 1 α w |
                ((S.erase x).card : ℝ) / m + 3 * lam ≤ (queryLoad T (S.erase x) x id : ℝ)} = ∅ := by
              ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
                hempty, queryLoad_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_add]
              linarith
            rw [hE, tabProb_empty']; positivity
          · have hbase := base_one_query_upper (w := w) (Finset.notMem_erase x S) hpos
              (dev := 3 * lam) (by linarith)
            refine hbase.trans (Real.exp_le_exp.mpr ?_)
            set μ' := ((S.erase x).card : ℝ) / m
            have hμ'_pos : 0 < μ' := div_pos (Nat.cast_pos.mpr hpos) hm_pos
            have hμ'_lt1 : μ' < 1 :=
              lt_of_le_of_lt (div_le_div_of_nonneg_right
                (by dsimp only [n]; exact_mod_cast Finset.card_erase_le) hm_pos.le) hnm_lt
            have hq := sq_div_two_mul_add_le_chernoffPhi hμ'_pos (by linarith : 0 ≤ 3 * lam)
            have hge : lam ≤ (3 * lam) ^ 2 / (2 * μ' + 3 * lam) := by
              rw [le_div_iff₀ (by linarith)]; nlinarith
            linarith
        calc tabProb {T | ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|}
            ≤ ∑ x ∈ S, tabProb {T | ((S.erase x).card : ℝ) / m + 3 * lam ≤
                (queryLoad T (S.erase x) x id : ℝ)} :=
              (tabProb_mono hcover).trans (tabProb_biUnion_le S _)
          _ ≤ ∑ _x ∈ S, Real.exp (-lam) := Finset.sum_le_sum heach
          _ = n * Real.exp (-lam) := by simp [n]
          _ ≤ 4 * n ^ 1 * Real.exp (-lam) := by rw [pow_one]; nlinarith [Real.exp_pos (-lam)]
    | succ k =>
      let c_ih : ℕ := k + 1
      let c' : ℕ := k + 2
      obtain ⟨C_ih, B_ih, hC_ih, hB_ih, hIH⟩ := ih (by omega : 1 ≤ c_ih)
      refine ⟨12 * (1 + C_ih), B_ih + 4, by linarith, by linarith, ?_⟩
      intro w α _ _ S hS lam hlam n m
      have hn_ge1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hS
      have hn_le_pow : n ≤ n ^ c' := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ c' := pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ c')
      let i₀ : Fin c' := 0
      let sliceOf (a : α) : Finset (Fin c_ih → α) := (S.filter fun x => x i₀ = a).image i₀.removeNth
      have hslice_card : ∀ a : α, (sliceOf a).card = (S.filter fun x => x i₀ = a).card :=
        card_image_removeNth_filter i₀ S
      let Bad : Set (SimpleTabSeed c_ih α w) :=
        ⋃ a ∈ S.image (· i₀), {T' | ∃ y : Fin (2 ^ w),
          C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) <
            |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m|}
      have hBad : tabProb Bad ≤ B_ih * n ^ c' * Real.exp (-lam) := by
        have hunion := tabProb_biUnion_le (S.image (· i₀)) fun a =>
          {T' : SimpleTabSeed c_ih α w | ∃ y : Fin (2 ^ w),
            C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) <
              |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m|}
        have heach : ∀ a ∈ S.image (· i₀),
            tabProb {T' : SimpleTabSeed c_ih α w | ∃ y : Fin (2 ^ w),
              C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) <
                |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m|} ≤
              B_ih * n ^ c_ih * Real.exp (-lam) := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hxS, rfl⟩
          have hne : 1 ≤ (sliceOf (x i₀)).card := by
            rw [hslice_card]
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, rfl⟩⟩
          have hle_n : ((sliceOf (x i₀)).card : ℝ) ≤ n := by
            rw [hslice_card]; dsimp only [n]; exact_mod_cast Finset.card_filter_le _ _
          exact (hIH (sliceOf (x i₀)) hne hlam).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle_n _)
                (by linarith)) (Real.exp_pos _).le)
        have himg_le : ((S.image (· i₀)).card : ℝ) ≤ n := by
          dsimp only [n]; exact_mod_cast Finset.card_image_le
        calc tabProb Bad
            ≤ ∑ _a ∈ S.image (· i₀), (B_ih * n ^ c_ih * Real.exp (-lam)) :=
              hunion.trans (Finset.sum_le_sum heach)
          _ = ((S.image (· i₀)).card : ℝ) * (B_ih * n ^ c_ih * Real.exp (-lam)) := by simp
          _ ≤ n * (B_ih * n ^ c_ih * Real.exp (-lam)) :=
              mul_le_mul_of_nonneg_right himg_le (by positivity)
          _ = B_ih * n ^ c' * Real.exp (-lam) := by
              have : c' = c_ih + 1 := rfl
              rw [this, pow_succ']; ring
      have hgood : ∀ (T' : SimpleTabSeed c_ih α w), T' ∉ Bad → ∀ (a : α) (y : Fin (2 ^ w)),
          |(simpleTabLoad T' (sliceOf a) y : ℝ) - ((sliceOf a).card : ℝ) / m| ≤
            C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) := by
        intro T' hT' a y
        by_cases ha : a ∈ S.image (· i₀)
        · have hnot : ¬(∃ y' : Fin (2 ^ w),
              C_ih * max (Real.sqrt ((((sliceOf a).card : ℝ) / m) * lam ^ c_ih)) (lam ^ c_ih) <
                |(simpleTabLoad T' (sliceOf a) y' : ℝ) - ((sliceOf a).card : ℝ) / m|) :=
            fun h => hT' (Set.mem_iUnion₂.mpr ⟨a, ha, h⟩)
          push Not at hnot
          exact hnot y
        · have hempty : S.filter (fun x => x i₀ = a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx heq; exact ha (Finset.mem_image.mpr ⟨x, hx, heq⟩)
          have hse : sliceOf a = ∅ := by simp [sliceOf, hempty]
          simp only [hse, simpleTabLoad_empty, Finset.card_empty, Nat.cast_zero,
            zero_div, sub_self, abs_zero]
          positivity
      let dev : ℝ := 12 * (1 + C_ih) * max (Real.sqrt ((n / m) * lam ^ c')) (lam ^ c')
      refine (tabProb_le_of_split i₀
        (E := {T : SimpleTabSeed c' α w | ∃ b : Fin (2 ^ w),
          dev < |(simpleTabLoad T S b : ℝ) - n / m|})
        (Bad := Bad) (bound := 4 * n ^ c' * Real.exp (-lam))
        (by positivity) ?_).trans (by
          have : (B_ih + 4) * n ^ c' * Real.exp (-lam) =
              B_ih * n ^ c' * Real.exp (-lam) + 4 * n ^ c' * Real.exp (-lam) := by ring
          linarith)
      intro T' hT'
      by_cases hmn : (2 ^ w) ≤ S.card
      · have hcover_bins : {t : α → Fin (2 ^ w) |
              (splitTabSeed i₀).symm (T', t) ∈
                {T | ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|}} ⊆
            ⋃ b ∈ (Finset.univ : Finset (Fin (2 ^ w))),
              {t | dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) - n / m|} := by
          intro t ⟨b, hb⟩
          exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, hb⟩
        have hm_le_n : m ≤ n := by dsimp only [n, m]; exact_mod_cast hmn
        calc ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
                {t | (splitTabSeed i₀).symm (T', t) ∈
                  {T | ∃ b : Fin (2 ^ w), dev < |(simpleTabLoad T S b : ℝ) - n / m|}}).toReal
            ≤ ∑ b : Fin (2 ^ w),
                ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
                  {t | dev < |(simpleTabLoad ((splitTabSeed i₀).symm (T', t)) S b : ℝ) -
                    n / m|}).toReal :=
              (unif_mono_toReal hcover_bins).trans (unif_biUnion_toReal_le Finset.univ _)
          _ ≤ ∑ _b : Fin (2 ^ w), (4 * Real.exp (-lam)) :=
              Finset.sum_le_sum fun b _ => cond_manyBalls_bin_le hC_ih hlam S hS T' b (hgood T' hT')
          _ = m * (4 * Real.exp (-lam)) := by simp [m]
          _ ≤ 4 * n ^ c' * Real.exp (-lam) := by nlinarith [Real.exp_pos (-lam)]
      · have hsp := cond_manyBalls_sparse_le hC_ih hlam S hS (not_le.mp hmn) T' (hgood T' hT')
        exact hsp.trans (by nlinarith [Real.exp_pos (-lam)])

/-- **Theorem 2.5 (`thm:tab-chernoff`), Part 2 (`main.tex:379`)**:
When `n ≥ 2` balls are hashed by `c`-character simple tabulation hashing into
`m = 2 ^ w ≤ n^{1 - 1/(2c)}` bins, for every constant `γ > 0`, there exists `C > 0` (depending
only on `c` and `γ`) such that with probability at least `1 - n^{-γ}`, every bin `b`
simultaneously satisfies `|L(b) - n / m| ≤ C √((n / m) log^c n)`. -/
theorem patrascu_thorup_many_balls {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)), 2 ≤ S.card →
        ((2 ^ w : ℕ) : ℝ) ≤ (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) →
        let n : ℝ := (S.card : ℝ)
        let m : ℝ := ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
          C * Real.sqrt ((n / m) * (Real.log n) ^ c) <
            |(simpleTabLoad T S b : ℝ) - n / m|} ≤ n ^ (-γ) := by
  obtain ⟨C_c, B_c, hC_c, hB_c, hInd⟩ := simpleTab_allBins_dev_ind.{u} c hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (γ + (c : ℝ) + 1) + (Real.log B_c + 1) / Real.log 2
  have hA_pos : 0 < A := by
    have hlogB_nn : 0 ≤ Real.log B_c := Real.log_nonneg hB_c
    dsimp only [A]; positivity
  let K_pow : ℝ := (2 * (c : ℝ) ^ 2 * A) ^ c
  have hK_pow_pos : 0 < K_pow := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    dsimp only [K_pow]; positivity
  let C : ℝ := C_c * max 1 (Real.sqrt K_pow) * Real.sqrt (A ^ c)
  have hC_pos : 0 < C := by
    have hmax_pos : 0 < max 1 (Real.sqrt K_pow) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro w α _ _ S hS hm_le n m
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hS
  have hn_pos : 0 < n := by linarith
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge2
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlogn_ge
  let lam : ℝ := A * Real.log n
  have hlam_ge : (γ + (c : ℝ) + 1) * Real.log n + Real.log B_c + 1 ≤ lam := by
    have hlogB_nn : 0 ≤ Real.log B_c := Real.log_nonneg hB_c
    have h1 : (Real.log B_c + 1) ≤ ((Real.log B_c + 1) / Real.log 2) * Real.log n := by
      calc Real.log B_c + 1
          = ((Real.log B_c + 1) / Real.log 2) * Real.log 2 := by
            rw [div_mul_cancel₀ _ hlog2_pos.ne']
        _ ≤ ((Real.log B_c + 1) / Real.log 2) * Real.log n :=
            mul_le_mul_of_nonneg_left hlogn_ge (by positivity)
    dsimp only [lam, A]; nlinarith
  have hlam_ge1 : 1 ≤ lam := by
    have hlogB_nn : 0 ≤ Real.log B_c := Real.log_nonneg hB_c
    have : 0 ≤ (γ + (c : ℝ) + 1) * Real.log n := by positivity
    linarith
  have hnm_ge : n ^ (1 / (2 * (c : ℝ))) ≤ n / m := by
    rw [le_div_iff₀ hm_pos]
    calc n ^ (1 / (2 * (c : ℝ))) * m
        ≤ n ^ (1 / (2 * (c : ℝ))) * n ^ (1 - 1 / (2 * (c : ℝ))) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = n ^ (1 / (2 * (c : ℝ)) + (1 - 1 / (2 * (c : ℝ)))) := (Real.rpow_add hn_pos _ _).symm
      _ = n := by rw [add_sub_cancel, Real.rpow_one]
  have hlog_pow : (Real.log n) ^ c ≤ (2 * (c : ℝ) ^ 2) ^ c * n ^ (1 / (2 * (c : ℝ))) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    let αe : ℝ := 1 / (2 * (c : ℝ) ^ 2)
    have hαe_pos : 0 < αe := by positivity
    have hlog_le : αe * Real.log n ≤ n ^ αe := by
      have h1 : Real.log (n ^ αe) ≤ n ^ αe - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hlog_le2 : Real.log n ≤ (2 * (c : ℝ) ^ 2) * n ^ αe := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 2 * (c : ℝ) ^ 2 by positivity)
      have hcancel : (2 * (c : ℝ) ^ 2) * (αe * Real.log n) = Real.log n := by
        dsimp only [αe]; field_simp
      linarith
    calc (Real.log n) ^ c
        ≤ ((2 * (c : ℝ) ^ 2) * n ^ αe) ^ c := pow_le_pow_left₀ hlogn_pos.le hlog_le2 c
      _ = (2 * (c : ℝ) ^ 2) ^ c * (n ^ αe) ^ c := mul_pow _ _ _
      _ = (2 * (c : ℝ) ^ 2) ^ c * n ^ (1 / (2 * (c : ℝ))) := by
          rw [← Real.rpow_natCast (n ^ αe), ← Real.rpow_mul hn_pos.le]
          congr 2; dsimp only [αe]; field_simp
  have hlam_pow_le : lam ^ c ≤ K_pow * (n / m) := by
    calc lam ^ c = A ^ c * (Real.log n) ^ c := mul_pow A (Real.log n) c
      _ ≤ A ^ c * ((2 * (c : ℝ) ^ 2) ^ c * n ^ (1 / (2 * (c : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = K_pow * n ^ (1 / (2 * (c : ℝ))) := by
          dsimp only [K_pow]; rw [← mul_assoc, ← mul_pow, mul_comm A]
      _ ≤ K_pow * (n / m) := mul_le_mul_of_nonneg_left hnm_ge hK_pow_pos.le
  have hdev_le : C_c * max (Real.sqrt ((n / m) * lam ^ c)) (lam ^ c) ≤
      C * Real.sqrt ((n / m) * (Real.log n) ^ c) := by
    have hlam_le_sqrt : lam ^ c ≤ Real.sqrt K_pow * Real.sqrt ((n / m) * lam ^ c) := by
      rw [← Real.sqrt_mul hK_pow_pos.le]
      calc lam ^ c = Real.sqrt ((lam ^ c) * (lam ^ c)) := (Real.sqrt_mul_self (by positivity)).symm
        _ ≤ Real.sqrt (K_pow * ((n / m) * lam ^ c)) := by
            refine Real.sqrt_le_sqrt ?_
            have : lam ^ c * lam ^ c ≤ (K_pow * (n / m)) * lam ^ c :=
              mul_le_mul_of_nonneg_right hlam_pow_le (by positivity)
            linarith
    have hmax_le : max (Real.sqrt ((n / m) * lam ^ c)) (lam ^ c) ≤
        max 1 (Real.sqrt K_pow) * Real.sqrt ((n / m) * lam ^ c) := by
      refine max_le ?_ ?_
      · calc Real.sqrt ((n / m) * lam ^ c)
            = 1 * Real.sqrt ((n / m) * lam ^ c) := (one_mul _).symm
          _ ≤ max 1 (Real.sqrt K_pow) * Real.sqrt ((n / m) * lam ^ c) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      · exact hlam_le_sqrt.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hsqrt_split : Real.sqrt ((n / m) * lam ^ c) =
        Real.sqrt (A ^ c) * Real.sqrt ((n / m) * (Real.log n) ^ c) := by
      have : (n / m) * lam ^ c = A ^ c * ((n / m) * (Real.log n) ^ c) := by
        dsimp only [lam]; rw [mul_pow]; ring
      rw [this, Real.sqrt_mul (by positivity)]
    calc C_c * max (Real.sqrt ((n / m) * lam ^ c)) (lam ^ c)
        ≤ C_c * (max 1 (Real.sqrt K_pow) * Real.sqrt ((n / m) * lam ^ c)) :=
          mul_le_mul_of_nonneg_left hmax_le (by linarith)
      _ = C * Real.sqrt ((n / m) * (Real.log n) ^ c) := by
          rw [hsqrt_split]; dsimp only [C]; ring
  have hsub : {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
        C * Real.sqrt ((n / m) * (Real.log n) ^ c) < |(simpleTabLoad T S b : ℝ) - n / m|} ⊆
      {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
        C_c * max (Real.sqrt ((n / m) * lam ^ c)) (lam ^ c) <
          |(simpleTabLoad T S b : ℝ) - n / m|} := fun T ⟨b, hb⟩ =>
    ⟨b, lt_of_le_of_lt hdev_le hb⟩
  have hprob := (tabProb_mono hsub).trans (hInd S (by omega) hlam_ge1)
  refine hprob.trans ?_
  calc B_c * n ^ c * Real.exp (-lam)
      = Real.exp (Real.log B_c + (c : ℝ) * Real.log n - lam) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), mul_comm (c : ℝ) (Real.log n),
          ← Real.rpow_def_of_pos hn_pos, Real.rpow_natCast, Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-γ * Real.log n) := Real.exp_le_exp.mpr (by linarith)
    _ = n ^ (-γ) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring

end Papers.arxiv_2603_00898
