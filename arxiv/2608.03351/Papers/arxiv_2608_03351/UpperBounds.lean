module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_03351.Collage
public import Papers.arxiv_2608_03351.LexParseBasic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified `O(δ(S) log n)` Upper Bounds and Sensitivity / Ratio Upper Bounds

This module proves the elementary dyadic-bucket upper bound `m ≤ 21 * δ(S) * log₂ |S|` for
any maximal phrase factorization respecting a shift-invariant linear order on positions,
yielding both `z(S) = O(δ(S) log |S|)` and `v(S) = O(δ(S) log |S|)` unconditionally under
standard Lean axioms. From these bounds and Property `prop:delta_concatenation`, we prove
Theorem `thm:upper_bounds` (`main.tex` lines 276--329) as well as the `O(log n)` upper bounds
on `Ratio_{z,c}(n)` and `Ratio_{v,z}(n)` used in Sections 4.1 and 4.2.

## Main results

* `Papers.arxiv_2608_03351.lzSize_le_delta_log`:
  `z(S) ≤ (21 / Real.log 2) * δ(S) * Real.log |S|` for `|S| ≥ 2`.
* `Papers.arxiv_2608_03351.lexParseSize_le_delta_log`:
  `v(S) ≤ (21 / Real.log 2) * δ(S) * Real.log |S|` for `|S| ≥ 2`.
* `Papers.arxiv_2608_03351.upper_bounds` (Theorem `thm:upper_bounds`):
  `DPre_z(n), DSub_z(n), Rev_z(n), Rot_z(n) ∈ O(log n)`.
* `Papers.arxiv_2608_03351.ratio_z_c_isBigO`: `Ratio_{z,c}(n) ∈ O(log n)`.
* `Papers.arxiv_2608_03351.ratio_v_z_isBigO`: `Ratio_{v,z}(n) ∈ O(log n)`.
-/

public section

namespace Papers.arxiv_2608_03351

open Asymptotics Filter

/-! ## Unified Phrase-Bucket Lemma (`O(δ(S) log n)`) -/

section UnifiedBound

/-- If a finite set `A ⊆ ℕ` is mapped by a `step`-separated increasing function `f` into
`[lo, hi)` with `hi - lo ≤ M * step`, then `A.card ≤ M`. -/
private theorem card_le_of_separated {A : Finset ℕ} {f : ℕ → ℕ} {lo hi step M : ℕ}
    (hstep : 0 < step)
    (hbounds : ∀ i ∈ A, lo ≤ f i ∧ f i < hi)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i < j → f i + step ≤ f j)
    (hM : hi - lo ≤ M * step) : A.card ≤ M := by
  have hcard : (Finset.range M).card = M := Finset.card_range M
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun i => (f i - lo) / step) ?_ ?_
  · intro i hiA
    rw [Finset.mem_coe, Finset.mem_range]
    have hb := hbounds i hiA
    rw [Nat.div_lt_iff_lt_mul hstep]
    omega
  · intro i hiA j hjA hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hsep i hiA j hjA hlt
      have hbi := hbounds i hiA
      have hbj := hbounds j hjA
      have hle : (f i - lo) / step + 1 ≤ (f j - lo) / step := by
        rw [← Nat.add_div_right _ hstep]
        exact Nat.div_le_div_right (by omega)
      omega
    · have h1 := hsep j hjA i hiA hgt
      have hbi := hbounds i hiA
      have hbj := hbounds j hjA
      have hle : (f j - lo) / step + 1 ≤ (f i - lo) / step := by
        rw [← Nat.add_div_right _ hstep]
        exact Nat.div_le_div_right (by omega)
      omega

/-- Unified dyadic-bucket upper bound: if `ws` is a factorization of a string `S` (`|S| ≥ 2`)
into nonempty phrases satisfying maximality with respect to a shift-invariant strict linear
order `lt` on positions `{0, ..., |S| - 1}`, then
`ws.length ≤ 1 + 20 * δ(S) * Nat.log 2 |S|`. -/
private theorem phrase_count_le_one_add_twenty_delta_natLog {α : Type*}
    {S : List α} (hS2 : 2 ≤ S.length)
    {ws : List (List α)} (hflat : ws.flatten = S) (hne : ∀ u ∈ ws, u ≠ [])
    (lt : ℕ → ℕ → Prop)
    (htrich : ∀ p < S.length, ∀ q < S.length, p ≠ q → lt p q ∨ lt q p)
    (hshift : ∀ p q k Δ, p + k ≤ S.length → q + k ≤ S.length → Δ < k → lt p q →
      (S.drop p).take k = (S.drop q).take k → lt (p + Δ) (q + Δ))
    (hmax : ∀ i (hi : i + 1 < ws.length), ∀ q < S.length, lt q (phraseStart ws i) →
      (S.drop q).take ((ws[i]'(by omega)).length + 1) ≠
        (S.drop (phraseStart ws i)).take ((ws[i]'(by omega)).length + 1)) :
    (ws.length : ℝ) ≤ 1 + 20 * substringComplexity S * (Nat.log 2 S.length : ℝ) := by
  classical
  have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hδ1 : 1 ≤ substringComplexity S := one_le_substringComplexity hS_ne
  set T := Nat.log 2 S.length
  let B : ℕ → Finset ℕ := fun t =>
    (Finset.range (ws.length - 1)).filter
      (fun i => 2 ^ t ≤ (ws.getD i []).length + 1 ∧ (ws.getD i []).length + 1 < 2 ^ (t + 1))
  -- Every `i < ws.length - 1` falls in some bucket `t ∈ Icc 1 T`.
  have hcover : Finset.range (ws.length - 1) ⊆ (Finset.Icc 1 T).biUnion B := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_lt : i < ws.length := by omega
    have hget : ws.getD i [] = ws[i] := by simp [List.getD_eq_getElem?_getD, hi_lt]
    have hpos : 1 ≤ ws[i].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hi_lt))
    have hle_S : ws[i].length + 1 ≤ S.length := by
      have h1 := phraseStart_add_length_le ws (i := i + 1) (by omega)
      rw [phraseStart_succ ws hi_lt, hflat] at h1
      have hpos' : 1 ≤ (ws[i + 1]'(by omega)).length :=
        List.length_pos_of_ne_nil (hne _ (List.getElem_mem (by omega)))
      omega
    set t := Nat.log 2 (ws[i].length + 1)
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.le_log_of_pow_le (by omega) (by omega)
    · exact Nat.log_mono_right hle_S
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hi, ?_, ?_⟩
      · rw [hget]; exact Nat.pow_log_le_self 2 (by omega)
      · rw [hget]; exact Nat.lt_pow_succ_log_self (by omega) _
  -- Bound each bucket `B t` (`1 ≤ t ≤ T`) by `20 * δ(S)`.
  have hbucket : ∀ t ∈ Finset.Icc 1 T, ((B t).card : ℝ) ≤ 20 * substringComplexity S := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    set L := 2 ^ (t + 1)
    set k := 2 * L
    set step := 2 ^ (t - 1)
    have hL_pos : 0 < L := Nat.two_pow_pos _
    have hstep_pos : 0 < step := Nat.two_pow_pos _
    have hL_eq : L = 4 * step := by
      have : t + 1 = (t - 1) + 2 := by omega
      rw [show L = 2 ^ (t + 1) from rfl, this, Nat.pow_add]
      ring
    have hk_eq : k = 8 * step := by omega
    -- Every `i ∈ B t` has `ws[i].length ≥ step` and `ws[i].length + 1 < L`.
    have hlen_bounds : ∀ i ∈ B t,
        ∃ hi : i + 1 < ws.length, step ≤ (ws[i]'(by omega)).length ∧
          (ws[i]'(by omega)).length + 1 < L := by
      intro i hiB
      rw [Finset.mem_filter, Finset.mem_range] at hiB
      have hi1 : i + 1 < ws.length := by omega
      have hget : ws.getD i [] = ws[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]
      rw [hget] at hiB
      have h2t : 2 ^ t = 2 * step := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
        ring
      refine ⟨hi1, by omega, hiB.2.2⟩
    have hsep_B : ∀ i ∈ B t, ∀ j ∈ B t, i < j →
        phraseStart ws i + step ≤ phraseStart ws j := by
      intro i hiB j hjB hij
      obtain ⟨hi1, hstep_i, _⟩ := hlen_bounds i hiB
      have h1 := phraseStart_mono ws (i := i + 1) (j := j) (by omega)
      rw [phraseStart_succ ws (by omega)] at h1
      omega
    -- Partition `B t` into head (`b_i < L`), tail (`b_i + 2L > n`), and middle blocks.
    let Bhead := (B t).filter (fun i => phraseStart ws i < L)
    let Btail := (B t).filter (fun i => S.length < phraseStart ws i + k)
    let Bmid := (B t).filter (fun i => L ≤ phraseStart ws i ∧ phraseStart ws i + k ≤ S.length)
    have hpart : (B t).card ≤ Bhead.card + Btail.card + Bmid.card := by
      have hsub : B t ⊆ Bhead ∪ Btail ∪ Bmid := by
        intro i hiB
        by_cases h1 : phraseStart ws i < L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiB, h1⟩))
        · by_cases h2 : S.length < phraseStart ws i + k
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiB, h2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hiB, ⟨by omega, by omega⟩⟩)
      calc
        (B t).card ≤ (Bhead ∪ Btail ∪ Bmid).card := Finset.card_le_card hsub
        _ ≤ (Bhead ∪ Btail).card + Bmid.card := Finset.card_union_le _ _
        _ ≤ Bhead.card + Btail.card + Bmid.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hhead : Bhead.card ≤ 4 := by
      refine card_le_of_separated (f := phraseStart ws) (lo := 0) (hi := L) (step := step)
        hstep_pos ?_ ?_ (by omega)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨Nat.zero_le _, hi.2⟩
      · intro i hi j hj hij
        exact hsep_B i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    have htail : Btail.card ≤ 8 := by
      refine card_le_of_separated (f := phraseStart ws) (lo := S.length - k) (hi := S.length)
        (step := step) hstep_pos ?_ ?_ (by omega)
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hi1, _, _⟩ := hlen_bounds i hi.1
        have hlt_S : phraseStart ws i < S.length := by
          have h1 := phraseStart_add_length_le ws (by omega : i < ws.length)
          have hpos : 0 < (ws[i]'(by omega)).length :=
            List.length_pos_of_ne_nil (hne _ (List.getElem_mem _))
          rw [hflat] at h1
          omega
        exact ⟨by omega, hlt_S⟩
      · intro i hi j hj hij
        exact hsep_B i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    -- Now bound `Bmid.card` via shifted length-`k` windows!
    let P := Bmid.biUnion (fun i => Finset.Icc (phraseStart ws i + 1 - L) (phraseStart ws i))
    have hP_sub : ∀ p ∈ P, p + k ≤ S.length ∧
        ∃ i ∈ Bmid, phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨i, hiM, hpI⟩ := hp
      rw [Finset.mem_Icc] at hpI
      have hcond := (Finset.mem_filter.mp hiM).2
      exact ⟨by omega, i, hiM, hpI.1, hpI.2⟩
    -- Injectivity of `p ↦ (S.drop p).take k` on `P`:
    have hP_card : P.card ≤ distinctSubstringsCount S k := by
      rw [distinctSubstringsCount_eq_card]
      refine Finset.card_le_card_of_injOn (fun p => (S.drop p).take k) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        obtain ⟨hpk, _⟩ := hP_sub p hp
        rw [mem_substringsOfLength_iff (by omega)]
        exact ⟨by rw [List.length_take, List.length_drop]; omega,
          (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe] at hp₁ hp₂
        by_contra hne_p
        obtain ⟨hp1k, i₁, hi1M, hi1_lo, hi1_hi⟩ := hP_sub p₁ hp₁
        obtain ⟨hp2k, i₂, hi2M, hi2_lo, hi2_hi⟩ := hP_sub p₂ hp₂
        have h1_lt : p₁ < S.length := by omega
        have h2_lt : p₂ < S.length := by omega
        have hcontra (pa pb : ℕ) (hpa : pa + k ≤ S.length) (hpb : pb + k ≤ S.length)
            (heq' : (S.drop pa).take k = (S.drop pb).take k) (hlt_ab : lt pa pb)
            (ib : ℕ) (hibM : ib ∈ Bmid)
            (hlo : phraseStart ws ib + 1 - L ≤ pb) (hhi : pb ≤ phraseStart ws ib) : False := by
          have hibB : ib ∈ B t := (Finset.mem_filter.mp hibM).1
          have hib_cond := (Finset.mem_filter.mp hibM).2
          obtain ⟨hib1, _, hlen_lt⟩ := hlen_bounds ib hibB
          set Δ := phraseStart ws ib - pb
          have hΔ_lt_L : Δ < L := by omega
          have hlt_shift : lt (pa + Δ) (pb + Δ) := hshift pa pb k Δ hpa hpb (by omega) hlt_ab heq'
          have hpbΔ : pb + Δ = phraseStart ws ib := by omega
          rw [hpbΔ] at hlt_shift
          have htake_sub : (S.drop (pa + Δ)).take ((ws[ib]'(by omega)).length + 1) =
              (S.drop (phraseStart ws ib)).take ((ws[ib]'(by omega)).length + 1) := by
            have hdrop := congrArg (fun l => (l.drop Δ).take ((ws[ib]'(by omega)).length + 1)) heq'
            rw [List.drop_take, List.drop_take, List.take_take, List.take_take,
              List.drop_drop, List.drop_drop,
              Nat.min_eq_left (by omega)] at hdrop
            rwa [hpbΔ] at hdrop
          exact hmax ib hib1 (pa + Δ) (by omega) hlt_shift htake_sub
        rcases htrich p₁ h1_lt p₂ h2_lt hne_p with hlt12 | hlt21
        · exact hcontra p₁ p₂ hp1k hp2k heq hlt12 i₂ hi2M hi2_lo hi2_hi
        · exact hcontra p₂ p₁ hp2k hp1k heq.symm hlt21 i₁ hi1M hi1_lo hi1_hi
    -- Double-counting pairs `(i, p) ∈ Bmid ×ˢ P` with `b_i + 1 - L ≤ p ≤ b_i`:
    have hdouble : Bmid.card * L ≤ 4 * P.card := by
      set pairs := (Bmid ×ˢ P).filter
        (fun x => phraseStart ws x.1 + 1 - L ≤ x.2 ∧ x.2 ≤ phraseStart ws x.1)
      have hleft : pairs.card = Bmid.card * L := by
        have h1 : pairs.card = ∑ i ∈ Bmid,
            (P.filter (fun p => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [h1]
        have heach : ∀ i ∈ Bmid,
            (P.filter (fun p => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)).card = L := by
          intro i hiM
          have hcond := (Finset.mem_filter.mp hiM).2
          have heq : P.filter (fun p => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i) =
              Finset.Icc (phraseStart ws i + 1 - L) (phraseStart ws i) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun h => h.2, fun h =>
              ⟨Finset.mem_biUnion.mpr ⟨i, hiM, Finset.mem_Icc.mpr h⟩, h⟩⟩
          rw [heq, Nat.card_Icc]
          omega
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      have hright : pairs.card ≤ 4 * P.card := by
        have h1 : pairs.card = ∑ p ∈ P,
            (Bmid.filter (fun i => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)).card := by
          have hcard_p : ∀ (A B : Finset ℕ) (Q : ℕ → ℕ → Prop)
              [DecidablePred (fun x : ℕ × ℕ => Q x.1 x.2)]
              [∀ p, DecidablePred (fun i => Q i p)],
              ((A ×ˢ B).filter (fun x => Q x.1 x.2)).card =
                ∑ p ∈ B, (A.filter (fun i => Q i p)).card := by
            intro A B Q _ _
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact hcard_p Bmid P (fun i p => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)
        rw [h1]
        have heach : ∀ p ∈ P,
            (Bmid.filter (fun i => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)).card ≤
              4 := by
          intro p _
          refine card_le_of_separated (f := phraseStart ws) (lo := p) (hi := p + L) (step := step)
            hstep_pos ?_ ?_ (by omega)
          · intro i hi
            rw [Finset.mem_filter] at hi
            have hcond := (Finset.mem_filter.mp hi.1).2
            exact ⟨hi.2.2, by omega⟩
          · intro i hi j hj hij
            exact hsep_B i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
              j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 hij
        calc
          ∑ p ∈ P, (Bmid.filter (fun i => phraseStart ws i + 1 - L ≤ p ∧ p ≤ phraseStart ws i)).card
            ≤ ∑ _p ∈ P, 4 := Finset.sum_le_sum heach
          _ = P.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 4 * P.card := Nat.mul_comm _ _
      omega
    have hmid_real : (Bmid.card : ℝ) ≤ 8 * substringComplexity S := by
      have hL_real : (0 : ℝ) < (L : ℝ) := by positivity
      have h1 : (Bmid.card : ℝ) * (L : ℝ) ≤ 4 * (distinctSubstringsCount S k : ℝ) := by
        have hnat : Bmid.card * L ≤ 4 * distinctSubstringsCount S k :=
          hdouble.trans (Nat.mul_le_mul_left 4 hP_card)
        exact_mod_cast hnat
      have h2 := distinctSubstringsCount_le_mul_substringComplexity S k
      have hk_real : (k : ℝ) = 2 * (L : ℝ) := by exact_mod_cast rfl
      rw [hk_real] at h2
      nlinarith
    have hB_real : ((B t).card : ℝ) ≤ (Bhead.card : ℝ) + (Btail.card : ℝ) + (Bmid.card : ℝ) := by
      exact_mod_cast hpart
    have hhead_real : (Bhead.card : ℝ) ≤ 4 := by exact_mod_cast hhead
    have htail_real : (Btail.card : ℝ) ≤ 8 := by exact_mod_cast htail
    linarith
  -- Sum over all `T = Nat.log 2 S.length` buckets.
  have hsum : ((ws.length - 1 : ℕ) : ℝ) ≤ 20 * substringComplexity S * (T : ℝ) := by
    have hnat : ws.length - 1 ≤ ∑ t ∈ Finset.Icc 1 T, (B t).card := by
      calc
        ws.length - 1 = (Finset.range (ws.length - 1)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.Icc 1 T).biUnion B).card := Finset.card_le_card hcover
        _ ≤ ∑ t ∈ Finset.Icc 1 T, (B t).card := Finset.card_biUnion_le
    have hreal : ((ws.length - 1 : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, ((B t).card : ℝ) := by
      exact_mod_cast hnat
    calc
      ((ws.length - 1 : ℕ) : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 T, ((B t).card : ℝ) := hreal
      _ ≤ ∑ _t ∈ Finset.Icc 1 T, (20 * substringComplexity S) := Finset.sum_le_sum hbucket
      _ = ((Finset.Icc 1 T).card : ℝ) * (20 * substringComplexity S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (T : ℝ) * (20 * substringComplexity S) := by rw [Nat.card_Icc]; simp
      _ = 20 * substringComplexity S * (T : ℝ) := by ring
  have hws_le : (ws.length : ℝ) ≤ 1 + ((ws.length - 1 : ℕ) : ℝ) := by
    have : ws.length ≤ 1 + (ws.length - 1) := by omega
    exact_mod_cast this
  linarith

private theorem natLog_two_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at hlog

/-- Explicit `O(δ(S) log |S|)` upper bound on `z(S)`: for every string `S` with `|S| ≥ 2`,
`z(S) ≤ (21 / Real.log 2) * δ(S) * Real.log |S|`. -/
theorem lzSize_le_delta_log {α : Type*} {S : List α} (hS2 : 2 ≤ S.length) :
    (lzSize S : ℝ) ≤ (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) := by
  classical
  rw [lzSize_eq_length_lzParse]
  have h1 := phrase_count_le_one_add_twenty_delta_natLog hS2 (flatten_lzParse S)
    (fun u hu => ne_nil_of_isLZLikeFrom (isLZLike_iff.mp (isLZLike_lzParse S)).2 u hu)
    (fun p q => p < q)
    (fun p _ q _ hne => lt_or_gt_of_ne hne)
    (fun _ _ _ _ _ _ _ hlt _ => by omega)
    (fun i hi q _ hlt => lzParse_no_earlier_succ S hi q hlt)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_ge1 : (1 : ℝ) ≤ (Nat.log 2 S.length : ℝ) := by
    have hle : 1 ≤ Nat.log 2 S.length := Nat.le_log_of_pow_le (by omega) (by omega)
    exact_mod_cast hle
  have hT_le : (Nat.log 2 S.length : ℝ) ≤ Real.log (S.length : ℝ) / Real.log 2 :=
    natLog_two_le_log_div_log_two (by omega)
  have hδ1 : 1 ≤ substringComplexity S :=
    one_le_substringComplexity (List.ne_nil_of_length_pos (by omega))
  calc
    ((lzParse S).length : ℝ)
      ≤ 1 + 20 * substringComplexity S * (Nat.log 2 S.length : ℝ) := h1
    _ ≤ 21 * substringComplexity S * (Nat.log 2 S.length : ℝ) := by nlinarith
    _ ≤ 21 * substringComplexity S * (Real.log (S.length : ℝ) / Real.log 2) := by
        have h21 : 0 ≤ 21 * substringComplexity S := by linarith
        exact mul_le_mul_of_nonneg_left hT_le h21
    _ = (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) := by ring

/-- Explicit `O(δ(S) log |S|)` upper bound on `v(S)`: for every string `S` with `|S| ≥ 2`,
`v(S) ≤ (21 / Real.log 2) * δ(S) * Real.log |S|`. -/
theorem lexParseSize_le_delta_log {α : Type*} [LinearOrder α] {S : List α} (hS2 : 2 ≤ S.length) :
    (lexParseSize S : ℝ) ≤ (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) := by
  rw [lexParseSize_eq_length_lexParse]
  have h1 := phrase_count_le_one_add_twenty_delta_natLog hS2 (flatten_lexParse S)
    (fun _ hu => ne_nil_of_mem_lexParse hu)
    (fun p q => S.drop p < S.drop q)
    (fun p hp q hq hne => by
      have hne_s : S.drop p ≠ S.drop q := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_drop] at hlen
        omega
      exact lt_or_gt_of_ne hne_s)
    (fun p q k Δ _ _ hΔ hlt heq => by
      have htake : (S.drop p).take Δ = (S.drop q).take Δ := by
        have := congrArg (List.take Δ) heq
        simpa [List.take_take, Nat.min_eq_left hΔ.le] using this
      have hdrop := drop_lt_drop_of_take_eq hlt htake
      rw [List.drop_drop, List.drop_drop] at hdrop
      simpa [Nat.add_comm] using hdrop)
    (fun i hi q hq hlt => lexParse_no_smaller_succ S hi q hq hlt)
  have hT_ge1 : (1 : ℝ) ≤ (Nat.log 2 S.length : ℝ) := by
    have hle : 1 ≤ Nat.log 2 S.length := Nat.le_log_of_pow_le (by omega) (by omega)
    exact_mod_cast hle
  have hT_le : (Nat.log 2 S.length : ℝ) ≤ Real.log (S.length : ℝ) / Real.log 2 :=
    natLog_two_le_log_div_log_two (by omega)
  have hδ1 : 1 ≤ substringComplexity S :=
    one_le_substringComplexity (List.ne_nil_of_length_pos (by omega))
  calc
    ((lexParse S).length : ℝ)
      ≤ 1 + 20 * substringComplexity S * (Nat.log 2 S.length : ℝ) := h1
    _ ≤ 21 * substringComplexity S * (Nat.log 2 S.length : ℝ) := by nlinarith
    _ ≤ 21 * substringComplexity S * (Real.log (S.length : ℝ) / Real.log 2) := by
        have h21 : 0 ≤ 21 * substringComplexity S := by linarith
        exact mul_le_mul_of_nonneg_left hT_le h21
    _ = (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) := by ring

/-- Uniform bound for any string `X` of length at most `n` (`n ≥ 2`):
`z(X) ≤ (21 / Real.log 2) * δ(X) * Real.log n`. -/
theorem lzSize_le_delta_log_of_length_le {α : Type*} {X : List α} {n : ℕ}
    (hn : 2 ≤ n) (hXn : X.length ≤ n) :
    (lzSize X : ℝ) ≤ (21 / Real.log 2) * substringComplexity X * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  by_cases hX2 : 2 ≤ X.length
  · have h1 := lzSize_le_delta_log hX2
    have hlog_le : Real.log (X.length : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hXn)
    have hcoeff : 0 ≤ (21 / Real.log 2) * substringComplexity X := by
      have := substringComplexity_nonneg X
      positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hlog_le hcoeff)
  · by_cases hX0 : X = []
    · subst hX0
      simp only [lzSize_nil, Nat.cast_zero]
      have := substringComplexity_nonneg ([] : List α)
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := le_trans hlog2.le hlogn
      positivity
    · have hXlen1 : X.length = 1 := by
        have := List.length_pos_of_ne_nil hX0; omega
      have hz1 : (lzSize X : ℝ) ≤ 1 := by
        have := lzSize_le_length X
        exact_mod_cast (by omega : lzSize X ≤ 1)
      have hδ1 : 1 ≤ substringComplexity X := one_le_substringComplexity hX0
      have hratio : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn
      have h21 : 1 ≤ (21 / Real.log 2) * substringComplexity X * Real.log (n : ℝ) := by
        have : (21 / Real.log 2) * substringComplexity X * Real.log (n : ℝ) =
            21 * substringComplexity X * (Real.log (n : ℝ) / Real.log 2) := by ring
        rw [this]
        nlinarith
      exact hz1.trans h21

end UnifiedBound

/-! ## Theorem `thm:upper_bounds` and Worst-Case Ratio Upper Bounds -/

section MainUpperBounds

variable {α : Type*}

/-- Pointwise `O(log n)` upper bounds for all four sensitivities of `z` at every `n ≥ 2`. -/
theorem dPre_z_le {n : ℕ} (hn : 2 ≤ n) :
    dPre (fun S : List α => (lzSize S : ℝ)) n ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine dPre_le (by positivity) fun S T hlen => ?_
  have hST_ne : S ++ T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize (S ++ T) : ℝ) := by exact_mod_cast lzSize_pos hST_ne
  rw [div_le_iff₀ hz_pos]
  have hT_len : T.length ≤ n := by rw [List.length_append] at hlen; omega
  calc
    (lzSize T : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity T * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn hT_len
    _ ≤ (21 / Real.log 2) * substringComplexity (S ++ T) * Real.log (n : ℝ) := by
        have hδ := substringComplexity_mono_infix (List.suffix_append S T).isInfix
        have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
        nlinarith
    _ ≤ (21 / Real.log 2) * (lzSize (S ++ T) : ℝ) * Real.log (n : ℝ) := by
        have hδ := substringComplexity_le_lzSize (S ++ T)
        have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
        nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize (S ++ T) : ℝ) := by ring

theorem dSub_z_le {n : ℕ} (hn : 2 ≤ n) :
    dSub (fun S : List α => (lzSize S : ℝ)) n ≤ (63 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine dSub_le (by positivity) fun A B C hlen => ?_
  have hABC_ne : A ++ B ++ C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize (A ++ B ++ C) : ℝ) := by exact_mod_cast lzSize_pos hABC_ne
  rw [div_le_iff₀ hz_pos]
  have hAC_len : (A ++ C).length ≤ n := by simp only [List.length_append] at hlen ⊢; omega
  have hδA : substringComplexity A ≤ substringComplexity (A ++ B ++ C) :=
    substringComplexity_mono_infix ((List.prefix_append A B).trans (List.prefix_append _ C)).isInfix
  have hδC : substringComplexity C ≤ substringComplexity (A ++ B ++ C) :=
    substringComplexity_mono_infix (List.suffix_append (A ++ B) C).isInfix
  have hδ1 : 1 ≤ substringComplexity (A ++ B ++ C) := one_le_substringComplexity hABC_ne
  have hδAC : substringComplexity (A ++ C) ≤ 3 * substringComplexity (A ++ B ++ C) := by
    linarith [delta_concatenation A C]
  have hδz := substringComplexity_le_lzSize (A ++ B ++ C)
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize (A ++ C) : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity (A ++ C) * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn hAC_len
    _ ≤ (21 / Real.log 2) * (3 * (lzSize (A ++ B ++ C) : ℝ)) * Real.log (n : ℝ) := by nlinarith
    _ = (63 / Real.log 2) * Real.log (n : ℝ) * (lzSize (A ++ B ++ C) : ℝ) := by ring

theorem revSens_z_le {n : ℕ} (hn : 2 ≤ n) :
    revSens (fun S : List α => (lzSize S : ℝ)) n ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine revSens_le (by positivity) fun T hlen => ?_
  have hT_ne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize T : ℝ) := by exact_mod_cast lzSize_pos hT_ne
  rw [div_le_iff₀ hz_pos]
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize T.reverse : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity T.reverse * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn (by simp [hlen])
    _ = (21 / Real.log 2) * substringComplexity T * Real.log (n : ℝ) := by
        rw [substringComplexity_reverse]
    _ ≤ (21 / Real.log 2) * (lzSize T : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_lzSize T; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize T : ℝ) := by ring

theorem rotSens_z_le {n : ℕ} (hn : 2 ≤ n) :
    rotSens (fun S : List α => (lzSize S : ℝ)) n ≤ (63 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine rotSens_le (by positivity) fun S T hlen => ?_
  have hST_ne : S ++ T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize (S ++ T) : ℝ) := by exact_mod_cast lzSize_pos hST_ne
  rw [div_le_iff₀ hz_pos]
  have hTS_len : (T ++ S).length ≤ n := by simp only [List.length_append] at hlen ⊢; omega
  have hδS : substringComplexity S ≤ substringComplexity (S ++ T) :=
    substringComplexity_mono_infix (List.prefix_append S T).isInfix
  have hδT : substringComplexity T ≤ substringComplexity (S ++ T) :=
    substringComplexity_mono_infix (List.suffix_append S T).isInfix
  have hδ1 : 1 ≤ substringComplexity (S ++ T) := one_le_substringComplexity hST_ne
  have hδTS : substringComplexity (T ++ S) ≤ 3 * substringComplexity (S ++ T) := by
    linarith [delta_concatenation T S]
  have hδz := substringComplexity_le_lzSize (S ++ T)
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize (T ++ S) : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity (T ++ S) * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn hTS_len
    _ ≤ (21 / Real.log 2) * (3 * (lzSize (S ++ T) : ℝ)) * Real.log (n : ℝ) := by nlinarith
    _ = (63 / Real.log 2) * Real.log (n : ℝ) * (lzSize (S ++ T) : ℝ) := by ring

/-- **Theorem `thm:upper_bounds`** (`main.tex` lines 276--329):
For each of prefix deletion (`DPre`), substring deletion (`DSub`), string reversal (`Rev`),
and cyclic rotation (`Rot`), the multiplicative sensitivity of the LZ factorization is
`O(log n)`. -/
theorem upper_bounds :
    (fun n : ℕ => dPre (fun S : List α => (lzSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) ∧
    (fun n : ℕ => dSub (fun S : List α => (lzSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) ∧
    (fun n : ℕ => revSens (fun S : List α => (lzSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) ∧
    (fun n : ℕ => rotSens (fun S : List α => (lzSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  have hlog_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ Real.log (n : ℝ) := fun n hn =>
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine IsBigO.of_bound (21 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (dPre_nonneg (fun S => Nat.cast_nonneg _) n),
      Real.norm_of_nonneg (hlog_nn n hn)]
    exact dPre_z_le hn
  · refine IsBigO.of_bound (63 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (dSub_nonneg (fun S => Nat.cast_nonneg _) n),
      Real.norm_of_nonneg (hlog_nn n hn)]
    exact dSub_z_le hn
  · refine IsBigO.of_bound (21 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (revSens_nonneg (fun S => Nat.cast_nonneg _) n),
      Real.norm_of_nonneg (hlog_nn n hn)]
    exact revSens_z_le hn
  · refine IsBigO.of_bound (63 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (rotSens_nonneg (fun S => Nat.cast_nonneg _) n),
      Real.norm_of_nonneg (hlog_nn n hn)]
    exact rotSens_z_le hn

/-- Pointwise bound `Ratio_{z,c}(n) ≤ (21 / log 2) * log n` for `n ≥ 2`. -/
theorem worstCaseRatio_z_c_le {n : ℕ} (hn : 2 ≤ n) :
    worstCaseRatio (fun S : List α => (lzSize S : ℝ)) (fun S : List α => (collageSize S : ℝ)) n ≤
      (21 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine worstCaseRatio_le (by positivity) fun S hlen => ?_
  have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_pos : (0 : ℝ) < (collageSize S : ℝ) := by exact_mod_cast collageSize_pos hS_ne
  rw [div_le_iff₀ hc_pos]
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize S : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity S * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn hlen.le
    _ ≤ (21 / Real.log 2) * (collageSize S : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_collageSize S; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (collageSize S : ℝ) := by ring

/-- Upper bound `Ratio_{z,c}(n) ∈ O(log n)` (Section 2.2 / 4.1 of `arXiv:2608.03351`). -/
theorem ratio_z_c_isBigO :
    (fun n : ℕ =>
      worstCaseRatio (fun S : List α => (lzSize S : ℝ))
        (fun S : List α => (collageSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (21 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  rw [Real.norm_of_nonneg (worstCaseRatio_nonneg (fun _ => Nat.cast_nonneg _)
      (fun _ => Nat.cast_nonneg _) n),
    Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  exact worstCaseRatio_z_c_le hn

/-- Pointwise bound `Ratio_{v,z}(n) ≤ (21 / log 2) * log n` for `n ≥ 2`. -/
theorem worstCaseRatio_v_z_le [LinearOrder α] {n : ℕ} (hn : 2 ≤ n) :
    worstCaseRatio (fun S : List α => (lexParseSize S : ℝ))
      (fun S : List α => (lzSize S : ℝ)) n ≤
      (21 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine worstCaseRatio_le (by positivity) fun S hlen => ?_
  have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize S : ℝ) := by exact_mod_cast lzSize_pos hS_ne
  rw [div_le_iff₀ hz_pos]
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lexParseSize S : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity S * Real.log (S.length : ℝ) :=
        lexParseSize_le_delta_log (by omega)
    _ = (21 / Real.log 2) * substringComplexity S * Real.log (n : ℝ) := by rw [hlen]
    _ ≤ (21 / Real.log 2) * (lzSize S : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_lzSize S; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize S : ℝ) := by ring

/-- Upper bound `Ratio_{v,z}(n) ∈ O(log n)` (Section 2.2 / 4.2 of `arXiv:2608.03351`). -/
theorem ratio_v_z_isBigO [LinearOrder α] :
    (fun n : ℕ =>
      worstCaseRatio (fun S : List α => (lexParseSize S : ℝ))
        (fun S : List α => (lzSize S : ℝ)) n) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (21 / Real.log 2) (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  rw [Real.norm_of_nonneg (worstCaseRatio_nonneg (fun _ => Nat.cast_nonneg _)
      (fun _ => Nat.cast_nonneg _) n),
    Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  exact worstCaseRatio_v_z_le hn

end MainUpperBounds

end Papers.arxiv_2608_03351
