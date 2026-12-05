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
public import Papers.arxiv_2608_03351.Sensitivity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversal Sensitivity of the LZ Factorization and Collage-System Separation

This module formalizes Section 3.2 and Section 4.1 of Shibata and Fujie (`arXiv:2608.03351`),
proving the upper bound `z(T^R) ≤ 6 * 2 ^ α - 9`, the `Ω(log n)` reversal sensitivity lower bound,
`Rev_z(n) ∈ Θ(log n)`, the separation `z(Y) / c(Y) ∈ Ω(log n)` against collage systems, and
`Ratio_{z,c}(n) ∈ Θ(log n)`.

## Main results

* `Papers.arxiv_2608_03351.z_T_reverse` (Theorem `thm:z_T_reverse`):
  `z(T^R) ≤ 6 * 2 ^ α - 9`.
* `Papers.arxiv_2608_03351.reversal_sensitivity_lower_bound`
  (Theorem `thm:reversal_sensitivity_lower_bound`).
* `Papers.arxiv_2608_03351.rev_z_isTheta` (Section 3.2 Corollary): `Rev_z(n) ∈ Θ(log n)`.
* `Papers.arxiv_2608_03351.collage_vs_lz` (Theorem `thm:collage_vs_lz`).
* `Papers.arxiv_2608_03351.ratio_z_c_isTheta` (Section 4.1 Corollary):
  `Ratio_{z,c}(n) ∈ Θ(log n)`.
-/

public section

namespace Papers.arxiv_2608_03351

open Asymptotics Filter

section ReversalAndCollage

private theorem reverse_flatten_eq {β : Type*} (ws : List (List β)) :
    ws.flatten.reverse = (ws.reverse.map List.reverse).flatten := by
  induction ws with
  | nil => rfl
  | cons u rest ih =>
    simp [List.flatten_cons, List.reverse_append, List.reverse_cons, ih]

private theorem blockR_reverse_eq {α x : ℕ} (hx : x < 2 ^ α) :
    (blockR α x).reverse =
      [SensAlpha.dollar ⟨x, hx⟩] ++ ((blockR α x).take (2 ^ α)).reverse := by
  conv_lhs => rw [blockR_eq_take_append_dollar hx]
  rw [List.reverse_append, List.reverse_singleton]

/-- **Theorem `thm:z_T_reverse`** (`main.tex` lines 554--585):
For every `α ≥ 2` (in particular `α ≥ 3`), `z(T^R) ≤ 6 * 2 ^ α - 9`. -/
theorem z_T_reverse {α : ℕ} (hα : 2 ≤ α) :
    lzSize (strT α).reverse ≤ 6 * 2 ^ α - 9 := by
  set m := 2 ^ α
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
  have hm_even : 2 ∣ m := dvd_pow_self 2 (by omega)
  set ord := (tOrder α).reverse
  have hrev_T : (strT α).reverse = (ord.map (fun x => (blockR α x).reverse)).flatten := by
    rw [strT_eq, reverse_flatten_eq, ← List.map_reverse, List.map_map]
    rfl
  let w : ℕ → ℕ := fun x => if x = m - 1 then m + 1 else if x % 2 = 0 then 4 else 6
  have hpref : ∀ k ≤ ord.length,
      ∃ ws : List (List (SensAlpha m)),
        ws.flatten = ((ord.take k).map (fun x => (blockR α x).reverse)).flatten ∧
        IsLZLikeFrom [] ws ∧ ws.length ≤ ((ord.take k).map w).sum := by
    intro k hk
    induction k with
    | zero => exact ⟨[], by simp, isLZLikeFrom_nil _, by simp⟩
    | succ k ih =>
      obtain ⟨ws, hflat, hlz, hlen⟩ := ih (by omega)
      have hk_lt : k < ord.length := by omega
      set x := ord[k]
      have htake_succ : ord.take (k + 1) = ord.take k ++ [x] :=
        List.take_succ_eq_append_getElem hk_lt
      have hx_mem : 1 ≤ x ∧ x < m := by
        have : x ∈ tOrder α := List.mem_reverse.mp (List.getElem_mem hk_lt)
        exact mem_tOrder_iff.mp this
      set prev := ((ord.take k).map (fun z => (blockR α z).reverse)).flatten
      have hstep : ∃ wsx : List (List (SensAlpha m)),
          wsx.flatten = (blockR α x).reverse ∧ IsLZLikeFrom prev wsx ∧ wsx.length ≤ w x := by
        by_cases hxm : x = m - 1
        · refine ⟨(blockR α x).reverse.map (fun c => [c]), ?_, isLZLikeFrom_singletons _ _, ?_⟩
          · induction (blockR α x).reverse with
            | nil => rfl
            | cons a r ihr => simp [ihr]
          · simp [w, hxm, m]
        · have hmem_prev (y : ℕ) (hy1 : 1 ≤ y) (hym : y < m) (hprec : tPrecedes x y) :
              (blockR α y).reverse <:+: prev := by
            have hy_ord : y ∈ ord := List.mem_reverse.mpr (mem_tOrder_iff.mpr ⟨hy1, hym⟩)
            rw [List.mem_iff_getElem] at hy_ord
            obtain ⟨j, hj, hj_eq⟩ := hy_ord
            have hj_lt_k : j < k := by
              have hlen_ord : ord.length = (tOrder α).length := List.length_reverse
              have hj' : (tOrder α).length - 1 - j < (tOrder α).length := by omega
              have hk' : (tOrder α).length - 1 - k < (tOrder α).length := by omega
              have hget_j : (tOrder α)[(tOrder α).length - 1 - j] = y := by
                have := List.getElem_reverse (l := tOrder α) (i := j) (by omega)
                simpa [ord, hj_eq] using this.symm
              have hget_k : (tOrder α)[(tOrder α).length - 1 - k] = x := by
                have := List.getElem_reverse (l := tOrder α) (i := k) (by omega)
                simp [ord, x] at this ⊢
              have hlt_t : (tOrder α).length - 1 - k < (tOrder α).length - 1 - j := by
                rw [tOrder_index_lt_iff hk' hj', hget_k, hget_j]
                exact hprec
              omega
            apply mem_isInfix_flatten
            rw [List.mem_map]
            refine ⟨y, ?_, rfl⟩
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp; omega, by simp [hj_eq]⟩
          have hrev_split : (blockR α x).reverse =
              [SensAlpha.dollar ⟨x, hx_mem.2⟩] ++ ((blockR α x).take m).reverse :=
            blockR_reverse_eq hx_mem.2
          by_cases heven : x % 2 = 0
          · set y := x + 1
            have hy1 : 1 ≤ y := by omega
            have hym : y < m := by omega
            have hprec : tPrecedes x y := by
              rw [tPrecedes_iff]
              left
              have hlsby : lsb y = 0 := by
                have : y = (2 * (x / 2) + 1) * 2 ^ 0 := by omega
                rw [this, lsb_two_mul_add_one_mul_pow]
              have hlsbx : 1 ≤ lsb x := (pow_dvd_iff_le_lsb (by omega)).mp (by omega)
              omega
            have hRy_in : ((blockR α y).take m).reverse <:+: prev := by
              have h2 := hmem_prev y hy1 hym hprec
              rw [blockR_reverse_eq hym] at h2
              exact (List.suffix_append _ _).isInfix.trans h2
            have hRy_in' : ((blockR α y).take m).reverse <:+:
                prev ++ [SensAlpha.dollar ⟨x, hx_mem.2⟩] :=
              hRy_in.trans (List.prefix_append _ _).isInfix
            obtain ⟨ws_body, hbody_fl, hbody_lz, hbody_len⟩ :=
              exists_lzLikeFrom_of_agree_except_one (h := prev ++ [SensAlpha.dollar ⟨x, hx_mem.2⟩])
                (u := ((blockR α x).take m).reverse) (v := ((blockR α y).take m).reverse)
                hRy_in' (by simp) (m - 1 - bitRev α x) (fun i hi hne => by
                  simp only [List.length_reverse, List.length_take, length_blockR] at hi
                  have hi_lt : i < m := by omega
                  simp only [List.getElem_reverse, List.length_take, length_blockR,
                    Nat.min_eq_left (by omega : m ≤ 2 ^ α + 1), List.getElem_take]
                  rw [getElem_blockR_lt (by omega), getElem_blockR_lt (by omega)]
                  have hne_rev : bitRev α (m - 1 - i) ≠ x := by
                    intro hrev
                    have hinv := congrArg (bitRev α) hrev
                    rw [bitRev_involutive (by omega)] at hinv
                    have : bitRev α x < m := bitRev_lt α x
                    omega
                  have hiff : bitRev α (m - 1 - i) < x ↔ bitRev α (m - 1 - i) < y := by omega
                  simp [hiff])
            refine ⟨[SensAlpha.dollar ⟨x, hx_mem.2⟩] :: ws_body, ?_, ?_, ?_⟩
            · rw [List.flatten_cons, hbody_fl, hrev_split]
            · rw [isLZLikeFrom_cons]
              exact ⟨by simp, Or.inl rfl, hbody_lz⟩
            · dsimp only [w]
              simp only [List.length_cons, hxm, heven, ↓reduceIte]
              omega
          · have hodd : x % 2 = 1 := by omega
            have hx_lt : x + 2 < m := by
              rcases hm_even with ⟨q, hq⟩; omega
            set y := x + 2
            have hprec : tPrecedes x y := by
              rw [tPrecedes_iff]
              right
              have hlsbx : lsb x = 0 := by
                have : x = (2 * (x / 2) + 1) * 2 ^ 0 := by omega
                rw [this, lsb_two_mul_add_one_mul_pow]
              have hlsby : lsb y = 0 := by
                have : y = (2 * (x / 2 + 1) + 1) * 2 ^ 0 := by omega
                rw [this, lsb_two_mul_add_one_mul_pow]
              exact ⟨by omega, by omega⟩
            have hRy_in : ((blockR α y).take m).reverse <:+: prev := by
              have h2 := hmem_prev y (by omega) hx_lt hprec
              rw [blockR_reverse_eq hx_lt] at h2
              exact (List.suffix_append _ _).isInfix.trans h2
            have hRy_in' : ((blockR α y).take m).reverse <:+:
                prev ++ [SensAlpha.dollar ⟨x, hx_mem.2⟩] :=
              hRy_in.trans (List.prefix_append _ _).isInfix
            obtain ⟨ws_body, hbody_fl, hbody_lz, hbody_len⟩ :=
              exists_lzLikeFrom_of_agree_except_two (h := prev ++ [SensAlpha.dollar ⟨x, hx_mem.2⟩])
                (u := ((blockR α x).take m).reverse) (v := ((blockR α y).take m).reverse)
                hRy_in' (by simp) (m - 1 - bitRev α x) (m - 1 - bitRev α (x + 1))
                (fun i hi hne1 hne2 => by
                  simp only [List.length_reverse, List.length_take, length_blockR] at hi
                  have hi_lt : i < m := by omega
                  simp only [List.getElem_reverse, List.length_take, length_blockR,
                    Nat.min_eq_left (by omega : m ≤ 2 ^ α + 1), List.getElem_take]
                  rw [getElem_blockR_lt (by omega), getElem_blockR_lt (by omega)]
                  have hne_rev1 : bitRev α (m - 1 - i) ≠ x := by
                    intro hrev
                    have hinv := congrArg (bitRev α) hrev
                    rw [bitRev_involutive (by omega)] at hinv
                    have : bitRev α x < m := bitRev_lt α x
                    omega
                  have hne_rev2 : bitRev α (m - 1 - i) ≠ x + 1 := by
                    intro hrev
                    have hinv := congrArg (bitRev α) hrev
                    rw [bitRev_involutive (by omega)] at hinv
                    have : bitRev α (x + 1) < m := bitRev_lt α (x + 1)
                    omega
                  have hiff : bitRev α (m - 1 - i) < x ↔ bitRev α (m - 1 - i) < y := by omega
                  simp [hiff])
            refine ⟨[SensAlpha.dollar ⟨x, hx_mem.2⟩] :: ws_body, ?_, ?_, ?_⟩
            · rw [List.flatten_cons, hbody_fl, hrev_split]
            · rw [isLZLikeFrom_cons]
              exact ⟨by simp, Or.inl rfl, hbody_lz⟩
            · dsimp only [w]
              simp only [List.length_cons, hxm, heven, ↓reduceIte]
              omega
      obtain ⟨wsx, hwsx_fl, hwsx_lz, hwsx_len⟩ := hstep
      refine ⟨ws ++ wsx, ?_, ?_, ?_⟩
      · rw [List.flatten_append, hflat, hwsx_fl, htake_succ, List.map_append, List.flatten_append]
        simp [prev]
      · refine isLZLikeFrom_append hlz ?_
        rwa [List.nil_append, hflat]
      · rw [List.length_append, htake_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
  obtain ⟨ws, hflat, hlz, hlen⟩ := hpref ord.length le_rfl
  rw [List.take_length, ← hrev_T] at hflat
  rw [List.take_length] at hlen
  have hle := lzSize_le_of_isLZLike (isLZLike_iff.mpr ⟨hflat, hlz⟩)
  -- Evaluate `(ord.map w).sum = 6 * m - 9`.
  have hperm : ord.Perm (sOrder α) := (List.reverse_perm (tOrder α)).trans (tOrder_perm_sOrder α)
  have hsum_eq : (ord.map w).sum = 6 * m - 9 := by
    rw [(hperm.map w).sum_eq]
    have htoFinset : (sOrder α).toFinset = Finset.Ico 1 m := by
      ext x; simp [mem_sOrder_iff, m]
    rw [← List.sum_toFinset w (nodup_sOrder α), htoFinset]
    have hsplit : Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]
    have hfilter := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m - 1))
      (fun x => x % 2 = 0) w
    rw [← hfilter]
    have heven_sum : ∑ x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => x % 2 = 0), w x =
        4 * (m / 2 - 1) := by
      have hconst : ∑ x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => x % 2 = 0), w x =
          ∑ _x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => x % 2 = 0), 4 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        simp [w, show x ≠ m - 1 by omega, hx.2]
      rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      congr 1
      rw [← Finset.card_range (m / 2 - 1)]
      refine Finset.card_bij (fun x _ => x / 2 - 1) ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter, Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro x hx y hy hxy
        rw [Finset.mem_filter, Finset.mem_Ico] at hx hy; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨2 * (j + 1), by simp only [Finset.mem_filter, Finset.mem_Ico]; omega, by omega⟩
    have hodd_sum : ∑ x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => ¬ x % 2 = 0), w x =
        6 * (m / 2 - 1) := by
      have hconst : ∑ x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => ¬ x % 2 = 0), w x =
          ∑ _x ∈ (Finset.Ico 1 (m - 1)).filter (fun x => ¬ x % 2 = 0), 6 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        simp [w, show x ≠ m - 1 by omega, hx.2]
      rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      congr 1
      rw [← Finset.card_range (m / 2 - 1)]
      refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        rw [Finset.mem_range]
        rcases hm_even with ⟨q, hq⟩; omega
      · intro x hx y hy hxy
        rw [Finset.mem_filter, Finset.mem_Ico] at hx hy; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rcases hm_even with ⟨q, hq⟩
        exact ⟨2 * j + 1, by simp only [Finset.mem_filter, Finset.mem_Ico]; omega, by omega⟩
    rw [heven_sum, hodd_sum]
    rcases hm_even with ⟨q, hq⟩
    omega
  omega

/-- **Theorem `thm:reversal_sensitivity_lower_bound`** (`main.tex` lines 588--614):
For every infinite alphabet `γ`, there exist `c > 0` and `N` such that for every `n ≥ N`,
there exists a string `X : List γ` of length `n` with `z(X^R) / z(X) ≥ c * log n`. -/
theorem reversal_sensitivity_lower_bound {γ : Type*} [Infinite γ] :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ X : List γ, X.length = n ∧
        c * Real.log (n : ℝ) ≤ (lzSize X.reverse : ℝ) / (lzSize X : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (36 * Real.log 2), by positivity, 63, fun n hn => ?_⟩
  set α := Nat.log 4 (n + 1)
  have hα3 : 3 ≤ α := Nat.le_log_of_pow_le (by omega) (by omega)
  have hpow_le : 4 ^ α ≤ n + 1 := Nat.pow_log_le_self 4 (by omega)
  have hpow_gt : n + 1 < 4 ^ (α + 1) := Nat.lt_pow_succ_log_self (by omega) _
  set nα := 4 ^ α - 1
  have hnα_le : nα ≤ n := by omega
  set ℓ := n - nα
  obtain ⟨f, hf⟩ := exists_inj_option_sensAlpha γ (2 ^ α)
  set X₀ : List (Option (SensAlpha (2 ^ α))) :=
    List.replicate ℓ none ++ (strT α).reverse.map some
  refine ⟨X₀.map f, ?_, ?_⟩
  · simp only [List.length_map, List.length_append, List.length_replicate, List.length_reverse,
      X₀, length_strT_eq_four_pow_sub_one]
    omega
  · have hm : 8 ≤ 2 ^ α := by
      calc 8 = 2 ^ 3 := by ring
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα3
    have hrev_X₀ : X₀.reverse = (strT α).map some ++ List.replicate ℓ none := by
      simp [X₀, List.reverse_append, List.map_reverse]
    have hXR_lb : 2 ^ α * α / 2 + 1 ≤ lzSize (X₀.map f).reverse := by
      rw [← List.map_reverse, lzSize_map_injective hf, hrev_X₀]
      calc 2 ^ α * α / 2 + 1 ≤ lzSize (strT α) := z_T (by omega)
        _ = lzSize ((strT α).map some) := (lzSize_map_injective (Option.some_injective _) _).symm
        _ ≤ lzSize ((strT α).map some ++ List.replicate ℓ none) := lzSize_le_append_right _ _
    have hX_ub : lzSize (X₀.map f) ≤ 6 * 2 ^ α - 7 := by
      rw [lzSize_map_injective hf]
      have h1 := lzSize_append_le (List.replicate ℓ (none : Option (SensAlpha (2 ^ α))))
        ((strT α).reverse.map some)
      rw [lzSize_map_injective (Option.some_injective _)] at h1
      have h2 := z_T_reverse (α := α) (by omega)
      have h3 := lzSize_replicate_le_two ℓ (none : Option (SensAlpha (2 ^ α)))
      change lzSize (List.replicate ℓ none ++ (strT α).reverse.map some) ≤ 6 * 2 ^ α - 7
      omega
    have hX_pos : (0 : ℝ) < (lzSize (X₀.map f) : ℝ) := by
      have hne : X₀.map f ≠ [] := List.ne_nil_of_length_pos (by
        simp only [List.length_map, List.length_append, List.length_replicate, List.length_reverse,
          X₀, length_strT_eq_four_pow_sub_one]
        omega)
      exact_mod_cast lzSize_pos hne
    have hn_lt : n < 2 ^ (3 * α) := by
      have h1 : 4 ^ (α + 1) = 2 ^ (2 * α + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_mul, show 2 * (α + 1) = 2 * α + 2 by ring]
      have h2 : 2 ^ (2 * α + 2) ≤ 2 ^ (3 * α) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlog_le : Real.log (n : ℝ) ≤ 3 * (α : ℝ) * Real.log 2 := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ (3 * α) := by exact_mod_cast hn_lt.le
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hXR_real : (2 ^ α : ℝ) * (α : ℝ) / 2 ≤ (lzSize (X₀.map f).reverse : ℝ) := by
      have hdiv : 2 * (2 ^ α * α / 2) = 2 ^ α * α := by
        have h2dvd : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨q, hq⟩
        rw [hq, show 2 * q * α = 2 * (q * α) by ring, Nat.mul_div_right _ (by omega)]
      have hnat : 2 ^ α * α ≤ 2 * lzSize (X₀.map f).reverse := by omega
      have hcast : (2 ^ α : ℝ) * (α : ℝ) ≤ 2 * (lzSize (X₀.map f).reverse : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hX_real : (lzSize (X₀.map f) : ℝ) ≤ 6 * (2 ^ α : ℝ) := by
      have hnat : lzSize (X₀.map f) ≤ 6 * 2 ^ α := by omega
      exact_mod_cast hnat
    rw [le_div_iff₀ hX_pos]
    have hcoeff : 1 / (36 * Real.log 2) * Real.log (n : ℝ) ≤ (α : ℝ) / 12 := by
      have hmul : 1 / (36 * Real.log 2) * Real.log (n : ℝ) ≤
          1 / (36 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : 1 / (36 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) = (α : ℝ) / 12 := by
        field_simp; ring
      linarith
    calc
      1 / (36 * Real.log 2) * Real.log (n : ℝ) * (lzSize (X₀.map f) : ℝ)
        ≤ ((α : ℝ) / 12) * (lzSize (X₀.map f) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hX_pos.le
      _ ≤ ((α : ℝ) / 12) * (6 * (2 ^ α : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_real (by positivity)
      _ = (2 ^ α : ℝ) * (α : ℝ) / 2 := by ring
      _ ≤ (lzSize (X₀.map f).reverse : ℝ) := hXR_real

/-- **Corollary (Sensitivity to String Reversal)** (`main.tex` lines 616--618):
`Rev_z(n) ∈ Θ(log n)`. -/
theorem rev_z_isTheta {γ : Type*} [Infinite γ] :
    (fun n : ℕ => revSens (fun S : List γ => (lzSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (upper_bounds (α := γ)).2.2.1 ?_
  obtain ⟨c, hc, N, hN⟩ := reversal_sensitivity_lower_bound (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨X, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine hratio.trans
    (le_revSens (f := fun S : List γ => (lzSize S : ℝ))
      (M := (21 / Real.log 2) * Real.log (n : ℝ)) (fun T hlen' => ?_) hlen)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_ne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize T : ℝ) := by exact_mod_cast lzSize_pos hT_ne
  rw [div_le_iff₀ hz_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize T.reverse : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity T.reverse * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn2 (by simp [hlen'])
    _ = (21 / Real.log 2) * substringComplexity T * Real.log (n : ℝ) := by
        rw [substringComplexity_reverse]
    _ ≤ (21 / Real.log 2) * (lzSize T : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_lzSize T; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize T : ℝ) := by ring

/-- **Theorem `thm:collage_vs_lz`** (`main.tex` lines 628--640):
For every infinite alphabet `γ`, there exist `c > 0` and `N` such that for every `n ≥ N`,
there exists a string `Y : List γ` of length `n` with `z(Y) / c(Y) ≥ c * log n`. -/
theorem collage_vs_lz {γ : Type*} [Infinite γ] :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ Y : List γ, Y.length = n ∧
        c * Real.log (n : ℝ) ≤ (lzSize Y : ℝ) / (collageSize Y : ℝ) := by
  obtain ⟨c, hc, N, hN⟩ := reversal_sensitivity_lower_bound (γ := γ)
  refine ⟨c / 5, by positivity, max N 1, fun n hn => ?_⟩
  obtain ⟨X, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨X.reverse, by simp [hlen], ?_⟩
  have hX_ne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_pos : (0 : ℝ) < (collageSize X.reverse : ℝ) := by
    exact_mod_cast collageSize_pos (List.reverse_ne_nil_iff.mpr hX_ne)
  have hc_le : (collageSize X.reverse : ℝ) ≤ 5 * (lzSize X : ℝ) := by
    rw [collageSize_reverse]
    exact_mod_cast collageSize_le_five_mul_lzSize X
  have hz_pos : (0 : ℝ) < (lzSize X : ℝ) := by exact_mod_cast lzSize_pos hX_ne
  calc
    (c / 5) * Real.log (n : ℝ) = (c * Real.log (n : ℝ)) / 5 := by ring
    _ ≤ ((lzSize X.reverse : ℝ) / (lzSize X : ℝ)) / 5 :=
        div_le_div_of_nonneg_right hratio (by norm_num)
    _ = (lzSize X.reverse : ℝ) / (5 * (lzSize X : ℝ)) := by rw [div_div, mul_comm]
    _ ≤ (lzSize X.reverse : ℝ) / (collageSize X.reverse : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc_pos hc_le

/-- **Section 4.1 Corollary** (`main.tex` lines 642--644):
`Ratio_{z,c}(n) ∈ Θ(log n)`. -/
theorem ratio_z_c_isTheta {γ : Type*} [Infinite γ] :
    (fun n : ℕ =>
      worstCaseRatio (fun S : List γ => (lzSize S : ℝ))
        (fun S : List γ => (collageSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (ratio_z_c_isBigO (α := γ)) ?_
  obtain ⟨c, hc, N, hN⟩ := collage_vs_lz (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨Y, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine hratio.trans
    (le_worstCaseRatio (f := fun S : List γ => (lzSize S : ℝ))
      (g := fun S : List γ => (collageSize S : ℝ))
      (M := (21 / Real.log 2) * Real.log (n : ℝ)) (fun S hlen' => ?_) hlen)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_pos : (0 : ℝ) < (collageSize S : ℝ) := by exact_mod_cast collageSize_pos hS_ne
  rw [div_le_iff₀ hc_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize S : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity S * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn2 hlen'.le
    _ ≤ (21 / Real.log 2) * (collageSize S : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_collageSize S; nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (collageSize S : ℝ) := by ring

end ReversalAndCollage

end Papers.arxiv_2608_03351
