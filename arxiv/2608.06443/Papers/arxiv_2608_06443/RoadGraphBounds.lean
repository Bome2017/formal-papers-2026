module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.RoadGraphs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tight Blue Pebbling Bounds for Road Graphs

This module proves Lemma `lem:road-graph` (`Blue(R(s, l)) = Θ(s · max(log(l / s), 1))` for
`2 ≤ s ≤ l`) and its corollary separating black and blue pebbling cost by a logarithmic factor on
`O(n)`-vertex sDAGs (`Black(G_n) = O(s(n))` while `Blue(G_n) = Ω(s(n) log n)` for
`s(n) = O(n^(1/2 - ε))`).

## Main results

* `Papers.arxiv_2608_06443.bluePrice_roadDigraph_lower`:
  `(s + 1) / 2 + (s / 4) * log (l / s) ≤ Blue(R(s, l))` for `2 ≤ s ≤ l`.
* `Papers.arxiv_2608_06443.bluePrice_roadDigraph_upper_nat`:
  `Blue(R(s, l)) ≤ s * Nat.clog 2 (l / s + 1) + s + 2` for `1 ≤ s ≤ l`.
* `Papers.arxiv_2608_06443.bluePrice_roadDigraph_bounds`:
  `Blue(R(s, l)) = Θ(s · max(log(l / s), 1))` with universal constants `1 / 4` and `6`.
* `Papers.arxiv_2608_06443.exists_roadGraph_separation`: Corollary separating `Black` and `Blue`
  by `Ω(log n)` for any `s(n) = O(n^(1/2 - ε))`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling

section BlueRoadBounds

/-- Potential function for the blue pebbling lower bound on road graphs `R(s, l)` (`s ≥ 2`):
`0` for `L ≤ 1`, `(L - 1) / 2` for `1 < L ≤ s`, and `(s - 1) / 2 + (s / 4) * log (L / s)` for
`L > s`. -/
private noncomputable def roadPhi (s L : ℝ) : ℝ :=
  if L ≤ 1 then 0
  else if L ≤ s then (L - 1) / 2
  else (s - 1) / 2 + (s / 4) * Real.log (L / s)

/-- Algebraic recurrence step for `roadPhi`: for integers `s ≥ 2, L ≥ 2, y ≥ 1, d ≥ 1` with
`x + y + d = L` and `d + min s (y + 1) - 1 ≤ M`, we have
`roadPhi s L ≤ max (M + roadPhi s y) ((M - 1) + roadPhi s x)`. -/
private theorem roadPhi_step {s L x y d M : ℕ} (hs : 2 ≤ s) (hL : 2 ≤ L)
    (hy : 1 ≤ y) (hd : 1 ≤ d) (hsum : x + y + d = L)
    (hM : d + min s (y + 1) - 1 ≤ M) :
    roadPhi s L ≤ max ((M : ℝ) + roadPhi s y) (((M : ℝ) - 1) + roadPhi s x) := by
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hspos : (0 : ℝ) < (s : ℝ) := by linarith
  have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsumR : (x : ℝ) + (y : ℝ) + (d : ℝ) = (L : ℝ) := by exact_mod_cast hsum
  have hLnot1 : ¬ (L : ℝ) ≤ 1 := by linarith
  -- Case 1: `L ≤ s`.
  by_cases hLs : L ≤ s
  · apply le_max_of_le_right
    have hLsR : (L : ℝ) ≤ (s : ℝ) := by exact_mod_cast hLs
    have hMge : (d : ℝ) + (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show d + y ≤ M by omega)
    simp only [roadPhi, hLnot1, hLsR, ↓reduceIte]
    by_cases hx1 : x ≤ 1
    · have hx1R : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
      simp only [hx1R, ↓reduceIte, add_zero]
      linarith
    · have hxgt1 : ¬ (x : ℝ) ≤ 1 := by
        have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
        linarith
      have hxs : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show x ≤ s by omega)
      simp only [hxgt1, hxs, ↓reduceIte]
      linarith
  -- Now `L > s`.
  have hLsR : ¬ (L : ℝ) ≤ (s : ℝ) := by
    have : (s : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show s + 1 ≤ L by omega)
    linarith
  have hphiL : roadPhi s L = (s - 1) / 2 + (s / 4) * Real.log ((L : ℝ) / s) := by
    simp only [roadPhi, hLnot1, hLsR, ↓reduceIte]
  have hlogLs : (s : ℝ) / 4 * Real.log ((L : ℝ) / s) ≤ ((L : ℝ) - s) / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (L : ℝ) / s by positivity)
    have h2 : (s : ℝ) / 4 * Real.log ((L : ℝ) / s) ≤ (s : ℝ) / 4 * ((L : ℝ) / s - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (s : ℝ) / 4 * ((L : ℝ) / s - 1) = ((L : ℝ) - s) / 4 := by field_simp
    linarith
  -- Case 2: `y + 1 < s`.
  by_cases hys : y + 1 < s
  · apply le_max_of_le_right
    have hMge : (d : ℝ) + (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show d + y ≤ M by omega)
    rw [hphiL]
    by_cases hxs : s < x
    · have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hxgt1 : ¬ (x : ℝ) ≤ 1 := by
        have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
        linarith
      have hxsR : ¬ (x : ℝ) ≤ (s : ℝ) := by
        have : (s : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show s + 1 ≤ x by omega)
        linarith
      have hphix : roadPhi s x = (s - 1) / 2 + (s / 4) * Real.log ((x : ℝ) / s) := by
        simp only [roadPhi, hxgt1, hxsR, ↓reduceIte]
      rw [hphix]
      have hdiff : Real.log ((L : ℝ) / s) - Real.log ((x : ℝ) / s) = Real.log ((L : ℝ) / x) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      have hlogLx : Real.log ((L : ℝ) / x) ≤ ((d : ℝ) + y) / s := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (L : ℝ) / x by positivity)
        have h2 : (L : ℝ) / x - 1 = ((d : ℝ) + y) / x := by
          have hxne : (x : ℝ) ≠ 0 := ne_of_gt hxpos
          field_simp; linarith
        have h3 : ((d : ℝ) + y) / x ≤ ((d : ℝ) + y) / s :=
          div_le_div_of_nonneg_left (by positivity) hspos (by linarith)
        linarith
      have hmul : (s : ℝ) / 4 * Real.log ((L : ℝ) / x) ≤ ((d : ℝ) + y) / 4 := by
        have h1 : (s : ℝ) / 4 * Real.log ((L : ℝ) / x) ≤ (s : ℝ) / 4 * (((d : ℝ) + y) / s) :=
          mul_le_mul_of_nonneg_left hlogLx (by positivity)
        have h2 : (s : ℝ) / 4 * (((d : ℝ) + y) / s) = ((d : ℝ) + y) / 4 := by field_simp
        linarith
      have hsub_log : (s : ℝ) / 4 * Real.log ((L : ℝ) / s) - (s : ℝ) / 4 * Real.log ((x : ℝ) / s) =
          (s : ℝ) / 4 * Real.log ((L : ℝ) / x) := by rw [← mul_sub, hdiff]
      linarith
    · have hxsR : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show x ≤ s by omega)
      by_cases hx1 : x ≤ 1
      · have hx1R : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
        simp only [roadPhi, hx1R, ↓reduceIte, add_zero]
        linarith
      · have hxgt1 : ¬ (x : ℝ) ≤ 1 := by
          have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
          linarith
        simp only [roadPhi, hxgt1, hxsR, ↓reduceIte]
        linarith
  -- Case 3: `y + 1 ≥ s`, so `M ≥ d + s - 1`.
  have hMge : (d : ℝ) + (s : ℝ) - 1 ≤ (M : ℝ) := by
    have h1 : ((d + s - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show d + s - 1 ≤ M by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hlog_half : ∀ z : ℝ, (s : ℝ) ≤ z → (L : ℝ) ≤ 2 * z + d →
      (s : ℝ) / 4 * Real.log ((L : ℝ) / z) ≤ (s : ℝ) / 4 + (d : ℝ) / 8 := by
    intro z hzs hLz
    have hzpos : (0 : ℝ) < z := lt_of_lt_of_le hspos hzs
    have hratio : (L : ℝ) / z ≤ 2 * (1 + (d : ℝ) / (2 * s)) := by
      have h1 : (L : ℝ) / z ≤ (2 * z + d) / z := div_le_div_of_nonneg_right hLz (le_of_lt hzpos)
      have h2 : (2 * z + d) / z = 2 + (d : ℝ) / z := by field_simp
      have h3 : (d : ℝ) / z ≤ (d : ℝ) / s := div_le_div_of_nonneg_left (by positivity) hspos hzs
      have h4 : 2 * (1 + (d : ℝ) / (2 * s)) = 2 + (d : ℝ) / s := by field_simp
      linarith
    have hlog1 : Real.log ((L : ℝ) / z) ≤ Real.log (2 * (1 + (d : ℝ) / (2 * s))) :=
      Real.log_le_log (by positivity) hratio
    have hlog2 : Real.log (2 * (1 + (d : ℝ) / (2 * s))) =
        Real.log 2 + Real.log (1 + (d : ℝ) / (2 * s)) :=
      Real.log_mul (by norm_num) (by positivity)
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlu : Real.log (1 + (d : ℝ) / (2 * s)) ≤ (d : ℝ) / (2 * s) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (d : ℝ) / (2 * s) by positivity)
      linarith
    have hmul : (s : ℝ) / 4 * Real.log ((L : ℝ) / z) ≤ (s : ℝ) / 4 * (1 + (d : ℝ) / (2 * s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : (s : ℝ) / 4 * (1 + (d : ℝ) / (2 * s)) = (s : ℝ) / 4 + (d : ℝ) / 8 := by
      field_simp; ring
    linarith
  by_cases hxy : x ≤ y
  · apply le_max_of_le_left
    rw [hphiL]
    have hLy : (L : ℝ) ≤ 2 * (y : ℝ) + d := by
      have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      linarith
    by_cases hys' : y ≤ s
    · have hys'R : (y : ℝ) ≤ (s : ℝ) := by exact_mod_cast hys'
      by_cases hy1 : y ≤ 1
      · have hy1R : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
        simp only [roadPhi, hy1R, ↓reduceIte, add_zero]
        linarith
      · have hygt1 : ¬ (y : ℝ) ≤ 1 := by
          have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
          linarith
        simp only [roadPhi, hygt1, hys'R, ↓reduceIte]
        linarith
    · have hygt1 : ¬ (y : ℝ) ≤ 1 := by
        have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
        linarith
      have hys'R : ¬ (y : ℝ) ≤ (s : ℝ) := by
        have : (s : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast (show s + 1 ≤ y by omega)
        linarith
      have hphiy : roadPhi s y = (s - 1) / 2 + (s / 4) * Real.log ((y : ℝ) / s) := by
        simp only [roadPhi, hygt1, hys'R, ↓reduceIte]
      rw [hphiy]
      have hdiff : Real.log ((L : ℝ) / s) - Real.log ((y : ℝ) / s) = Real.log ((L : ℝ) / y) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      have hhalf := hlog_half (y : ℝ) (by linarith) hLy
      have hsub_log : (s : ℝ) / 4 * Real.log ((L : ℝ) / s) - (s : ℝ) / 4 * Real.log ((y : ℝ) / s) =
          (s : ℝ) / 4 * Real.log ((L : ℝ) / y) := by rw [← mul_sub, hdiff]
      linarith
  · apply le_max_of_le_right
    rw [hphiL]
    have hxsR : (s : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show s ≤ x by omega)
    have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hspos hxsR
    have hLx : (L : ℝ) ≤ 2 * (x : ℝ) + d := by
      have : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show y ≤ x by omega)
      linarith
    have hphix : roadPhi s x = (s - 1) / 2 + (s / 4) * Real.log ((x : ℝ) / s) := by
      have hxgt1 : ¬ (x : ℝ) ≤ 1 := by linarith
      by_cases hxeq : x = s
      · subst hxeq
        simp only [roadPhi, hxgt1, le_refl, ↓reduceIte]
        rw [div_self (ne_of_gt hspos), Real.log_one, mul_zero, add_zero]
      · have hnotle : ¬ (x : ℝ) ≤ (s : ℝ) := by
          have : (s : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show s + 1 ≤ x by omega)
          linarith
        simp only [roadPhi, hxgt1, hnotle, ↓reduceIte]
    rw [hphix]
    have hdiff : Real.log ((L : ℝ) / s) - Real.log ((x : ℝ) / s) = Real.log ((L : ℝ) / x) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have hhalf := hlog_half (x : ℝ) hxsR hLx
    have hsub_log : (s : ℝ) / 4 * Real.log ((L : ℝ) / s) - (s : ℝ) / 4 * Real.log ((x : ℝ) / s) =
        (s : ℝ) / 4 * Real.log ((L : ℝ) / x) := by rw [← mul_sub, hdiff]
    linarith

/-- All vertices of `R(s, l)` strictly below layer `lo`. -/
private def belowLayer (s l lo : ℕ) : Finset (RoadVertex s l) :=
  Finset.univ.filter fun v => v.col < lo

/-- Helper: lifting a `BFreePath` starting from an unblocked vertex yields `SliceUnblocked`. -/
private theorem sliceUnblocked_of_bFreePath {s l lo : ℕ} {B : Finset (RoadVertex s l)}
    {p q : RoadVertex s l} (hpq : BFreePath (roadDigraph s l) B p q)
    (hpU : SliceUnblocked s l lo B p) : SliceUnblocked s l lo B q := by
  induction hpq with
  | refl => exact hpU
  | step _ hpw hrest ih => exact ih (.step hpU hpw hrest.start_notMem)

/-- Main lower-bound invariant for `lem:road-graph`: for any slice `(lo, t)` and non-blocking
`B ⊆ roadSlice s l lo t`, `|B| + (bluePriceFrom (roadDigraph s l) (B ∪ belowLayer lo) t - 1)
≥ roadPhi s (t.col - lo + 1)`. -/
private theorem roadPhi_le_card_add_bluePriceFrom {s l : ℕ} (hs : 2 ≤ s) (hl : s ≤ l) :
    ∀ (L : ℕ) (lo : ℕ) (t : RoadVertex s l),
      lo ≤ t.col → t.col - lo + 1 ≤ L →
      ∀ (B : Finset (RoadVertex s l)),
        B ⊆ roadSlice s l lo t → SliceUnblocked s l lo B t →
        roadPhi s ((t.col - lo + 1 : ℕ) : ℝ) ≤
          (B.card : ℝ) +
            ((bluePriceFrom (roadDigraph s l) (B ∪ belowLayer s l lo) t - 1 : ℕ) : ℝ) := by
  classical
  intro L
  induction L with
  | zero => intro _ _ _ _; omega
  | succ L ihL =>
    intro lo t hlo hL B hBsub hUnb
    by_cases hL1 : t.col - lo + 1 ≤ 1
    · have h1R : ((t.col - lo + 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hL1
      simp only [roadPhi, h1R, ↓reduceIte]
      positivity
    · have hgt1 : 2 ≤ t.col - lo + 1 := by omega
      suffices hinner : ∀ (rem : ℕ) (B : Finset (RoadVertex s l)),
          (roadSlice s l lo t \ B).card ≤ rem →
          B ⊆ roadSlice s l lo t → SliceUnblocked s l lo B t →
          roadPhi s ((t.col - lo + 1 : ℕ) : ℝ) ≤
            (B.card : ℝ) +
              ((bluePriceFrom (roadDigraph s l) (B ∪ belowLayer s l lo) t - 1 : ℕ) : ℝ) from
        hinner _ B le_rfl hBsub hUnb
      intro rem
      induction rem with
      | zero =>
        intro B hrem hBsub hUnb
        have htS : t ∈ roadSlice s l lo t := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, .refl⟩
        have hpos : 0 < (roadSlice s l lo t \ B).card :=
          Finset.card_pos.2 ⟨t, Finset.mem_sdiff.2 ⟨htS, hUnb.notMem⟩⟩
        omega
      | succ rem ihRem =>
        intro B hrem hBsub hUnb
        have hwf := wellFounded_roadDigraph s l
        have htnot : t ∉ B ∪ belowLayer s l lo := by
          intro hm
          rcases Finset.mem_union.1 hm with htB | htl
          · exact hUnb.notMem htB
          · have := (Finset.mem_filter.1 htl).2; omega
        have hbp_gt : 1 < bluePriceFrom (roadDigraph s l) (B ∪ belowLayer s l lo) t := by
          have h1 := one_le_bluePriceFrom hwf (B ∪ belowLayer s l lo) t
          by_contra hle
          have heq1 : bluePriceFrom (roadDigraph s l) (B ∪ belowLayer s l lo) t = 1 := by omega
          obtain ⟨-, hwin⟩ := blueWins_bluePriceFrom_sub_one htnot
            (exists_blueWins hwf (B ∪ belowLayer s l lo) t).choose_spec
          rw [heq1, Nat.sub_self] at hwin
          cases hwin with
          | win hr hpred =>
            have hrt : _ = t := Finset.mem_singleton.1 hr
            rw [hrt] at hpred
            cases hUnb with
            | base hcol _ => omega
            | step hu huv _ =>
              rcases Finset.mem_union.1 (hpred _ huv) with huB | hul
              · exact hu.notMem huB
              · have := (Finset.mem_filter.1 hul).2; have := hu.le_col; omega
        set b := bluePriceFrom (roadDigraph s l) (B ∪ belowLayer s l lo) t - 1
        have hbpos : 1 ≤ b := by omega
        obtain ⟨v, hvnot, hvt, hanc, hlt_ins, hle_v⟩ :=
          exists_bluePriceFrom_insert_lt hwf (B ∪ belowLayer s l lo) t hbp_gt
        have hvB : v ∉ B := fun hm => hvnot (Finset.mem_union_left _ hm)
        have hvlo : lo ≤ v.col := by
          by_contra hlt
          exact hvnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))
        have hvS : v ∈ roadSlice s l lo t :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hvlo, hanc.to_reflTransGen⟩
        have hB'sub : insert v B ⊆ roadSlice s l lo t := Finset.insert_subset hvS hBsub
        have hB'card : (insert v B).card = B.card + 1 := Finset.card_insert_of_notMem hvB
        have hins_union : insert v B ∪ belowLayer s l lo = insert v (B ∪ belowLayer s l lo) :=
          Finset.insert_union v B (belowLayer s l lo)
        by_cases hUnb' : SliceUnblocked s l lo (insert v B) t
        · have hrem' : (roadSlice s l lo t \ insert v B).card ≤ rem := by
            have : roadSlice s l lo t \ insert v B = (roadSlice s l lo t \ B).erase v := by
              ext w
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hvS, hvB⟩)]
            omega
          have hih := ihRem (insert v B) hrem' hB'sub hUnb'
          rw [hB'card, hins_union] at hih
          have hcast1 : ((B.card + 1 : ℕ) : ℝ) = (B.card : ℝ) + 1 := by push_cast; ring
          have hcast2 :
              ((bluePriceFrom (roadDigraph s l) (insert v (B ∪ belowLayer s l lo)) t - 1 : ℕ) : ℝ) ≤
                (b : ℝ) - 1 := by
            have h1 : ((bluePriceFrom (roadDigraph s l)
                (insert v (B ∪ belowLayer s l lo)) t - 1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show bluePriceFrom (roadDigraph s l)
                (insert v (B ∪ belowLayer s l lo)) t - 1 ≤ b - 1 by omega)
            rw [Nat.cast_sub hbpos, Nat.cast_one] at h1
            exact h1
          linarith
        · -- Pick minimal blocking `M ⊆ insert v B`.
          have hexMin : ∃ M : Finset (RoadVertex s l), M ⊆ insert v B ∧
              ¬ SliceUnblocked s l lo M t ∧
              ∀ M' : Finset (RoadVertex s l), M' ⊂ M → SliceUnblocked s l lo M' t := by
            suffices haux : ∀ (n : ℕ) (S : Finset (RoadVertex s l)), S.card ≤ n →
                S ⊆ insert v B → ¬ SliceUnblocked s l lo S t →
                ∃ M ⊆ S, ¬ SliceUnblocked s l lo M t ∧
                  ∀ M', M' ⊂ M → SliceUnblocked s l lo M' t from
              haux (insert v B).card (insert v B) le_rfl subset_rfl hUnb'
            intro n
            induction n with
            | zero =>
              intro S hSc _ hSbl
              exact ⟨S, subset_rfl, hSbl, fun M' hss => by have := Finset.card_lt_card hss; omega⟩
            | succ n ihn =>
              intro S hSc hSsub hSbl
              by_cases hm : ∀ M', M' ⊂ S → SliceUnblocked s l lo M' t
              · exact ⟨S, subset_rfl, hSbl, hm⟩
              · push Not at hm
                obtain ⟨M', hss, hM'bl⟩ := hm
                obtain ⟨M, hMM', hMbl, hMm⟩ := ihn M' (by have := Finset.card_lt_card hss; omega)
                  (hss.subset.trans hSsub) hM'bl
                exact ⟨M, hMM'.trans hss.subset, hMbl, hMm⟩
          obtain ⟨M, hMsubB', hMbl, hMmin⟩ := hexMin
          have hvM : v ∈ M := by
            by_contra hvnotM
            have hMsubB : M ⊆ B := fun w hw =>
              (Finset.mem_insert.1 (hMsubB' hw)).resolve_left fun heq => hvnotM (heq ▸ hw)
            exact hMbl (hUnb.anti hMsubB)
          have hMne : M.Nonempty := ⟨v, hvM⟩
          have hMsubS : M ⊆ roadSlice s l lo t := hMsubB'.trans hB'sub
          let cols := M.image RoadVertex.col
          have hcols_ne : cols.Nonempty := hMne.image _
          let a := cols.min' hcols_ne
          let c := cols.max' hcols_ne
          have hMlo : ∀ w ∈ M, a ≤ w.col :=
            fun w hw => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
          have hMhi : ∀ w ∈ M, w.col ≤ c :=
            fun w hw => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
          obtain ⟨wa, hwaM, hwa⟩ := Finset.mem_image.1 (Finset.min'_mem cols hcols_ne)
          obtain ⟨wc, hwcM, hwc⟩ := Finset.mem_image.1 (Finset.max'_mem cols hcols_ne)
          have hlo_a : lo ≤ a := by
            have := (Finset.mem_filter.1 (hMsubS hwaM)).2.1; omega
          have hac : a ≤ c := by
            have := hMhi wa hwaM; omega
          have hct_lt : c < t.col := by
            have hwc_ne_t : wc ≠ t := by
              intro heq
              subst heq
              rcases Finset.mem_insert.1 (hMsubB' hwcM) with hv_eq | htB
              · exact hvt hv_eq.symm
              · exact hUnb.notMem htB
            have hreach := (Finset.mem_filter.1 (hMsubS hwcM)).2.2
            have hle := (reflTransGen_roadDigraph_iff hs hl).1 hreach |>.1
            have hne_col : wc.col ≠ t.col := by
              intro hcol_eq
              rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨w', hww', hw't⟩
              · exact hwc_ne_t rfl
              · have := hww'.1
                have := (reflTransGen_roadDigraph_iff hs hl).1 hw't |>.1
                omega
            omega
          have hMcard := card_ge_of_slice_minimal_blocking hs hl hMbl hMmin hlo_a hac
            (le_of_lt hct_lt) hMlo hMhi ⟨wa, hwaM, hwa⟩ ⟨wc, hwcM, hwc⟩
          let x := a - lo
          let y := t.col - c
          let d := c - a + 1
          have halg := roadPhi_step hs hgt1 (show 1 ≤ y by omega) (show 1 ≤ d by omega)
            (show x + y + d = t.col - lo + 1 by omega) hMcard
          -- Blue branch:
          have hblue_branch : (M.card : ℝ) + roadPhi s y ≤ (B.card : ℝ) + (b : ℝ) := by
            let B_above := B.filter fun w => c + 1 ≤ w.col
            have hBa_sub : B_above ⊆ roadSlice s l (c + 1) t := fun w hw => by
              rw [Finset.mem_filter] at hw
              exact Finset.mem_filter.2
                ⟨Finset.mem_univ _, hw.2, (Finset.mem_filter.1 (hBsub hw.1)).2.2⟩
            have hBa_unb : SliceUnblocked s l (c + 1) B_above t := by
              have hsuf : ∀ {w : RoadVertex s l}, SliceUnblocked s l lo B w → c + 1 ≤ w.col →
                  SliceUnblocked s l (c + 1) B_above w := by
                intro w hw hwc1
                induction hw with
                | base hcol _ => omega
                | @step u v' _ huv hvB ih =>
                  have hvBa : v' ∉ B_above := fun hm => hvB (Finset.mem_filter.1 hm).1
                  by_cases heq : v'.col = c + 1
                  · exact .base heq hvBa
                  · have := huv.1; exact .step (ih (by omega)) huv hvBa
              exact hsuf hUnb (by omega)
            have hih_above := ihL (c + 1) t (by omega) (by omega) B_above hBa_sub hBa_unb
            have hlen_y : t.col - (c + 1) + 1 = y := by omega
            rw [hlen_y] at hih_above
            have hdisj : Disjoint M B_above := by
              rw [Finset.disjoint_left]
              intro w hwM hwBa
              have := hMhi w hwM; have := (Finset.mem_filter.1 hwBa).2; omega
            have hcard_union : M.card + B_above.card ≤ B.card + 1 := by
              have hBa_sub_B : B_above ⊆ B := Finset.filter_subset (fun w => c + 1 ≤ w.col) B
              have hle := Finset.card_le_card (Finset.union_subset hMsubB'
                (hBa_sub_B.trans (Finset.subset_insert _ _)))
              rw [Finset.card_union_of_disjoint hdisj, hB'card] at hle
              exact hle
            have hsub_blue :
                insert v (B ∪ belowLayer s l lo) ⊆ B_above ∪ belowLayer s l (c + 1) := by
              intro w hw
              rcases Finset.mem_insert.1 hw with rfl | hw'
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := hMhi w hvM; omega⟩)
              · rcases Finset.mem_union.1 hw' with hwB | hwl
                · by_cases hge : c + 1 ≤ w.col
                  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwB, hge⟩)
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
                · have := (Finset.mem_filter.1 hwl).2
                  exact Finset.mem_union_right _
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
            have hanti := bluePriceFrom_anti hwf hsub_blue t
            have hcast_u : (M.card : ℝ) + (B_above.card : ℝ) ≤ (B.card : ℝ) + 1 := by
              exact_mod_cast hcard_union
            have hcast_b :
                ((bluePriceFrom (roadDigraph s l)
                  (B_above ∪ belowLayer s l (c + 1)) t - 1 : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
              have h1 : ((bluePriceFrom (roadDigraph s l)
                  (B_above ∪ belowLayer s l (c + 1)) t - 1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show bluePriceFrom (roadDigraph s l)
                  (B_above ∪ belowLayer s l (c + 1)) t - 1 ≤ b - 1 by omega)
              rw [Nat.cast_sub hbpos, Nat.cast_one] at h1
              exact h1
            linarith
          -- Red branch:
          have hred_branch : ((M.card : ℝ) - 1) + roadPhi s x ≤ (B.card : ℝ) + (b : ℝ) := by
            have hMcard_le : M.card ≤ B.card + 1 := by
              have := Finset.card_le_card hMsubB'; rw [hB'card] at this; exact this
            by_cases hx0 : x = 0
            · have hphi0 : roadPhi s x = 0 := by simp [roadPhi, hx0]
              rw [hphi0]
              have : (M.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast hMcard_le
              linarith
            · obtain ⟨s0, hs0col, hp_s0t⟩ := hUnb.exists_bFreePath
              have hp_s0v : BFreePath (roadDigraph s l) B s0 v :=
                (hp_s0t.insert_cases v).resolve_left fun hfree =>
                  hUnb' (sliceUnblocked_of_bFreePath hfree (.base hs0col hfree.start_notMem))
              have hsplit_path : ∀ {p q : RoadVertex s l},
                  BFreePath (roadDigraph s l) B p q → p.col ≤ a - 1 → a - 1 ≤ q.col →
                  ∃ u : RoadVertex s l, u.col = a - 1 ∧
                    BFreePath (roadDigraph s l) B p u ∧ BFreePath (roadDigraph s l) B u q := by
                intro p q hpq hp_le hq_ge
                induction hpq with
                | refl hpB => exact ⟨_, by omega, .refl hpB, .refl hpB⟩
                | @step p w q hpB hpw hrest ih =>
                  by_cases hpeq : p.col = a - 1
                  · exact ⟨p, hpeq, .refl hpB, .step hpB hpw hrest⟩
                  · have := hpw.1
                    obtain ⟨u, huc, hwu, huq⟩ := ih (by omega) hq_ge
                    exact ⟨u, huc, .step hpB hpw hwu, huq⟩
              have hv_ge_a : a ≤ v.col := hMlo v hvM
              obtain ⟨u, hucol, hp_s0u, hp_uv⟩ := hsplit_path hp_s0v (by omega) (by omega)
              let B_below := B.filter fun w => w ∈ roadSlice s l lo u
              have hBb_sub : B_below ⊆ roadSlice s l lo u := fun w hw => (Finset.mem_filter.1 hw).2
              have hBb_unb : SliceUnblocked s l lo B_below u :=
                (sliceUnblocked_of_bFreePath hp_s0u (.base hs0col hp_s0u.start_notMem)).anti
                  (Finset.filter_subset _ _)
              have hih_below := ihL lo u (by omega) (by omega) B_below hBb_sub hBb_unb
              have hlen_x : u.col - lo + 1 = x := by omega
              rw [hlen_x] at hih_below
              have hdisj : Disjoint (M.erase v) B_below := by
                rw [Finset.disjoint_left]
                intro w hwM hwBb
                have hge_a := hMlo w (Finset.mem_of_mem_erase hwM)
                have hle_u := (reflTransGen_roadDigraph_iff hs hl).1
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hwBb).2).2.2 |>.1
                omega
              have hM_er_sub : M.erase v ⊆ B := fun w hw => by
                rw [Finset.mem_erase] at hw
                exact (Finset.mem_insert.1 (hMsubB' hw.2)).resolve_left hw.1
              have hcard_red : (M.card - 1) + B_below.card ≤ B.card := by
                have hBb_sub_B : B_below ⊆ B := Finset.filter_subset _ B
                have hle := Finset.card_le_card (Finset.union_subset hM_er_sub hBb_sub_B)
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvM] at hle
                exact hle
              have hwin_v : BlueWins (roadDigraph s l) b (B ∪ belowLayer s l lo) {v} := by
                obtain ⟨_, hwv⟩ := blueWins_bluePriceFrom_sub_one hvnot
                  (exists_blueWins hwf (B ∪ belowLayer s l lo) v).choose_spec
                exact hwv.mono (by omega)
              have hp_uv' : BFreePath (roadDigraph s l) (B ∪ belowLayer s l lo) u v := by
                have hlift_p : ∀ {p q : RoadVertex s l}, BFreePath (roadDigraph s l) B p q →
                    lo ≤ p.col → BFreePath (roadDigraph s l) (B ∪ belowLayer s l lo) p q := by
                  intro p q hpq hplo
                  induction hpq with
                  | @refl p hpB =>
                    refine .refl fun hm => (Finset.mem_union.1 hm).elim hpB fun hl' => ?_
                    have := (Finset.mem_filter.1 hl').2; omega
                  | @step p w q hpB hpw _ ih =>
                    have hnot : p ∉ B ∪ belowLayer s l lo := fun hm =>
                      (Finset.mem_union.1 hm).elim hpB fun hl' => by
                        have := (Finset.mem_filter.1 hl').2; omega
                    have := hpw.1
                    exact .step hnot hpw (ih (by omega))
                exact hlift_p hp_uv (by omega)
              have hwin_u :
                  BlueWins (roadDigraph s l) b (B_below ∪ belowLayer s l lo) {u} := by
                refine (blueWins_singleton_of_bFreePath hp_uv' hwin_v).of_subset_strictAncestors
                  fun w hw htr => ?_
                rcases Finset.mem_union.1 hw with hwB | hwl
                · by_cases hwlo : lo ≤ w.col
                  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwB,
                      Finset.mem_filter.2 ⟨Finset.mem_univ _, hwlo, htr.to_reflTransGen⟩⟩)
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
                · exact Finset.mem_union_right _ hwl
              have hbp_u :
                  bluePriceFrom (roadDigraph s l) (B_below ∪ belowLayer s l lo) u ≤ b + 1 :=
                bluePriceFrom_le hwin_u
              have hMpos : 1 ≤ M.card := Finset.card_pos.2 hMne
              have hcast_red : ((M.card : ℝ) - 1) + (B_below.card : ℝ) ≤ (B.card : ℝ) := by
                have h1 : ((M.card - 1 : ℕ) : ℝ) + (B_below.card : ℝ) ≤ (B.card : ℝ) := by
                  exact_mod_cast hcard_red
                rw [Nat.cast_sub hMpos, Nat.cast_one] at h1
                exact h1
              have hcast_bu :
                  ((bluePriceFrom (roadDigraph s l) (B_below ∪ belowLayer s l lo) u - 1 : ℕ) : ℝ) ≤
                    (b : ℝ) := by
                exact_mod_cast (show bluePriceFrom (roadDigraph s l)
                  (B_below ∪ belowLayer s l lo) u - 1 ≤ b by omega)
              linarith
          exact le_trans halg (max_le hblue_branch hred_branch)

/-- **Lemma `lem:road-graph` (Lower bound)**: for `2 ≤ s ≤ l`,
`(s + 1) / 2 + (s / 4) * log (l / s) ≤ Blue(R(s, l))`. -/
theorem bluePrice_roadDigraph_lower {s l : ℕ} (hs : 2 ≤ s) (hl : s ≤ l) :
    ((s : ℝ) + 1) / 2 + ((s : ℝ) / 4) * Real.log ((l : ℝ) / s) ≤
      (bluePrice (roadDigraph s l) (roadSink (by omega) hl) : ℝ) := by
  have hwf := wellFounded_roadDigraph s l
  have h0 : belowLayer s l 0 = ∅ := by ext v; simp [belowLayer]
  have hUnb0 : SliceUnblocked s l 0 ∅ (roadSink (by omega) hl) := by
    rw [sliceUnblocked_zero_iff_unblocked]
    exact unblocked_empty hwf (roadSink (by omega) hl)
  have hinv := roadPhi_le_card_add_bluePriceFrom hs hl l 0 (roadSink (by omega) hl)
    (Nat.zero_le _) (by simp [roadSink_col]; omega) ∅ (Finset.empty_subset _) hUnb0
  rw [Finset.empty_union, h0, Finset.card_empty, Nat.cast_zero, zero_add] at hinv
  have hlen : (roadSink (by omega) hl).col - 0 + 1 = l := by
    simp [roadSink_col]; omega
  rw [hlen] at hinv
  have hbp1 : 1 ≤ bluePrice (roadDigraph s l) (roadSink (by omega) hl) :=
    one_le_bluePriceFrom hwf ∅ (roadSink (by omega) hl)
  have hcast : ((bluePrice (roadDigraph s l) (roadSink (by omega) hl) - 1 : ℕ) : ℝ) =
      (bluePrice (roadDigraph s l) (roadSink (by omega) hl) : ℝ) - 1 := by
    rw [Nat.cast_sub hbp1, Nat.cast_one]
  change roadPhi s (l : ℝ) ≤
    ((bluePrice (roadDigraph s l) (roadSink (by omega) hl) - 1 : ℕ) : ℝ) at hinv
  rw [hcast] at hinv
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hnot1 : ¬ (l : ℝ) ≤ 1 := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 2 ≤ l by omega)
    linarith
  by_cases hls : l = s
  · subst hls
    simp only [roadPhi, hnot1, le_refl, ↓reduceIte] at hinv
    rw [div_self (by linarith), Real.log_one, mul_zero, add_zero]
    linarith
  · have hnotle : ¬ (l : ℝ) ≤ (s : ℝ) := by
      have : (s : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show s + 1 ≤ l by omega)
      linarith
    simp only [roadPhi, hnot1, hnotle, ↓reduceIte] at hinv
    linarith

/-- Linear-in-height blue winning strategy on any slice of `R(s, l)` (in-degree `≤ 2`). -/
private theorem blueWins_roadDigraph_linear {s l : ℕ} :
    ∀ (h : ℕ) (lo : ℕ) (B : Finset (RoadVertex s l)) (t : RoadVertex s l),
      (∀ u : RoadVertex s l, u.col + 1 = lo → u ∈ B) →
      lo ≤ t.col → t.col - lo ≤ h →
      BlueWins (roadDigraph s l) (h + 1) B {t} := by
  intro h
  induction h with
  | zero =>
    intro lo B t hcov hlo hh
    exact .win (Finset.mem_singleton_self t) fun u huv => hcov u (by have := huv.1; omega)
  | succ h ih =>
    intro lo B t hcov hlo hh
    by_cases h0 : t.col = lo
    · exact .win (Finset.mem_singleton_self t) fun u huv => hcov u (by have := huv.1; omega)
    · obtain ⟨p, hpc, hp⟩ := roadDigraph_inDegree_le_two t
      by_cases hu1 : ∃ u₁, (roadDigraph s l).Adj u₁ t
      · obtain ⟨u₁, hu₁⟩ := hu1
        have hu1col : u₁.col + 1 = t.col := hu₁.1.symm
        have hwin1 : BlueWins (roadDigraph s l) (h + 1) B {u₁} :=
          ih lo B u₁ hcov (by omega) (by omega)
        refine .step_any u₁ ?_ ((hwin1.mono (Nat.le_succ _)).mono_sets subset_rfl
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
        by_cases hu2 : ∃ u₂, (roadDigraph s l).Adj u₂ t ∧ u₂ ≠ u₁
        · obtain ⟨u₂, hu₂, hne⟩ := hu2
          have hu2col : u₂.col + 1 = t.col := hu₂.1.symm
          have hwin2 : BlueWins (roadDigraph s l) (h + 1) (insert u₁ B) {u₂} :=
            (ih lo B u₂ hcov (by omega) (by omega)).mono_sets (Finset.subset_insert _ _) subset_rfl
          refine .step_any u₂ ?_ (hwin2.mono_sets subset_rfl
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
          refine .win (Finset.mem_singleton_self t) fun u hu => ?_
          have hpair : p = {u₁, u₂} := by
            refine (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset (hp u₁ hu₁) (Finset.singleton_subset_iff.2 (hp u₂ hu₂)))
              ?_).symm
            rw [Finset.card_pair hne.symm]; exact hpc
          have hu_in : u ∈ ({u₁, u₂} : Finset (RoadVertex s l)) := hpair ▸ hp u hu
          rcases Finset.mem_insert.1 hu_in with rfl | h2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.1 h2]; exact Finset.mem_insert_self _ _
        · push Not at hu2
          refine .win (Finset.mem_singleton_self t) fun u hu => ?_
          exact (hu2 u hu) ▸ Finset.mem_insert_self _ _
      · push Not at hu1
        exact .win (Finset.mem_singleton_self t) fun u hu => (hu1 u hu).elim

/-- Querying all vertices of a finset `Q` in `BlueWins`. -/
private theorem blueWins_query_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    (Q : Finset V) :
    ∀ {B : Finset V} {t : V} {b₁ b₂ : ℕ},
      (∀ w ∈ Q, BlueWins G b₁ B {w}) →
      BlueWins G b₂ (Q ∪ B) {t} →
      BlueWins G (Q.card + max b₁ b₂) B {t} := by
  induction Q using Finset.induction_on with
  | empty =>
    intro B t b₁ b₂ _ h2
    simp only [Finset.card_empty, zero_add, Finset.empty_union] at h2 ⊢
    exact h2.mono (le_max_right _ _)
  | @insert q Q hqQ ih =>
    intro B t b₁ b₂ h1 h2
    rw [Finset.card_insert_of_notMem hqQ,
      show Q.card + 1 + max b₁ b₂ = (Q.card + max b₁ b₂) + 1 by omega]
    refine .step_any q ?_ ?_
    · exact ih (B := insert q B)
        (fun w hw => (h1 w (Finset.mem_insert_of_mem hw)).mono_sets (Finset.subset_insert _ _)
          subset_rfl)
        (by rwa [Finset.union_insert, ← Finset.insert_union])
    · exact ((h1 q (Finset.mem_insert_self _ _)).mono (by omega)).mono_sets subset_rfl
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))

/-- Divide-and-conquer blue winning strategy on `R(s, l)`. -/
private theorem blueWins_roadDigraph_dnc {s l : ℕ} :
    ∀ (k lo : ℕ) (B : Finset (RoadVertex s l)) (t : RoadVertex s l),
      (∀ u : RoadVertex s l, u.col + 1 = lo → u ∈ B) →
      lo ≤ t.col → t.col - lo ≤ s * 2 ^ k →
      BlueWins (roadDigraph s l) (s * k + s + 1) B {t} := by
  intro k
  induction k with
  | zero =>
    intro lo B t hcov hlo hspan
    simp only [pow_zero, mul_one, mul_zero, zero_add] at hspan ⊢
    exact blueWins_roadDigraph_linear s lo B t hcov hlo hspan
  | succ k ih =>
    intro lo B t hcov hlo hspan
    by_cases hsmall : t.col - lo ≤ s
    · exact (blueWins_roadDigraph_linear s lo B t hcov hlo hsmall).mono (by omega)
    · let mid := (lo + t.col) / 2
      have hspan2 : t.col - lo ≤ 2 * (s * 2 ^ k) := by
        have : s * 2 ^ (k + 1) = 2 * (s * 2 ^ k) := by rw [pow_succ]; ring
        omega
      have hleft : mid - lo ≤ s * 2 ^ k := by dsimp [mid]; omega
      have hright : t.col - (mid + 1) ≤ s * 2 ^ k := by dsimp [mid]; omega
      have hq := blueWins_query_finset (G := roadDigraph s l) (roadLayer s l mid) (B := B)
        (t := t) (b₁ := s * k + s + 1) (b₂ := s * k + s + 1)
        (fun w hw => by
          have hwcol : w.col = mid := (Finset.mem_filter.1 hw).2
          exact ih lo B w hcov (by omega) (by omega))
        (ih (mid + 1) (roadLayer s l mid ∪ B) t
          (fun u hu => Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))
          (by omega) hright)
      have hcard := card_roadLayer_le s l mid
      refine hq.mono ?_
      rw [max_self, Nat.mul_succ]
      omega

/-- **Lemma `lem:road-graph` (Upper bound, discrete form)**: for `1 ≤ s ≤ l`,
`Blue(R(s, l)) ≤ s * Nat.clog 2 (l / s + 1) + s + 2`. -/
theorem bluePrice_roadDigraph_upper_nat {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) :
    bluePrice (roadDigraph s l) (roadSink hs hl) ≤ s * Nat.clog 2 (l / s + 1) + s + 2 := by
  let k := Nat.clog 2 (l / s + 1)
  have hpow : l / s + 1 ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) (l / s + 1)
  have hspan : (roadSink hs hl).col - 0 ≤ s * 2 ^ k := by
    have hdiv : l < s * (l / s + 1) := by
      have := Nat.lt_div_mul_add (a := l) (b := s) (by omega)
      nlinarith
    have hmul : s * (l / s + 1) ≤ s * 2 ^ k := Nat.mul_le_mul_left s hpow
    simp only [roadSink_col, Nat.sub_zero]
    omega
  exact bluePriceFrom_le (blueWins_roadDigraph_dnc k 0 ∅ (roadSink hs hl)
    (fun _ hu => by omega) (Nat.zero_le _) hspan)

/-- **Lemma `lem:road-graph`**: for every road graph `R(s, l)` with `2 ≤ s ≤ l`,
`Blue(R(s, l)) = Θ(s · max(log(l / s), 1))`, with explicit universal constants `1 / 4` and `6`. -/
theorem bluePrice_roadDigraph_bounds {s l : ℕ} (hs : 2 ≤ s) (hl : s ≤ l) :
    ((s : ℝ) / 4) * max (Real.log ((l : ℝ) / s)) 1 ≤
        (bluePrice (roadDigraph s l) (roadSink (by omega) hl) : ℝ) ∧
      (bluePrice (roadDigraph s l) (roadSink (by omega) hl) : ℝ) ≤
        6 * (s : ℝ) * max (Real.log ((l : ℝ) / s)) 1 := by
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlR : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hls1 : (1 : ℝ) ≤ (l : ℝ) / s := (one_le_div (by linarith)).2 hlR
  have hlog_nn : 0 ≤ Real.log ((l : ℝ) / s) := Real.log_nonneg hls1
  constructor
  · have hlow := bluePrice_roadDigraph_lower hs hl
    rcases le_total (Real.log ((l : ℝ) / s)) 1 with hle | hge
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hge]; nlinarith
  · have hup : (bluePrice (roadDigraph s l) (roadSink (by omega) hl) : ℝ) ≤
        (s : ℝ) * (Nat.clog 2 (l / s + 1) : ℝ) + (s : ℝ) + 2 := by
      exact_mod_cast bluePrice_roadDigraph_upper_nat (by omega : 1 ≤ s) hl
    have hclog_le : (Nat.clog 2 (l / s + 1) : ℝ) ≤ 2 * Real.log ((l : ℝ) / s) + 2 := by
      let q := l / s + 1
      have hq2 : 2 ≤ q := by have := Nat.div_pos hl (by omega); omega
      let k := Nat.clog 2 q
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have h1 := Nat.le_pow_clog (b := 2) (by norm_num) q
        change q ≤ 2 ^ k at h1
        rw [hk_eq] at h1
        omega
      have hpow_lt : 2 ^ (k - 1) < q :=
        Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < q)
      have hq_le : (q : ℝ) ≤ 2 * ((l : ℝ) / s) := by
        have hdiv : (l / s : ℕ) * s ≤ l := Nat.div_mul_le_self l s
        have hdivR : ((l / s : ℕ) : ℝ) ≤ (l : ℝ) / s := by
          rw [le_div_iff₀ (by linarith)]; exact_mod_cast hdiv
        have hqR : (q : ℝ) = ((l / s : ℕ) : ℝ) + 1 := by simp [q]
        linarith
      have hpowR : (2 : ℝ) ^ (k - 1) ≤ 2 * ((l : ℝ) / s) := by
        have h1 : ((2 ^ (k - 1) : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hpow_lt
        push_cast at h1; linarith
      have hlog_pow : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log ((l : ℝ) / s) := by
        have h1 := Real.log_le_log (by positivity) hpowR
        rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
        exact h1
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hkR] at hlog_pow
      have hlog2_pos : 0 < Real.log 2 := by linarith
      have hinv : Real.log ((l : ℝ) / s) / Real.log 2 ≤ 2 * Real.log ((l : ℝ) / s) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      nlinarith [div_mul_cancel₀ (Real.log ((l : ℝ) / s)) (ne_of_gt hlog2_pos)]
    have hmax1 : (1 : ℝ) ≤ max (Real.log ((l : ℝ) / s)) 1 := le_max_right _ _
    have hmaxL : Real.log ((l : ℝ) / s) ≤ max (Real.log ((l : ℝ) / s)) 1 := le_max_left _ _
    nlinarith

/-- **Corollary (Black vs. Blue separation on road graphs)**: for any `s : ℕ → ℕ` with `1 ≤ s n`
and `s(n) = O(n^(1/2 - ε))` (`0 < ε < 1/2`), the road graphs `G_n = R(w_n, l_n)` have at most `n`
vertices (for large `n`), `Black(G_n) ≤ 4 * s n`, and
`Blue(G_n) ≥ (ε / 4) * s n * log n`. -/
theorem exists_roadGraph_separation (s : ℕ → ℕ) (hs_pos : ∀ n, 1 ≤ s n)
    {ε C : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hC : 0 < C)
    (hs_ub : ∀ n : ℕ, 1 ≤ n → (s n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    ∃ (N₀ : ℕ), ∀ n ≥ N₀,
      let w := max 2 (s n)
      let l := max w (n / w)
      have hl : w ≤ l := le_max_left _ _
      Fintype.card (RoadVertex w l) ≤ n ∧
        blackPebblingPrice (roadDigraph w l) (roadSink (by omega) hl) ≤ 4 * s n ∧
        (ε / 4) * (s n : ℝ) * Real.log (n : ℝ) ≤
          (bluePrice (roadDigraph w l) (roadSink (by omega) hl) : ℝ) := by
  let M : ℝ := max 2 C
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMC : C ≤ M := le_max_right _ _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * M ^ 2) ^ (1 / ε))
  refine ⟨max 16 (N₁ + 1), fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let w := max 2 (s n)
  let l := max w (n / w)
  have hw2 : 2 ≤ w := le_max_left _ _
  have hwl : w ≤ l := le_max_left _ _
  have hsn1 : 1 ≤ s n := hs_pos n
  have hw_ub : (w : ℝ) ≤ M * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hn1 (by linarith)
    have hs_n := hs_ub n (by omega)
    have : (w : ℝ) = max (2 : ℝ) (s n : ℝ) := by simp [w]
    rw [this]
    exact max_le (by nlinarith) (by nlinarith)
  have hneps : 4 * M ^ 2 ≤ (n : ℝ) ^ ε := by
    have hbase : (4 * M ^ 2) ^ (1 / ε) ≤ (n : ℝ) := by
      have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₁ ≤ n by omega)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase (le_of_lt hε0)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hε0), Real.rpow_one] at hpow
    exact hpow
  have hw2_le_n : (w : ℝ) ^ 2 ≤ (n : ℝ) / (4 * (n : ℝ) ^ ε) := by
    have hsq : (w : ℝ) ^ 2 ≤ M ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 := by nlinarith
    have hpow2 : ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 = (n : ℝ) ^ (1 - 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
      congr 1; norm_num; ring
    have hsplit : (n : ℝ) ^ (1 - 2 * ε) * (n : ℝ) ^ (2 * ε) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
    have h2eps : (n : ℝ) ^ (2 * ε) = (n : ℝ) ^ ε * (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    rw [le_div_iff₀ (by positivity)]
    have hpos_eps : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
    have hprod : (4 * M ^ 2) * (n : ℝ) ^ ε ≤ (n : ℝ) ^ ε * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hneps (le_of_lt hpos_eps)
    rw [hpow2] at hsq
    have hmul1 : (w : ℝ) ^ 2 * (4 * (n : ℝ) ^ ε) ≤
        (4 * M ^ 2 * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 - 2 * ε) := by nlinarith
    have hmul2 : (4 * M ^ 2 * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 - 2 * ε) ≤
        ((n : ℝ) ^ ε * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 - 2 * ε) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    rw [← h2eps, mul_comm ((n : ℝ) ^ (2 * ε)), hsplit] at hmul2
    linarith
  have hneps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 (le_of_lt hε0)
  have hwsq_le : w * w ≤ n := by
    have h1 : (w : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
      have : (n : ℝ) / (4 * (n : ℝ) ^ ε) ≤ (n : ℝ) / 4 :=
        div_le_div_of_nonneg_left (le_of_lt hnpos) (by norm_num) (by linarith)
      linarith
    have h2 : ((w * w : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
    exact_mod_cast h2
  have hl_eq : l = n / w := max_eq_right ((Nat.le_div_iff_mul_le (by omega)).2 hwsq_le)
  refine ⟨?_, ?_, ?_⟩
  · refine (card_roadVertex_le hwl).trans ?_
    rw [hl_eq]; exact Nat.mul_div_le n w
  · have hbk := blackPebblingPrice_roadDigraph_le (by omega : 1 ≤ w) hwl
    have hw_le : w ≤ 2 * s n := by simp only [w]; omega
    exact hbk.trans (by omega)
  · have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
    have hlw_ge : (n : ℝ) ^ ε ≤ (l : ℝ) / w := by
      have hdiv_gt : (n : ℝ) / w - 1 ≤ (l : ℝ) := by
        rw [hl_eq]
        have hlt : n < w * (n / w + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := w) (by omega); nlinarith
        have hltR : (n : ℝ) < (w : ℝ) * (((n / w : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hwpos]; linarith
      have h1 : (n : ℝ) / ((w : ℝ) ^ 2) - 1 / (w : ℝ) ≤ (l : ℝ) / w := by
        have := div_le_div_of_nonneg_right hdiv_gt (le_of_lt hwpos)
        have hrew : ((n : ℝ) / (w : ℝ) - 1) / (w : ℝ) = (n : ℝ) / (w : ℝ) ^ 2 - 1 / (w : ℝ) := by
          field_simp
        linarith
      have h2 : 4 * (n : ℝ) ^ ε ≤ (n : ℝ) / (w : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at hw2_le_n ⊢; linarith
      have h3 : (1 : ℝ) / (w : ℝ) ≤ 1 := by
        rw [div_le_one hwpos]; exact_mod_cast (show 1 ≤ w by omega)
      linarith
    have hlog_ge : ε * Real.log (n : ℝ) ≤ Real.log ((l : ℝ) / w) := by
      have h1 := Real.log_le_log (by positivity) hlw_ge
      rwa [Real.log_rpow hnpos] at h1
    have hblue := (bluePrice_roadDigraph_bounds hw2 hwl).1
    have hsn_le_w : (s n : ℝ) ≤ (w : ℝ) := by exact_mod_cast (le_max_right 2 (s n))
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hmax_ge : ε * Real.log (n : ℝ) ≤ max (Real.log ((l : ℝ) / w)) 1 :=
      le_trans hlog_ge (le_max_left _ _)
    have hprod_nn : 0 ≤ ε * Real.log (n : ℝ) := mul_nonneg (le_of_lt hε0) hlogn_nn
    have hstep1 : (ε / 4) * (s n : ℝ) * Real.log (n : ℝ) ≤
        ((w : ℝ) / 4) * (ε * Real.log (n : ℝ)) := by nlinarith
    have hstep2 : ((w : ℝ) / 4) * (ε * Real.log (n : ℝ)) ≤
        ((w : ℝ) / 4) * max (Real.log ((l : ℝ) / w)) 1 :=
      mul_le_mul_of_nonneg_left hmax_ge (by positivity)
    linarith

end BlueRoadBounds

end Papers.arxiv_2608_06443
