module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar `(3 + ε)`-Spanner Lower Bound: Path Structure and Grid Density Lemmas

This module formalizes the preliminary path structure lemmas and basic grid construction from the
first half of Section 3 (`sec:lower` and `obs:height`) of "Bichromatic Geometric Spanners"
(`arXiv:2607.10062v2`):

* **Opposite-sides geometry**: `IsUnitSquareOppositeSides R B` places `R` on `{0} × [0, 1]` and
  `B` on `{1} × [0, 1]`, with `disjoint_of_isUnitSquareOppositeSides`,
  `dist_sq_of_oppositeSides`, `one_le_dist_of_oppositeSides`, and
  `dist_le_sqrt_two_of_oppositeSides`.
* **Path length and vertical excursion bounds**: `bipartite_walk_length_one_or_three`
  (`lem:onethree`) and `walk_vert_y_dist_lt_three_mul` (`lem:y9h`).
* **Basic grid construction and sharp strip density bounds**: `lbCount`, `lbBasicRed`,
  `lbBasicBlue`, `lbBasic_oppositeSides`, `card_lbBasicRed`, `card_lbBasicBlue`,
  `card_lbBasic_union`, `lbBasic_matching_y`, sharp `obs:height` density bounds
  (`card_lbBasicRed_Ico_ge`, `card_lbBasicRed_Icc_ge`, `card_lbBasicRed_Icc_le` and their blue
  counterparts), and `literal_obs_height_counterexample`.

## Main declarations

* `Papers.arxiv_2607_10062.IsUnitSquareOppositeSides`
* `Papers.arxiv_2607_10062.bipartite_walk_length_one_or_three`
* `Papers.arxiv_2607_10062.walk_vert_y_dist_lt_three_mul`
* `Papers.arxiv_2607_10062.lbCount`, `Papers.arxiv_2607_10062.lbBasicRed`,
  `Papers.arxiv_2607_10062.lbBasicBlue`
* `Papers.arxiv_2607_10062.card_lbBasicRed_Ico_ge`,
  `Papers.arxiv_2607_10062.card_lbBasicRed_Icc_ge`,
  `Papers.arxiv_2607_10062.card_lbBasicRed_Icc_le`
* `Papers.arxiv_2607_10062.card_lbBasicBlue_Ico_ge`,
  `Papers.arxiv_2607_10062.card_lbBasicBlue_Icc_ge`,
  `Papers.arxiv_2607_10062.card_lbBasicBlue_Icc_le`
* `Papers.arxiv_2607_10062.literal_obs_height_counterexample`

## Source correspondence

* Section 3 (`sec:lower`): `IsUnitSquareOppositeSides`, `bipartite_walk_length_one_or_three`
  (`lem:onethree`), and `walk_vert_y_dist_lt_three_mul` (`lem:y9h`).
* Section 3.1 (`ssec:LB`, `obs:height`): `lbCount`, `lbBasicRed`, `lbBasicBlue`, sharp density
  bounds `card_lbBasicRed_*` / `card_lbBasicBlue_*`, and `literal_obs_height_counterexample`.

## Formalization notes

In `v2` (`arxiv-main.tex:732-734`), Observation `obs:height` asserts that every horizontal strip
`[0, 1] × I` of height `h` contains exactly `⌊h / (3 √ε)⌋` red points (and likewise blue
points). For `ε = 1 / 100`, where `3 √ε = 3 / 10` and `⌊1 / (3 √ε)⌋ = 3`, no 3-point set on
`{0} × [0, 1]` can satisfy this exact equality on all subintervals `[a, b] ⊆ [0, 1]`
(`literal_obs_height_counterexample`). Using `m = lbCount ε = ⌊1 / (3 √ε)⌋` midpoint-spaced
points `((p + 1 / 2) / m)`, every strip `[0, 1] × [a, b]` (or `[0, 1] × [a, b)`) satisfies the
sharp bounds `⌊m (b - a)⌋ ≤ |R ∩ ([0, 1] × [a, b))| ≤ |R ∩ ([0, 1] × [a, b])| ≤ ⌊m (b - a)⌋ + 1`.
-/

public section

namespace Papers.arxiv_2607_10062

section OppositeSides

/-- `R` lies on the left side `{0} × [0, 1]` and `B` lies on the right side `{1} × [0, 1]`
of the unit square `[0, 1] ^ 2`. -/
@[expose]
def IsUnitSquareOppositeSides (R B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ r ∈ R, r 0 = 0 ∧ 0 ≤ r 1 ∧ r 1 ≤ 1) ∧
    (∀ b ∈ B, b 0 = 1 ∧ 0 ≤ b 1 ∧ b 1 ≤ 1)

private theorem dist_sq_eq_R2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt]
  · simp [Real.dist_eq, sq_abs]
  · positivity

/-- Opposite sides of the unit square are disjoint. -/
theorem disjoint_of_isUnitSquareOppositeSides {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) : Disjoint R B := by
  rw [Finset.disjoint_left]
  intro x hxR hxB
  linarith [(hRB.1 x hxR).1, (hRB.2 x hxB).1]

/-- Squared Euclidean distance between `r ∈ R` and `b ∈ B` on opposite sides. -/
theorem dist_sq_of_oppositeSides {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ R) (hb : b ∈ B) :
    dist r b ^ 2 = 1 + (r 1 - b 1) ^ 2 := by
  rw [dist_sq_eq_R2, (hRB.1 r hr).1, (hRB.2 b hb).1]
  ring

/-- Every pair `(r, b) ∈ R × B` on opposite sides has distance at least `1`. -/
theorem one_le_dist_of_oppositeSides {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ R) (hb : b ∈ B) :
    1 ≤ dist r b := by
  rw [← Real.sqrt_one, ← Real.sqrt_sq dist_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [dist_sq_of_oppositeSides hRB hr hb]
  linarith [sq_nonneg (r 1 - b 1)]

/-- Every pair `(r, b) ∈ R × B` on opposite sides has distance at most `√2`. -/
theorem dist_le_sqrt_two_of_oppositeSides {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ R) (hb : b ∈ B) :
    dist r b ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_of_oppositeSides hRB hr hb]
  refine Real.sqrt_le_sqrt ?_
  have hr1 := (hRB.1 r hr).2
  have hb1 := (hRB.2 b hb).2
  have hprod : 0 ≤ (1 - (r 1 - b 1)) * (1 + (r 1 - b 1)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

end OppositeSides

section PathStructure

private theorem one_le_dist_of_bipartite_adj {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ bipartitePointGraph R B) {u v : EuclideanSpace ℝ (Fin 2)} (hadj : H.Adj u v) :
    1 ≤ dist u v := by
  rcases ((bipartitePointGraph_adj R B u v).mp (hH hadj)).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact one_le_dist_of_oppositeSides hRB hu hv
  · rw [dist_comm]
    exact one_le_dist_of_oppositeSides hRB hv hu

private theorem length_le_walkWeight_of_oppositeSides
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hRB : IsUnitSquareOppositeSides R B)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} (hH : H ≤ bipartitePointGraph R B)
    {u v : EuclideanSpace ℝ (Fin 2)} (p : H.Walk u v) :
    (p.length : ℝ) ≤ walkWeight dist p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkWeight_cons]
    linarith [one_le_dist_of_bipartite_adj hRB hH hadj]

private theorem bipartite_walk_parity {V : Type*} {R B : Finset V} (hdisj : Disjoint R B)
    {H : SimpleGraph V} (hH : H ≤ bipartitePointGraph R B) {u v : V} (p : H.Walk u v) :
    (u ∈ R → v ∈ R → Even p.length) ∧
      (u ∈ R → v ∈ B → Odd p.length) ∧
      (u ∈ B → v ∈ R → Odd p.length) ∧
      (u ∈ B → v ∈ B → Even p.length) := by
  induction p with
  | nil =>
    refine ⟨fun _ _ => ⟨0, rfl⟩, fun hu hb => ?_, fun hb hu => ?_, fun _ _ => ⟨0, rfl⟩⟩
    · exact absurd hu (Finset.disjoint_right.mp hdisj hb)
    · exact absurd hu (Finset.disjoint_right.mp hdisj hb)
  | @cons u m v hadj q ih =>
    have hm_adj := ((bipartitePointGraph_adj R B u m).mp (hH hadj)).2
    have hm_of_R : u ∈ R → m ∈ B := fun huR => by
      rcases hm_adj with ⟨_, hmB⟩ | ⟨huB, _⟩
      · exact hmB
      · exact absurd huR (Finset.disjoint_right.mp hdisj huB)
    have hm_of_B : u ∈ B → m ∈ R := fun huB => by
      rcases hm_adj with ⟨huR, _⟩ | ⟨_, hmR⟩
      · exact absurd huR (Finset.disjoint_right.mp hdisj huB)
      · exact hmR
    refine ⟨fun huR hvR => ?_, fun huR hvB => ?_, fun huB hvR => ?_, fun huB hvB => ?_⟩
    · rcases ih.2.2.1 (hm_of_R huR) hvR with ⟨k, hk⟩
      exact ⟨k + 1, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · rcases ih.2.2.2 (hm_of_R huR) hvB with ⟨k, hk⟩
      exact ⟨k, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · rcases ih.1 (hm_of_B huB) hvR with ⟨k, hk⟩
      exact ⟨k, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · rcases ih.2.1 (hm_of_B huB) hvB with ⟨k, hk⟩
      exact ⟨k + 1, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- For opposite-sides point sets `R, B` and `0 ≤ ε < 5 / √2 - 3`, every `r`-`b` walk in any
subgraph `H ≤ bipartitePointGraph R B` of weight at most `(3 + ε) * dist r b` has length `1` or
`3`. -/
theorem bipartite_walk_length_one_or_three
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hRB : IsUnitSquareOppositeSides R B)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} (hH : H ≤ bipartitePointGraph R B)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_hi : ε < 5 / Real.sqrt 2 - 3)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ R) (hb : b ∈ B)
    (p : H.Walk r b) (hp : walkWeight dist p ≤ (3 + ε) * dist r b) :
    p.length = 1 ∨ p.length = 3 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlen_le : (p.length : ℝ) ≤ walkWeight dist p :=
    length_le_walkWeight_of_oppositeSides hRB hH p
  have hdist_le : (3 + ε) * dist r b ≤ (3 + ε) * Real.sqrt 2 :=
    mul_le_mul_of_nonneg_left (dist_le_sqrt_two_of_oppositeSides hRB hr hb) (by linarith)
  have h5 : (3 + ε) * Real.sqrt 2 < 5 := by
    have hlt : 3 + ε < 5 / Real.sqrt 2 := by linarith
    calc (3 + ε) * Real.sqrt 2
        < (5 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlt hsqrt2
      _ = 5 := div_mul_cancel₀ 5 hsqrt2.ne'
  have hlen_lt5 : p.length < 5 := by
    exact_mod_cast (by linarith : (p.length : ℝ) < 5)
  obtain ⟨k, hk⟩ :=
    (bipartite_walk_parity (disjoint_of_isUnitSquareOppositeSides hRB) hH p).2.1 hr hb
  omega

private theorem sqrt_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg x]

private theorem le_sqrt_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x / 2 - x ^ 2 / 8 ≤ Real.sqrt (1 + x) := by
  rw [Real.le_sqrt (by nlinarith) (by linarith)]
  have hdiff : 1 + x - (1 + x / 2 - x ^ 2 / 8) ^ 2 = x ^ 3 * (8 - x) / 64 := by ring
  have hnonneg : 0 ≤ x ^ 3 * (8 - x) / 64 := by
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    nlinarith
  linarith

private theorem walk_y_bound_contradiction {ε h d : ℝ}
    (hε0 : 0 < ε) (hεh : Real.sqrt ε ≤ h) (hh : h ≤ 1 / 3) (hd : 3 * h ≤ d)
    (hineq : Real.sqrt (1 + d ^ 2) + 2 ≤ (3 + ε) * Real.sqrt (1 + h ^ 2)) : False := by
  have hε_le_h2 : ε ≤ h ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ε) hεh 2
    rwa [Real.sq_sqrt hε0.le] at hsq
  have hh0 : 0 ≤ h := le_trans (Real.sqrt_nonneg ε) hεh
  have hε_lt1 : ε < 1 := by nlinarith
  have hx0 : 0 ≤ (3 * h) ^ 2 := sq_nonneg _
  have hx1 : (3 * h) ^ 2 ≤ 1 := by nlinarith
  have hlb : 1 + (3 * h) ^ 2 / 2 - ((3 * h) ^ 2) ^ 2 / 8 ≤ Real.sqrt (1 + d ^ 2) := by
    have h1 := le_sqrt_one_add hx0 hx1
    have h2 : Real.sqrt (1 + (3 * h) ^ 2) ≤ Real.sqrt (1 + d ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hub : Real.sqrt (1 + h ^ 2) ≤ 1 + h ^ 2 / 2 := sqrt_one_add_le (sq_nonneg h)
  have hmul : (3 + ε) * Real.sqrt (1 + h ^ 2) ≤ (3 + ε) * (1 + h ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hub (by linarith)
  have hpow4 : ((3 * h) ^ 2) ^ 2 ≤ (3 * h) ^ 2 := by nlinarith
  have h3e : (3 + ε) * (1 + h ^ 2 / 2) ≤ 3 + ε + 2 * h ^ 2 := by
    nlinarith [sq_nonneg h]
  have hlin : 11 / 8 * h ^ 2 ≤ ε := by linarith
  linarith

/-- If `√ε ≤ h ≤ 1 / 3` and `|r 1 - b 1| < h`, then every vertex `v` on any `r`-`b` walk in
`H ≤ bipartitePointGraph R B` of weight at most `(3 + ε) * dist r b` lies within vertical
distance `< 3 * h` of either `r` or `b`. -/
theorem walk_vert_y_dist_lt_three_mul
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hRB : IsUnitSquareOppositeSides R B)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} (hH : H ≤ bipartitePointGraph R B)
    {ε h : ℝ} (hε0 : 0 < ε) (hεh : Real.sqrt ε ≤ h) (hh : h ≤ 1 / 3)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ R) (hb : b ∈ B) (hry : |r 1 - b 1| < h)
    (p : H.Walk r b) (hp : walkWeight dist p ≤ (3 + ε) * dist r b)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ p.support) :
    min |v 1 - r 1| |v 1 - b 1| < 3 * h := by
  have hh0 : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr hε0) hεh
  have hε_lt : ε < 5 / Real.sqrt 2 - 3 := by
    have hε_le : ε ≤ 1 / 9 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ε) (le_trans hεh hh) 2
      rw [Real.sq_sqrt hε0.le] at hsq
      linarith
    have hlt : (28 : ℝ) * Real.sqrt 2 < 45 := by
      have hsq : ((28 : ℝ) * Real.sqrt 2) ^ 2 < (45 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : (28 : ℝ) / 9 < 5 / Real.sqrt 2 := (lt_div_iff₀ hsqrt2).mpr (by linarith)
    linarith
  have hlen := bipartite_walk_length_one_or_three hRB hH hε0.le hε_lt hr hb p hp
  have hdist_rb : dist r b ≤ Real.sqrt (1 + h ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_of_oppositeSides hRB hr hb]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (r 1 - b 1) ^ 2 ≤ h ^ 2 := by
      have h1 := sq_le_sq' (abs_lt.mp hry).1.le (abs_lt.mp hry).2.le
      linarith
    linarith
  have hmin_r : min |r 1 - r 1| |r 1 - b 1| < 3 * h := by
    have h0 : |r 1 - r 1| = 0 := by simp
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmin_b : min |b 1 - r 1| |b 1 - b 1| < 3 * h := by
    have h0 : |b 1 - b 1| = 0 := by simp
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  revert hp hv hlen
  match p with
  | .nil =>
    intro _ _ hlen
    simp only [SimpleGraph.Walk.length_nil] at hlen
    omega
  | .cons _ .nil =>
    intro _ hv _
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption
  | .cons _ (.cons _ .nil) =>
    intro _ _ hlen
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    omega
  | .cons (v := b') h₁ (.cons (v := r') h₂ (.cons h₃ .nil)) =>
    intro hp hv _
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    have hdisj := disjoint_of_isUnitSquareOppositeSides hRB
    have hb' : b' ∈ B := by
      rcases ((bipartitePointGraph_adj R B r b').mp (hH h₁)).2 with ⟨_, hb'⟩ | ⟨hrB, _⟩
      · exact hb'
      · exact absurd hr (Finset.disjoint_right.mp hdisj hrB)
    have hr' : r' ∈ R := by
      rcases ((bipartitePointGraph_adj R B r' b).mp (hH h₃)).2 with ⟨hr', _⟩ | ⟨_, hbR⟩
      · exact hr'
      · exact absurd hbR (Finset.disjoint_right.mp hdisj hb)
    have hw : walkWeight dist (.cons h₁ (.cons h₂ (.cons h₃ .nil))) =
        dist r b' + dist b' r' + dist r' b := by
      simp [walkWeight_cons, walkWeight_nil, add_assoc]
    have hd1 : 1 ≤ dist r b' := one_le_dist_of_oppositeSides hRB hr hb'
    have hd2 : 1 ≤ dist b' r' := one_le_dist_of_bipartite_adj hRB hH h₂
    have hd3 : 1 ≤ dist r' b := one_le_dist_of_oppositeSides hRB hr' hb
    have h3e : 0 ≤ 3 + ε := by linarith
    have hub_rb : (3 + ε) * dist r b ≤ (3 + ε) * Real.sqrt (1 + h ^ 2) :=
      mul_le_mul_of_nonneg_left hdist_rb h3e
    rcases hv with rfl | hvb' | hvr' | rfl
    · exact hmin_r
    · refine lt_of_le_of_lt (min_le_left _ _) ?_
      rw [hvb']
      by_contra hnot
      push Not at hnot
      have hdist_rb' : dist r b' = Real.sqrt (1 + |b' 1 - r 1| ^ 2) := by
        rw [← Real.sqrt_sq dist_nonneg, dist_sq_of_oppositeSides hRB hr hb', sq_abs]
        congr 2
        ring
      have hineq : Real.sqrt (1 + |b' 1 - r 1| ^ 2) + 2 ≤ (3 + ε) * Real.sqrt (1 + h ^ 2) := by
        linarith
      exact walk_y_bound_contradiction hε0 hεh hh hnot hineq
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [hvr']
      by_contra hnot
      push Not at hnot
      have hdist_r'b : dist r' b = Real.sqrt (1 + |r' 1 - b 1| ^ 2) := by
        rw [← Real.sqrt_sq dist_nonneg, dist_sq_of_oppositeSides hRB hr' hb, sq_abs]
      have hineq : Real.sqrt (1 + |r' 1 - b 1| ^ 2) + 2 ≤ (3 + ε) * Real.sqrt (1 + h ^ 2) := by
        linarith
      exact walk_y_bound_contradiction hε0 hεh hh hnot hineq
    · exact hmin_b
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    intro _ _ hlen
    simp only [SimpleGraph.Walk.length_cons] at hlen
    omega

end PathStructure

section BasicConstruction

/-- Number of points per side `⌊1 / (3 √ε)⌋` in the basic lower bound construction. -/
@[expose]
noncomputable def lbCount (ε : ℝ) : ℕ :=
  Nat.floor (1 / (3 * Real.sqrt ε))

/-- Midpoint-spaced grid points on the left side `{0} × [0, 1]`. -/
@[expose]
noncomputable def lbBasicRed (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range (lbCount ε)).image fun p : ℕ => mkR2 0 (((p : ℝ) + 1 / 2) / (lbCount ε : ℝ))

/-- Midpoint-spaced grid points on the right side `{1} × [0, 1]`. -/
@[expose]
noncomputable def lbBasicBlue (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range (lbCount ε)).image fun p : ℕ => mkR2 1 (((p : ℝ) + 1 / 2) / (lbCount ε : ℝ))

/-- Positivity of `lbCount ε` for `0 < ε < 1 / 9`. -/
theorem lbCount_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9) : 0 < lbCount ε := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsqrt_lt : Real.sqrt ε < 1 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h1 : 1 < 1 / (3 * Real.sqrt ε) := (one_lt_div (by positivity)).mpr (by linarith)
  exact Nat.floor_pos.mpr h1.le

/-- Upper bound `(lbCount ε : ℝ) ≤ 1 / (3 √ε)`. -/
theorem lbCount_le_inv (ε : ℝ) : (lbCount ε : ℝ) ≤ 1 / (3 * Real.sqrt ε) :=
  Nat.floor_le (by positivity)

/-- Lower bound `1 / (3 √ε) < lbCount ε + 1`. -/
theorem inv_lt_lbCount_add_one (ε : ℝ) :
    1 / (3 * Real.sqrt ε) < (lbCount ε : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private noncomputable def lbSide (x : ℝ) (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image fun p : ℕ => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))

private theorem lbSide_coords {x : ℝ} {m : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ lbSide x m) : q 0 = x ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.mem_range] at hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp_le : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hp
  refine ⟨mkR2_apply_zero _ _, ?_, ?_⟩
  · rw [mkR2_apply_one]
    positivity
  · rw [mkR2_apply_one, div_le_one hm_pos]
    linarith

private theorem lbSide_map_inj (x : ℝ) {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (fun p : ℕ => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  intro p₁ p₂ h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
  simp only [mkR2_apply_one] at h1
  have h2 : (p₁ : ℝ) = (p₂ : ℝ) := by
    field_simp at h1
    linarith
  exact Nat.cast_injective h2

private theorem card_lbSide (x : ℝ) (m : ℕ) : (lbSide x m).card = m := by
  by_cases hm : m = 0
  · subst hm
    simp [lbSide]
  rw [lbSide, Finset.card_image_of_injective _ (lbSide_map_inj x hm), Finset.card_range]

/-- `lbBasicRed ε` and `lbBasicBlue ε` lie on opposite sides of `[0, 1] ^ 2`. -/
theorem lbBasic_oppositeSides (ε : ℝ) :
    IsUnitSquareOppositeSides (lbBasicRed ε) (lbBasicBlue ε) :=
  ⟨fun _ hr => lbSide_coords hr, fun _ hb => lbSide_coords hb⟩

/-- Exact cardinality of `lbBasicRed ε`. -/
theorem card_lbBasicRed (ε : ℝ) : (lbBasicRed ε).card = lbCount ε :=
  card_lbSide 0 (lbCount ε)

/-- Exact cardinality of `lbBasicBlue ε`. -/
theorem card_lbBasicBlue (ε : ℝ) : (lbBasicBlue ε).card = lbCount ε :=
  card_lbSide 1 (lbCount ε)

/-- Total number of points in `lbBasicRed ε ∪ lbBasicBlue ε`. -/
theorem card_lbBasic_union (ε : ℝ) :
    (lbBasicRed ε ∪ lbBasicBlue ε).card = 2 * lbCount ε := by
  rw [Finset.card_union_of_disjoint
      (disjoint_of_isUnitSquareOppositeSides (lbBasic_oppositeSides ε)),
    card_lbBasicRed, card_lbBasicBlue]
  ring

/-- Horizontal matching correspondence between `lbBasicRed ε` and `lbBasicBlue ε`. -/
theorem lbBasic_matching_y (ε : ℝ) :
    (∀ r ∈ lbBasicRed ε, mkR2 1 (r 1) ∈ lbBasicBlue ε) ∧
      (∀ b ∈ lbBasicBlue ε, mkR2 0 (b 1) ∈ lbBasicRed ε) := by
  constructor
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨p, hp, by simp⟩
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨p, hp, by simp⟩

private theorem card_lbSide_Ico_ge (x : ℝ) (m : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((m : ℝ) * (b - a)) ≤
      ((lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 < b).card := by
  by_cases hm : m = 0
  · subst hm
    simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let k : ℕ := Nat.floor ((m : ℝ) * (b - a))
  let p₀ : ℕ := Nat.ceil ((m : ℝ) * a - 1 / 2)
  have hp₀_ge : (m : ℝ) * a - 1 / 2 ≤ (p₀ : ℝ) := Nat.le_ceil _
  have hp₀_lt : (p₀ : ℝ) < (m : ℝ) * a + 1 / 2 := by
    by_cases hma : (m : ℝ) * a - 1 / 2 ≤ 0
    · have hp₀0 : p₀ = 0 := Nat.ceil_eq_zero.mpr hma
      rw [hp₀0]
      have hma0 : 0 ≤ (m : ℝ) * a := mul_nonneg hm_pos.le ha
      linarith
    · push Not at hma
      have hceil : (p₀ : ℝ) < (m : ℝ) * a - 1 / 2 + 1 := Nat.ceil_lt_add_one hma.le
      linarith
  have hk_le : (k : ℝ) ≤ (m : ℝ) * (b - a) :=
    Nat.floor_le (mul_nonneg hm_pos.le (sub_nonneg.mpr hab))
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun p => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))
  have hg_inj : Function.Injective (fun j : ℕ => f (p₀ + j)) :=
    (lbSide_map_inj x hm).comp (fun _ _ h => add_left_cancel h)
  have hsub : (Finset.range k).image (fun j => f (p₀ + j)) ⊆
      (lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 < b := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range] at hj
    have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
    have hlo : (m : ℝ) * a ≤ ((p₀ + j : ℕ) : ℝ) + 1 / 2 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hhi : ((p₀ + j : ℕ) : ℝ) + 1 / 2 < (m : ℝ) * b := by
      push_cast
      linarith
    have hlt_m : p₀ + j < m := by
      have hmb : (m : ℝ) * b ≤ (m : ℝ) := mul_le_of_le_one_right hm_pos.le hb
      have hlt_real : ((p₀ + j : ℕ) : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast hlt_real
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨p₀ + j, Finset.mem_range.mpr hlt_m, rfl⟩, ?_⟩
    simp only [f, mkR2_apply_one, le_div_iff₀ hm_pos, div_lt_iff₀ hm_pos]
    exact ⟨by linarith, by linarith⟩
  calc k = (Finset.range k).card := (Finset.card_range k).symm
    _ = ((Finset.range k).image (fun j => f (p₀ + j))).card :=
        (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ ((lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 < b).card := Finset.card_le_card hsub

private theorem card_lbSide_Icc_ge (x : ℝ) (m : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((m : ℝ) * (b - a)) ≤
      ((lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card := by
  refine le_trans (card_lbSide_Ico_ge x m ha hab hb) (Finset.card_le_card ?_)
  intro r hr
  rw [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.1, hr.2.2.le⟩

private theorem card_lbSide_Icc_le (x : ℝ) (m : ℕ) (a b : ℝ) :
    ((lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card ≤
      Nat.floor ((m : ℝ) * (b - a)) + 1 := by
  by_cases hm : m = 0
  · subst hm
    simp [lbSide]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let p₀ : ℕ := Nat.ceil ((m : ℝ) * a - 1 / 2)
  have hp₀_ge : (m : ℝ) * a - 1 / 2 ≤ (p₀ : ℝ) := Nat.le_ceil _
  let k : ℕ := Nat.floor ((m : ℝ) * (b - a))
  have hk_lt : (m : ℝ) * (b - a) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun p => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))
  have hsub : (lbSide x m).filter (fun r => a ≤ r 1 ∧ r 1 ≤ b) ⊆
      (Finset.range (k + 1)).image (fun j => f (p₀ + j)) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hr_mem, hra, hrb⟩ := hr
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr_mem
    simp only [mkR2_apply_one, le_div_iff₀ hm_pos, div_le_iff₀ hm_pos] at hra hrb
    have hp₀_le_p : p₀ ≤ p := Nat.ceil_le.mpr (by linarith)
    have hdiff_lt : ((p - p₀ : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp₀_le_p]
      push_cast
      linarith
    have hdiff_lt_nat : p - p₀ < k + 1 := Nat.cast_lt.mp hdiff_lt
    refine Finset.mem_image.mpr ⟨p - p₀, Finset.mem_range.mpr hdiff_lt_nat, ?_⟩
    change f (p₀ + (p - p₀)) = mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))
    rw [Nat.add_sub_of_le hp₀_le_p]
  calc ((lbSide x m).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card
      ≤ ((Finset.range (k + 1)).image (fun j => f (p₀ + j))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range (k + 1)

/-- Sharp lower density bound for `lbBasicRed ε` on half-open horizontal strips
`[0, 1] × [a, b)`. -/
theorem card_lbBasicRed_Ico_ge (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((lbCount ε : ℝ) * (b - a)) ≤
      ((lbBasicRed ε).filter fun r => a ≤ r 1 ∧ r 1 < b).card :=
  card_lbSide_Ico_ge 0 (lbCount ε) ha hab hb

/-- Sharp lower density bound for `lbBasicRed ε` on closed horizontal strips `[0, 1] × [a, b]`. -/
theorem card_lbBasicRed_Icc_ge (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((lbCount ε : ℝ) * (b - a)) ≤
      ((lbBasicRed ε).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card :=
  card_lbSide_Icc_ge 0 (lbCount ε) ha hab hb

/-- Sharp upper density bound for `lbBasicRed ε` on closed horizontal strips `[0, 1] × [a, b]`. -/
theorem card_lbBasicRed_Icc_le (ε a b : ℝ) :
    ((lbBasicRed ε).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card ≤
      Nat.floor ((lbCount ε : ℝ) * (b - a)) + 1 :=
  card_lbSide_Icc_le 0 (lbCount ε) a b

/-- Sharp lower density bound for `lbBasicBlue ε` on half-open horizontal strips
`[0, 1] × [a, b)`. -/
theorem card_lbBasicBlue_Ico_ge (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((lbCount ε : ℝ) * (b - a)) ≤
      ((lbBasicBlue ε).filter fun r => a ≤ r 1 ∧ r 1 < b).card :=
  card_lbSide_Ico_ge 1 (lbCount ε) ha hab hb

/-- Sharp lower density bound for `lbBasicBlue ε` on closed horizontal strips `[0, 1] × [a, b]`. -/
theorem card_lbBasicBlue_Icc_ge (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Nat.floor ((lbCount ε : ℝ) * (b - a)) ≤
      ((lbBasicBlue ε).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card :=
  card_lbSide_Icc_ge 1 (lbCount ε) ha hab hb

/-- Sharp upper density bound for `lbBasicBlue ε` on closed horizontal strips `[0, 1] × [a, b]`. -/
theorem card_lbBasicBlue_Icc_le (ε a b : ℝ) :
    ((lbBasicBlue ε).filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card ≤
      Nat.floor ((lbCount ε : ℝ) * (b - a)) + 1 :=
  card_lbSide_Icc_le 1 (lbCount ε) a b

/-- Counterexample showing that the literal exact equality in Observation `obs:height` fails for
`ε = 1 / 100`: no 3-point set `R ⊆ {0} × [0, 1]` has `⌊(b - a) / (3 √(1 / 100))⌋` points in
every closed horizontal strip `[0, 1] × [a, b]`. -/
theorem literal_obs_height_counterexample :
    ¬ ∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
      R.card = 3 ∧ (∀ r ∈ R, r 0 = 0 ∧ 0 ≤ r 1 ∧ r 1 ≤ 1) ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
          (R.filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card =
            Nat.floor ((b - a) / (3 * Real.sqrt (1 / 100))) := by
  classical
  rintro ⟨R, hcard, hR, hobs⟩
  have hdenom : 3 * Real.sqrt (1 / 100) = 3 / 10 := by
    have hsq : (1 / 10 : ℝ) ^ 2 = 1 / 100 := by norm_num
    rw [← hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcard_one : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → b - a = 3 / 10 →
      (R.filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card = 1 := by
    intro a b ha hb hlen
    have h1 := hobs a b ha (by linarith) hb
    rw [hdenom, hlen, div_self (by norm_num), Nat.floor_one] at h1
    exact h1
  have hc1 : (R.filter fun r => 0 ≤ r 1 ∧ r 1 ≤ 3 / 10).card = 1 :=
    hcard_one 0 (3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have hc3 : (R.filter fun r => 7 / 10 ≤ r 1 ∧ r 1 ≤ 1).card = 1 :=
    hcard_one (7 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r₁, hr₁_mem⟩ := Finset.card_pos.mp (hc1 ▸ Nat.one_pos)
  rw [Finset.mem_filter] at hr₁_mem
  obtain ⟨hr₁, _, hr₁_hi⟩ := hr₁_mem
  obtain ⟨r₃, hr₃_mem⟩ := Finset.card_pos.mp (hc3 ▸ Nat.one_pos)
  rw [Finset.mem_filter] at hr₃_mem
  obtain ⟨hr₃, hr₃_lo, _⟩ := hr₃_mem
  have hr₂_ex : ∃ r₂ ∈ R, 3 / 10 < r₂ 1 ∧ r₂ 1 < 7 / 10 := by
    by_contra hnone
    push Not at hnone
    have hsub : R ⊆ (R.filter fun r => 0 ≤ r 1 ∧ r 1 ≤ 3 / 10) ∪
        (R.filter fun r => 7 / 10 ≤ r 1 ∧ r 1 ≤ 1) := by
      intro r hr
      have hr01 := (hR r hr).2
      rcases le_or_gt (r 1) (3 / 10) with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hr01.1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hnone r hr hgt, hr01.2⟩)
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le
      (R.filter fun r => 0 ≤ r 1 ∧ r 1 ≤ 3 / 10)
      (R.filter fun r => 7 / 10 ≤ r 1 ∧ r 1 ≤ 1)
    omega
  obtain ⟨r₂, hr₂, hr₂_lo, hr₂_hi⟩ := hr₂_ex
  have hne12 : r₁ ≠ r₂ :=
    fun h => by linarith [congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h]
  have hne13 : r₁ ≠ r₃ :=
    fun h => by linarith [congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h]
  have hne23 : r₂ ≠ r₃ :=
    fun h => by linarith [congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h]
  have hR_eq : ({r₁, r₂, r₃} : Finset (EuclideanSpace ℝ (Fin 2))) = R := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hne23]
      · simp [hne12, hne13]
  by_cases hgap : r₂ 1 ≤ r₁ 1 + 3 / 10
  · have hr₁_y := (hR r₁ hr₁).2.1
    have hpair : (R.filter fun r => r₁ 1 ≤ r 1 ∧ r 1 ≤ r₁ 1 + 3 / 10).card = 1 :=
      hcard_one (r₁ 1) (r₁ 1 + 3 / 10) hr₁_y (by linarith) (by ring)
    have hsub : ({r₁, r₂} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        R.filter fun r => r₁ 1 ≤ r 1 ∧ r 1 ≤ r₁ 1 + 3 / 10 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Finset.mem_filter]
      rcases hr with rfl | rfl
      · exact ⟨hr₁, le_rfl, by linarith⟩
      · exact ⟨hr₂, by linarith, hgap⟩
    have h2 : 2 ≤ (R.filter fun r => r₁ 1 ≤ r 1 ∧ r 1 ≤ r₁ 1 + 3 / 10).card := by
      calc 2 = ({r₁, r₂} : Finset (EuclideanSpace ℝ (Fin 2))).card := by
            rw [Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · push Not at hgap
    let a : ℝ := (r₁ 1 + r₂ 1 - 3 / 10) / 2
    let b : ℝ := (r₁ 1 + r₂ 1 + 3 / 10) / 2
    have hr₁_y := (hR r₁ hr₁).2.1
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    have hba : b - a = 3 / 10 := by dsimp [a, b]; ring
    have hmid : (R.filter fun r => a ≤ r 1 ∧ r 1 ≤ b).card = 1 :=
      hcard_one a b ha0 hb1 hba
    have hempty : R.filter (fun r => a ≤ r 1 ∧ r 1 ≤ b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [Finset.mem_filter] at hr
      have hr' := hr.1
      rw [← hR_eq] at hr'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl | rfl
      · dsimp [a] at hr; linarith
      · dsimp [b] at hr; linarith
      · dsimp [b] at hr; linarith
    rw [hempty, Finset.card_empty] at hmid
    omega

end BasicConstruction

end Papers.arxiv_2607_10062

end
