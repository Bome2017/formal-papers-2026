module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.DataStructure.CountMin.LinearHash
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_20394.Defs
import CslibFrontier.DataStructure.CountMin.Probability
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Count-Min Range Sketches and Three-Moment Estimation

Unconditional Lean 4 formalization of the dyadic-interval Count-Min sketch for range queries
(Cormode–Muthukrishnan 2005; Theorem `thm:cms-range` in `arXiv:2604.20394`, Section 2.1) and
the simultaneous three-moment range estimator (Lemma `lem:cms-moments-independent`).

Built directly on `Cslib.DataStructure.CountMin` (`Basic`, `Probability`, `LinearHash`) and
`Cslib.Streaming` (`Algorithm`, `Randomized`, `SpaceLE`, `Solves`) under standard Lean axioms.

## Main definitions

* `dyadicPrefix`, `dyadicSuffix`, `dyadicDecomp`: decomposition of any half-open interval
  `[l, r) ⊆ [0, 2^b)` into at most `2 (b + 1)` disjoint dyadic intervals.
* `dyadicCountMin`, `dyadicCountMinRandom`: one-pass randomized dyadic Count-Min range sketch.
* `threeMomentSketch`, `threeMomentSketchRandom`: three parallel dyadic Count-Min sketches
  tracking `(x_i, 1)`, `(x_i, y_i)`, and `(x_i, y_i²)` simultaneously.

## Main results

* `dyadicDecomp_length_le`, `dyadicDecomp_bounds`, `dyadicDecomp_indicator_sum`: exactness
  and `O(log N)` size of the dyadic interval cover.
* `dyadicCountMin_solves`, `dyadicCountMin_spaceLE`, `dyadicCountMin_updateOps`:
  Theorem `thm:cms-range` (simultaneous accuracy for all intervals, `Õ(k)` space, `Õ(1)` update
  work per item).
* `threeMomentSketch_solves`, `threeMomentSketch_spaceLE`:
  Lemma `lem:cms-moments-independent`.
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib Cslib.Streaming Cslib.DataStructure Cslib.Probability Finset

/-! ### General `SpaceLE` helper via injective encoding into a finite type -/

/-- If a deterministic streaming algorithm's reachable states map injectively into a finite type
of cardinality at most `2 ^ b`, then the algorithm uses at most `b` bits of memory. -/
theorem spaceLE_of_injOn_fintype {σ α β ι : Type*} [Fintype ι] {A : Algorithm σ α β} {m b : ℕ}
    (φ : σ → ι) (hφ : Set.InjOn φ (A.reachable m)) (hcard : Fintype.card ι ≤ 2 ^ b) :
    A.SpaceLE m b := by
  have hle : Fintype.card ι ≤ Fintype.card (BitString b) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨e ∘ φ, fun q hq q' hq' heq ↦ hφ hq hq' (e.injective heq)⟩

/-! ### Dyadic Interval Decomposition on `[0, 2^b)` -/

/-- Decompose the prefix `[0, min r (2^b))` into disjoint dyadic blocks `(ℓ, u)` representing
`[u * 2^ℓ, (u + 1) * 2^ℓ)`. -/
def dyadicPrefix : ℕ → ℕ → List (ℕ × ℕ)
  | 0, r => if r = 0 then [] else [(0, 0)]
  | b + 1, r =>
    if r = 0 then []
    else if 2 ^ (b + 1) ≤ r then [(b + 1, 0)]
    else if r ≤ 2 ^ b then dyadicPrefix b r
    else (b, 0) :: (dyadicPrefix b (r - 2 ^ b)).map fun p ↦ (p.1, p.2 + 2 ^ (b - p.1))

/-- Decompose the suffix `[l, 2^b)` into disjoint dyadic blocks `(ℓ, u)`. -/
def dyadicSuffix : ℕ → ℕ → List (ℕ × ℕ)
  | 0, l => if l = 0 then [(0, 0)] else []
  | b + 1, l =>
    if 2 ^ (b + 1) ≤ l then []
    else if l = 0 then [(b + 1, 0)]
    else if 2 ^ b ≤ l then
      (dyadicSuffix b (l - 2 ^ b)).map fun p ↦ (p.1, p.2 + 2 ^ (b - p.1))
    else dyadicSuffix b l ++ [(b, 1)]

/-- Decompose any half-open interval `[l, r) ⊆ [0, 2^b)` into at most `2 (b + 1)` disjoint
dyadic blocks `(ℓ, u)`. -/
def dyadicDecomp : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, l, r => if l = 0 ∧ 1 ≤ r then [(0, 0)] else []
  | b + 1, l, r =>
    if r ≤ l then []
    else if l = 0 ∧ 2 ^ (b + 1) ≤ r then [(b + 1, 0)]
    else if r ≤ 2 ^ b then dyadicDecomp b l r
    else if 2 ^ b ≤ l then
      (dyadicDecomp b (l - 2 ^ b) (r - 2 ^ b)).map fun p ↦ (p.1, p.2 + 2 ^ (b - p.1))
    else
      dyadicSuffix b l ++
        (dyadicPrefix b (r - 2 ^ b)).map fun p ↦ (p.1, p.2 + 2 ^ (b - p.1))

/-- `dyadicPrefix b r` has length at most `b + 1`. -/
theorem dyadicPrefix_length_le : ∀ b r : ℕ, (dyadicPrefix b r).length ≤ b + 1
  | 0, r => by
    unfold dyadicPrefix
    split_ifs <;> simp
  | b + 1, r => by
    unfold dyadicPrefix
    split_ifs with h1 h2 h3
    · simp
    · simp
    · exact (dyadicPrefix_length_le b r).trans (Nat.le_succ _)
    · simp only [List.length_cons, List.length_map]
      exact Nat.succ_le_succ (dyadicPrefix_length_le b (r - 2 ^ b))

/-- `dyadicSuffix b l` has length at most `b + 1`. -/
theorem dyadicSuffix_length_le : ∀ b l : ℕ, (dyadicSuffix b l).length ≤ b + 1
  | 0, l => by
    unfold dyadicSuffix
    split_ifs <;> simp
  | b + 1, l => by
    unfold dyadicSuffix
    split_ifs with h1 h2 h3
    · simp
    · simp
    · simp only [List.length_map]
      exact (dyadicSuffix_length_le b (l - 2 ^ b)).trans (Nat.le_succ _)
    · simp only [List.length_append, List.length_singleton]
      exact Nat.succ_le_succ (dyadicSuffix_length_le b l)

/-- `dyadicDecomp b l r` uses at most `2 * (b + 1)` dyadic intervals. -/
theorem dyadicDecomp_length_le : ∀ b l r : ℕ, (dyadicDecomp b l r).length ≤ 2 * (b + 1)
  | 0, l, r => by
    unfold dyadicDecomp
    split_ifs <;> simp
  | b + 1, l, r => by
    unfold dyadicDecomp
    split_ifs with h1 h2 h3 h4
    · simp
    · simp only [List.length_singleton]; omega
    · exact (dyadicDecomp_length_le b l r).trans (by omega)
    · simp only [List.length_map]
      exact (dyadicDecomp_length_le b (l - 2 ^ b) (r - 2 ^ b)).trans (by omega)
    · simp only [List.length_append, List.length_map]
      have hs := dyadicSuffix_length_le b l
      have hp := dyadicPrefix_length_le b (r - 2 ^ b)
      omega

/-- Every block `(ℓ, u)` in `dyadicPrefix b r` satisfies `ℓ ≤ b` and `u < 2 ^ (b - ℓ)`. -/
theorem dyadicPrefix_bounds : ∀ b r : ℕ, ∀ p ∈ dyadicPrefix b r,
    p.1 ≤ b ∧ p.2 < 2 ^ (b - p.1)
  | 0, r, p, hp => by
    unfold dyadicPrefix at hp
    split_ifs at hp <;> simp_all
  | b + 1, r, p, hp => by
    unfold dyadicPrefix at hp
    split_ifs at hp with h1 h2 h3
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp
    · obtain ⟨hℓ, hu⟩ := dyadicPrefix_bounds b r p hp
      refine ⟨hℓ.trans (Nat.le_succ _), hu.trans_le ?_⟩
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · simp
      · obtain ⟨hℓ, hu⟩ := dyadicPrefix_bounds b (r - 2 ^ b) q hq
        refine ⟨hℓ.trans (Nat.le_succ _), ?_⟩
        have hsub : b + 1 - q.1 = (b - q.1) + 1 := by omega
        rw [hsub, pow_succ]
        omega

/-- Every block `(ℓ, u)` in `dyadicSuffix b l` satisfies `ℓ ≤ b` and `u < 2 ^ (b - ℓ)`. -/
theorem dyadicSuffix_bounds : ∀ b l : ℕ, ∀ p ∈ dyadicSuffix b l,
    p.1 ≤ b ∧ p.2 < 2 ^ (b - p.1)
  | 0, l, p, hp => by
    unfold dyadicSuffix at hp
    split_ifs at hp <;> simp_all
  | b + 1, l, p, hp => by
    unfold dyadicSuffix at hp
    split_ifs at hp with h1 h2 h3
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp
    · simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      obtain ⟨hℓ, hu⟩ := dyadicSuffix_bounds b (l - 2 ^ b) q hq
      refine ⟨hℓ.trans (Nat.le_succ _), ?_⟩
      have hsub : b + 1 - q.1 = (b - q.1) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hq | rfl
      · obtain ⟨hℓ, hu⟩ := dyadicSuffix_bounds b l p hq
        refine ⟨hℓ.trans (Nat.le_succ _), hu.trans_le ?_⟩
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · simp

/-- Every block `(ℓ, u)` in `dyadicDecomp b l r` satisfies `ℓ ≤ b` and `u < 2 ^ (b - ℓ)`. -/
theorem dyadicDecomp_bounds : ∀ b l r : ℕ, ∀ p ∈ dyadicDecomp b l r,
    p.1 ≤ b ∧ p.2 < 2 ^ (b - p.1)
  | 0, l, r, p, hp => by
    unfold dyadicDecomp at hp
    split_ifs at hp <;> simp_all
  | b + 1, l, r, p, hp => by
    unfold dyadicDecomp at hp
    split_ifs at hp with h1 h2 h3 h4
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp
    · obtain ⟨hℓ, hu⟩ := dyadicDecomp_bounds b l r p hp
      refine ⟨hℓ.trans (Nat.le_succ _), hu.trans_le ?_⟩
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      obtain ⟨hℓ, hu⟩ := dyadicDecomp_bounds b (l - 2 ^ b) (r - 2 ^ b) q hq
      refine ⟨hℓ.trans (Nat.le_succ _), ?_⟩
      have hsub : b + 1 - q.1 = (b - q.1) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    · simp only [List.mem_append, List.mem_map] at hp
      rcases hp with hq | ⟨q, hq, rfl⟩
      · obtain ⟨hℓ, hu⟩ := dyadicSuffix_bounds b l p hq
        refine ⟨hℓ.trans (Nat.le_succ _), hu.trans_le ?_⟩
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · obtain ⟨hℓ, hu⟩ := dyadicPrefix_bounds b (r - 2 ^ b) q hq
        refine ⟨hℓ.trans (Nat.le_succ _), ?_⟩
        have hsub : b + 1 - q.1 = (b - q.1) + 1 := by omega
        rw [hsub, pow_succ]
        omega

/-- Arithmetic helper: shifting a dyadic block by `2 ^ b` corresponds to subtracting `2 ^ b` from
`x` when `2 ^ b ≤ x`, and yields no hit when `x < 2 ^ b`. -/
private theorem div_pow_eq_add_pow_iff {b ℓ u x : ℕ} (hℓ : ℓ ≤ b) :
    x / 2 ^ ℓ = u + 2 ^ (b - ℓ) ↔ 2 ^ b ≤ x ∧ (x - 2 ^ b) / 2 ^ ℓ = u := by
  have hpow : 2 ^ b = 2 ^ (b - ℓ) * 2 ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓ]
  have hpos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  constructor
  · intro h
    have hx : (u + 2 ^ (b - ℓ)) * 2 ^ ℓ ≤ x := by
      rw [← h]
      exact Nat.div_mul_le_self x (2 ^ ℓ)
    have hge : 2 ^ b ≤ x := by
      rw [hpow]
      have : 2 ^ (b - ℓ) * 2 ^ ℓ ≤ (u + 2 ^ (b - ℓ)) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      exact this.trans hx
    refine ⟨hge, ?_⟩
    have hsplit : x = (x - 2 ^ b) + 2 ^ (b - ℓ) * 2 ^ ℓ := by
      rw [← hpow]
      exact (Nat.sub_add_cancel hge).symm
    have hdiv : x / 2 ^ ℓ = (x - 2 ^ b) / 2 ^ ℓ + 2 ^ (b - ℓ) := by
      conv_lhs => rw [hsplit]
      exact Nat.add_mul_div_right _ _ hpos
    omega
  · rintro ⟨hge, hsub⟩
    have hsplit : x = (x - 2 ^ b) + 2 ^ (b - ℓ) * 2 ^ ℓ := by
      rw [← hpow]
      exact (Nat.sub_add_cancel hge).symm
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_right _ _ hpos, hsub]

/-- Helper: indicator sum of a right-shifted block list. -/
private theorem indicator_sum_shift {b x : ℕ} (L : List (ℕ × ℕ))
    (hL : ∀ p ∈ L, p.1 ≤ b) :
    ((L.map fun p ↦ (p.1, p.2 + 2 ^ (b - p.1))).map
      fun p ↦ if x / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum =
    if 2 ^ b ≤ x then
      (L.map fun p ↦ if (x - 2 ^ b) / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum
    else 0 := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    have hq : q.1 ≤ b := hL q List.mem_cons_self
    have hqs := ih fun p hp ↦ hL p (List.mem_cons_of_mem q hp)
    simp only [List.map_cons, List.sum_cons, hqs]
    by_cases hx : 2 ^ b ≤ x
    · simp only [ite_eq_left hx]
      have hiff : x / 2 ^ q.1 = q.2 + 2 ^ (b - q.1) ↔ (x - 2 ^ b) / 2 ^ q.1 = q.2 := by
        rw [div_pow_eq_add_pow_iff hq]
        exact ⟨And.right, fun h ↦ ⟨hx, h⟩⟩
      by_cases h1 : (x - 2 ^ b) / 2 ^ q.1 = q.2
      · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h)), ite_eq_right h1]
    · simp only [ite_eq_right hx]
      have hne : x / 2 ^ q.1 ≠ q.2 + 2 ^ (b - q.1) := by
        intro h
        exact hx ((div_pow_eq_add_pow_iff hq).mp h).1
      rw [ite_eq_right hne]

/-- Helper: indicator sum of an unshifted block list bounded by `2^b` vanishes when `2^b ≤ x`. -/
private theorem indicator_sum_zero_of_ge {b x : ℕ} (L : List (ℕ × ℕ))
    (hL : ∀ p ∈ L, p.1 ≤ b ∧ p.2 < 2 ^ (b - p.1)) (hx : 2 ^ b ≤ x) :
    (L.map fun p ↦ if x / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum = 0 := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hℓ, hu⟩ := hL q List.mem_cons_self
    have hqs := ih fun p hp ↦ hL p (List.mem_cons_of_mem q hp)
    simp only [List.map_cons, List.sum_cons, hqs, Nat.add_zero]
    have hge : 2 ^ (b - q.1) ≤ x / 2 ^ q.1 := by
      have hpow : 2 ^ (b - q.1) * 2 ^ q.1 = 2 ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hℓ]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos q.1)).mpr (hpow.le.trans hx)
    have hne : x / 2 ^ q.1 ≠ q.2 := by omega
    rw [ite_eq_right hne]

/-- Exact indicator-partition property for `dyadicPrefix`. -/
theorem dyadicPrefix_indicator_sum : ∀ b r x : ℕ, x < 2 ^ b →
    ((dyadicPrefix b r).map fun p ↦ if x / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum =
      if x < r then 1 else 0
  | 0, r, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    unfold dyadicPrefix
    by_cases hr : r = 0
    · simp [hr]
    · have hpos : 0 < r := Nat.pos_of_ne_zero hr
      simp [hr, hpos]
  | b + 1, r, x, hx => by
    unfold dyadicPrefix
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [ite_eq_right hr0]
      by_cases hfull : 2 ^ (b + 1) ≤ r
      · rw [ite_eq_left hfull]
        have hxr : x < r := lt_of_lt_of_le hx hfull
        have hdiv : x / 2 ^ (b + 1) = 0 := Nat.div_eq_of_lt hx
        simp [hdiv, hxr]
      · rw [ite_eq_right hfull]
        by_cases hle : r ≤ 2 ^ b
        · rw [ite_eq_left hle]
          by_cases hx' : x < 2 ^ b
          · exact dyadicPrefix_indicator_sum b r x hx'
          · have hge : 2 ^ b ≤ x := Nat.le_of_not_lt hx'
            rw [indicator_sum_zero_of_ge _ (dyadicPrefix_bounds b r) hge,
              ite_eq_right (by omega)]
        · rw [ite_eq_right hle]
          simp only [List.map_cons, List.sum_cons]
          rw [indicator_sum_shift _ (fun p hp ↦ (dyadicPrefix_bounds b (r - 2 ^ b) p hp).1)]
          by_cases hx' : x < 2 ^ b
          · have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt hx'
            have hxr : x < r := by omega
            rw [ite_eq_left hdiv, ite_eq_right (not_le.mpr hx'), ite_eq_left hxr]
          · have hge : 2 ^ b ≤ x := Nat.le_of_not_lt hx'
            have hdiv : x / 2 ^ b ≠ 0 := by
              have : 1 ≤ x / 2 ^ b :=
                (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).mpr (by simpa using hge)
              omega
            have hsublt : x - 2 ^ b < 2 ^ b := by
              have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
              omega
            rw [ite_eq_right hdiv, ite_eq_left hge, Nat.zero_add,
              dyadicPrefix_indicator_sum b (r - 2 ^ b) (x - 2 ^ b) hsublt]
            by_cases hxr : x < r
            · rw [ite_eq_left (by omega), ite_eq_left hxr]
            · rw [ite_eq_right (by omega), ite_eq_right hxr]

/-- Exact indicator-partition property for `dyadicSuffix`. -/
theorem dyadicSuffix_indicator_sum : ∀ b l x : ℕ, x < 2 ^ b →
    ((dyadicSuffix b l).map fun p ↦ if x / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum =
      if l ≤ x then 1 else 0
  | 0, l, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    unfold dyadicSuffix
    by_cases hl : l = 0 <;> simp [hl]
  | b + 1, l, x, hx => by
    unfold dyadicSuffix
    by_cases hgeFull : 2 ^ (b + 1) ≤ l
    · rw [ite_eq_left hgeFull]
      simp [show ¬(l ≤ x) by omega]
    · rw [ite_eq_right hgeFull]
      by_cases hl0 : l = 0
      · rw [ite_eq_left hl0]
        have hdiv : x / 2 ^ (b + 1) = 0 := Nat.div_eq_of_lt hx
        simp [hdiv, hl0]
      · rw [ite_eq_right hl0]
        by_cases hge : 2 ^ b ≤ l
        · rw [ite_eq_left hge]
          rw [indicator_sum_shift _ (fun p hp ↦ (dyadicSuffix_bounds b (l - 2 ^ b) p hp).1)]
          by_cases hxge : 2 ^ b ≤ x
          · have hsublt : x - 2 ^ b < 2 ^ b := by
              have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
              omega
            rw [ite_eq_left hxge, dyadicSuffix_indicator_sum b (l - 2 ^ b) (x - 2 ^ b) hsublt]
            by_cases hlx : l ≤ x
            · rw [ite_eq_left (by omega), ite_eq_left hlx]
            · rw [ite_eq_right (by omega), ite_eq_right hlx]
          · rw [ite_eq_right hxge, ite_eq_right (by omega)]
        · rw [ite_eq_right hge]
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hxlt : x < 2 ^ b
          · have hdiv : x / 2 ^ b ≠ 1 := by
              rw [Nat.div_eq_of_lt hxlt]; decide
            rw [dyadicSuffix_indicator_sum b l x hxlt, ite_eq_right hdiv, Nat.add_zero]
          · have hxge : 2 ^ b ≤ x := Nat.le_of_not_lt hxlt
            have hdiv : x / 2 ^ b = 1 := by
              have h1 : 1 * 2 ^ b ≤ x := by simpa using hxge
              have h2 : x < 2 * 2 ^ b := by rwa [pow_succ'] at hx
              apply Nat.le_antisymm
              · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
                  (by simpa [Nat.mul_comm] using h2))
              · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).mpr h1
            rw [indicator_sum_zero_of_ge _ (dyadicSuffix_bounds b l) hxge,
              ite_eq_left hdiv, Nat.zero_add, ite_eq_left (by omega)]

/-- Exact indicator-partition property for `dyadicDecomp` on `[0, 2^b)`. -/
theorem dyadicDecomp_indicator_sum : ∀ b l r x : ℕ, x < 2 ^ b →
    ((dyadicDecomp b l r).map fun p ↦ if x / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum =
      if l ≤ x ∧ x < r then 1 else 0
  | 0, l, r, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    unfold dyadicDecomp
    by_cases h : l = 0 ∧ 1 ≤ r
    · rw [ite_eq_left h]
      have hlr : l ≤ 0 ∧ 0 < r := by omega
      simp [hlr]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl
  | b + 1, l, r, x, hx => by
    unfold dyadicDecomp
    by_cases hrl : r ≤ l
    · rw [ite_eq_left hrl]
      simp [show ¬(l ≤ x ∧ x < r) by omega]
    · rw [ite_eq_right hrl]
      by_cases hfull : l = 0 ∧ 2 ^ (b + 1) ≤ r
      · rw [ite_eq_left hfull]
        have hdiv : x / 2 ^ (b + 1) = 0 := Nat.div_eq_of_lt hx
        have hlr : l ≤ x ∧ x < r := by omega
        simp [hdiv, hlr]
      · rw [ite_eq_right hfull]
        by_cases hrle : r ≤ 2 ^ b
        · rw [ite_eq_left hrle]
          by_cases hxlt : x < 2 ^ b
          · exact dyadicDecomp_indicator_sum b l r x hxlt
          · have hxge : 2 ^ b ≤ x := Nat.le_of_not_lt hxlt
            rw [indicator_sum_zero_of_ge _ (dyadicDecomp_bounds b l r) hxge,
              ite_eq_right (by omega)]
        · rw [ite_eq_right hrle]
          by_cases hlge : 2 ^ b ≤ l
          · rw [ite_eq_left hlge]
            rw [indicator_sum_shift _
              (fun p hp ↦ (dyadicDecomp_bounds b (l - 2 ^ b) (r - 2 ^ b) p hp).1)]
            by_cases hxge : 2 ^ b ≤ x
            · have hsublt : x - 2 ^ b < 2 ^ b := by
                have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
                omega
              rw [ite_eq_left hxge,
                dyadicDecomp_indicator_sum b (l - 2 ^ b) (r - 2 ^ b) (x - 2 ^ b) hsublt]
              by_cases hlr : l ≤ x ∧ x < r
              · rw [ite_eq_left (by omega), ite_eq_left hlr]
              · rw [ite_eq_right (by omega), ite_eq_right hlr]
            · rw [ite_eq_right hxge, ite_eq_right (by omega)]
          · rw [ite_eq_right hlge]
            simp only [List.map_append, List.sum_append]
            rw [indicator_sum_shift _ (fun p hp ↦ (dyadicPrefix_bounds b (r - 2 ^ b) p hp).1)]
            by_cases hxlt : x < 2 ^ b
            · rw [dyadicSuffix_indicator_sum b l x hxlt, ite_eq_right (not_le.mpr hxlt),
                Nat.add_zero]
              by_cases hlx : l ≤ x
              · rw [ite_eq_left hlx, ite_eq_left ⟨hlx, by omega⟩]
              · rw [ite_eq_right hlx, ite_eq_right (by omega)]
            · have hxge : 2 ^ b ≤ x := Nat.le_of_not_lt hxlt
              have hsublt : x - 2 ^ b < 2 ^ b := by
                have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
                omega
              rw [indicator_sum_zero_of_ge _ (dyadicSuffix_bounds b l) hxge,
                ite_eq_left hxge, Nat.zero_add,
                dyadicPrefix_indicator_sum b (r - 2 ^ b) (x - 2 ^ b) hsublt]
              by_cases hxr : x < r
              · rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, hxr⟩]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Dyadic Count-Min Range Sketch (`thm:cms-range`) -/

/-- Exact weighted range sum `f_R = ∑_{i : x_i ∈ [l, r)} y_i` on a natural-weighted stream. -/
def rangeWeight {N : ℕ} (s : List (Fin N × ℕ)) (l r : ℕ) : ℕ :=
  (s.map fun p ↦ if l ≤ p.1.val ∧ p.1.val < r then p.2 else 0).sum

/-- Total weight `W = ∑ y_i` of a natural-weighted stream. -/
def totalWeight {N : ℕ} (s : List (Fin N × ℕ)) : ℕ :=
  (s.map Prod.snd).sum

/-- Number of bits needed to address `N` features (`b = ⌈log₂ N⌉`). -/
def featureBits (N : ℕ) : ℕ := Nat.clog 2 N

/-- `N ≤ 2 ^ featureBits N`. -/
theorem le_two_pow_featureBits (N : ℕ) : N ≤ 2 ^ featureBits N :=
  Nat.le_pow_clog (by norm_num : 1 < 2) N

/-- Number of hash output bits per Count-Min level for error parameter `k`:
`m = ⌈log₂ (4 (b + 1) k)⌉`, giving `w = 2 ^ m ≥ 4 (b + 1) k`. -/
def dyadicWidthBits (N k : ℕ) : ℕ :=
  Nat.clog 2 (4 * (featureBits N + 1) * k)

/-- Hash seed bank for a `d`-row dyadic Count-Min sketch. -/
abbrev DyadicCMSSeed (N k d : ℕ) : Type :=
  Fin d → (Fin (dyadicWidthBits N k) → BitString (featureBits N))

/-- Memory state of a dyadic Count-Min range sketch: row seeds and one `CountMin.Table` per
dyadic level `0, …, featureBits N`. -/
abbrev DyadicCMSState (N k d : ℕ) : Type :=
  DyadicCMSSeed N k d × (Fin (featureBits N + 1) → CountMin.Table d (2 ^ dyadicWidthBits N k))

/-- Encode a dyadic block index `u < 2 ^ b` as a `BitString b`. -/
def encodeDyadicBlock (b u : ℕ) (hu : u < 2 ^ b) : BitString b :=
  (BitString.equivFin b).symm ⟨u, hu⟩

/-- Encode the level-`ℓ` dyadic block containing `x : Fin N`. -/
def encodeFeatureBlock {N : ℕ} (ℓ : Fin (featureBits N + 1)) (x : Fin N) :
    BitString (featureBits N) :=
  have hx : x.val / 2 ^ ℓ.val < 2 ^ featureBits N :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le x.isLt (Nat.le_pow_clog (by norm_num) N))
  encodeDyadicBlock (featureBits N) (x.val / 2 ^ ℓ.val) hx

/-- Stream projected to level `ℓ` of the dyadic hierarchy. -/
def levelStream {N : ℕ} (ℓ : Fin (featureBits N + 1)) (s : List (Fin N × ℕ)) :
    List (BitString (featureBits N) × ℕ) :=
  s.map fun p ↦ (encodeFeatureBlock ℓ p.1, p.2)

/-- Deterministic one-pass dyadic Count-Min range sketch for fixed seeds. -/
def dyadicCountMin (N k d : ℕ) [NeZero d] (seeds : DyadicCMSSeed N k d) :
    Algorithm (DyadicCMSState N k d) (Fin N × ℕ) (ℕ × ℕ → ℕ) where
  init := (seeds, fun _ ↦ CountMin.zero d (2 ^ dyadicWidthBits N k))
  update := fun (seeds', tables) u ↦
    (seeds', fun ℓ ↦
      CountMin.update (fun r ↦ CountMin.indexedHash (seeds' r)) (tables ℓ)
        (encodeFeatureBlock ℓ u.1, u.2))
  output := fun (seeds', tables) q ↦
    ((dyadicDecomp (featureBits N) q.1 q.2).map fun p ↦
      if hℓ : p.1 < featureBits N + 1 then
        if hu : p.2 < 2 ^ featureBits N then
          CountMin.estimate (fun r ↦ CountMin.indexedHash (seeds' r))
            (tables ⟨p.1, hℓ⟩) (encodeDyadicBlock (featureBits N) p.2 hu)
        else 0
      else 0).sum

/-- Randomized one-pass dyadic Count-Min range sketch with uniform binary-matrix seeds. -/
noncomputable def dyadicCountMinRandom (N k d : ℕ) [NeZero d] :
    Randomized (DyadicCMSState N k d) (Fin N × ℕ) (ℕ × ℕ → ℕ) :=
  (PMF.uniformOfFintype (DyadicCMSSeed N k d)).map (dyadicCountMin N k d)

/-- Number of elementary counter increments performed per stream item: `(⌈log₂ N⌉ + 1) * d`. -/
def dyadicCountMinUpdateOps (N d : ℕ) : ℕ :=
  (featureBits N + 1) * d

/-- Explicit state-after-stream invariant for `dyadicCountMin`. -/
theorem state_dyadicCountMin {N k d : ℕ} [NeZero d] (seeds : DyadicCMSSeed N k d)
    (s : List (Fin N × ℕ)) :
    (dyadicCountMin N k d seeds).state s =
      (seeds, fun ℓ ↦ CountMin.run (fun r ↦ CountMin.indexedHash (seeds r)) (levelStream ℓ s)) := by
  have hfrom : ∀ (tables : Fin (featureBits N + 1) → CountMin.Table d (2 ^ dyadicWidthBits N k))
      (t : List (Fin N × ℕ)),
      (dyadicCountMin N k d seeds).stateFrom (seeds, tables) t =
        (seeds, fun ℓ ↦
          (levelStream ℓ t).foldl (CountMin.update fun r ↦ CountMin.indexedHash (seeds r))
            (tables ℓ)) := by
    intro tables t
    induction t generalizing tables with
    | nil => simp [Algorithm.stateFrom, levelStream]
    | cons u ts ih =>
      rw [Algorithm.stateFrom_cons]
      exact ih _
  simpa only [Algorithm.state, dyadicCountMin, CountMin.run] using hfrom _ s

/-- Exactness of the dyadic block sum: summing level-`ℓ` frequencies over `dyadicDecomp` equals
`rangeWeight s l r`. -/
theorem sum_frequency_dyadicDecomp_eq_rangeWeight {N : ℕ} (s : List (Fin N × ℕ)) (l r : ℕ) :
    ((dyadicDecomp (featureBits N) l r).map fun p ↦
      if hℓ : p.1 < featureBits N + 1 then
        if hu : p.2 < 2 ^ featureBits N then
          CountMin.frequency (levelStream ⟨p.1, hℓ⟩ s) (encodeDyadicBlock (featureBits N) p.2 hu)
        else 0
      else 0).sum = rangeWeight s l r := by
  induction s with
  | nil =>
    simp only [rangeWeight, List.map_nil, List.sum_nil, levelStream, CountMin.frequency_nil]
    have hzero : ∀ L : List (ℕ × ℕ),
        (L.map fun p : ℕ × ℕ ↦
          if hℓ : p.1 < featureBits N + 1 then
            if hu : p.2 < 2 ^ featureBits N then 0 else 0
          else 0).sum = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons _ _ _ => simp
    exact hzero _
  | cons u us ih =>
    have hsum_cons : ∀ L : List (ℕ × ℕ),
        (∀ p ∈ L, p.1 ≤ featureBits N ∧ p.2 < 2 ^ (featureBits N - p.1)) →
        (L.map fun p : ℕ × ℕ ↦
          if hℓ : p.1 < featureBits N + 1 then
            if hu : p.2 < 2 ^ featureBits N then
              CountMin.frequency (levelStream ⟨p.1, hℓ⟩ (u :: us))
                (encodeDyadicBlock (featureBits N) p.2 hu)
            else 0
          else 0).sum =
        u.2 * (L.map fun p ↦ if u.1.val / 2 ^ p.1 = p.2 then (1 : ℕ) else 0).sum +
        (L.map fun p : ℕ × ℕ ↦
          if hℓ : p.1 < featureBits N + 1 then
            if hu : p.2 < 2 ^ featureBits N then
              CountMin.frequency (levelStream ⟨p.1, hℓ⟩ us)
                (encodeDyadicBlock (featureBits N) p.2 hu)
            else 0
          else 0).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ihL =>
        obtain ⟨hqℓ, hqu⟩ := hL q List.mem_cons_self
        have hℓ : q.1 < featureBits N + 1 := Nat.lt_succ_of_le hqℓ
        have hu : q.2 < 2 ^ featureBits N :=
          lt_of_lt_of_le hqu (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
        have hqs := ihL fun p hp ↦ hL p (List.mem_cons_of_mem q hp)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, hqs, dite_eq_left hℓ, dite_eq_left hu, dite_eq_left hℓ, dite_eq_left hu]
        simp only [levelStream, List.map_cons, CountMin.frequency_cons]
        have hiff : encodeFeatureBlock ⟨q.1, hℓ⟩ u.1 = encodeDyadicBlock (featureBits N) q.2 hu ↔
            u.1.val / 2 ^ q.1 = q.2 := by
          simp only [encodeFeatureBlock, encodeDyadicBlock, EmbeddingLike.apply_eq_iff_eq,
            Fin.mk.injEq]
        by_cases hdiv : u.1.val / 2 ^ q.1 = q.2
        · rw [ite_eq_left (hiff.mpr hdiv), ite_eq_left hdiv]
          ring
        · rw [ite_eq_right (fun h ↦ hdiv (hiff.mp h)), ite_eq_right hdiv]
          ring
    rw [hsum_cons _ (dyadicDecomp_bounds (featureBits N) l r), ih]
    have hxu : u.1.val < 2 ^ featureBits N :=
      lt_of_lt_of_le u.1.isLt (Nat.le_pow_clog (by norm_num) N)
    rw [dyadicDecomp_indicator_sum (featureBits N) l r u.1.val hxu]
    simp only [rangeWeight, List.map_cons, List.sum_cons]
    by_cases hlr : l ≤ u.1.val ∧ u.1.val < r
    · rw [ite_eq_left hlr, ite_eq_left hlr, mul_one]
    · rw [ite_eq_right hlr, ite_eq_right hlr, mul_zero]

/-- The dyadic Count-Min range query NEVER underestimates `rangeWeight s l r`. -/
theorem rangeWeight_le_run_dyadicCountMin {N k d : ℕ} [NeZero d] (seeds : DyadicCMSSeed N k d)
    (s : List (Fin N × ℕ)) (l r : ℕ) :
    rangeWeight s l r ≤ (dyadicCountMin N k d seeds).run s (l, r) := by
  rw [Algorithm.run, state_dyadicCountMin, ← sum_frequency_dyadicDecomp_eq_rangeWeight s l r]
  simp only [dyadicCountMin]
  refine List.sum_le_sum fun p _ ↦ ?_
  split_ifs with hℓ hu
  · exact CountMin.frequency_le_estimate_run (fun r ↦ CountMin.indexedHash (seeds r))
      (levelStream ⟨p.1, hℓ⟩ s) (encodeDyadicBlock (featureBits N) p.2 hu)
  · exact le_rfl
  · exact le_rfl

/-- Union bound for `Finset.dens` over a finite indexed family of subsets. -/
theorem dens_biUnion_le {α ι : Type*} [Fintype α] [DecidableEq α] (S : Finset ι)
    (f : ι → Finset α) :
    (Finset.dens (S.biUnion f) : ℝ) ≤ ∑ i ∈ S, (Finset.dens (f i) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have hemp : S.biUnion f = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hemp, Finset.dens_empty, NNRat.cast_zero]
    exact Finset.sum_nonneg fun _ _ ↦ NNRat.cast_nonneg _
  · have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    exact_mod_cast Finset.card_biUnion_le

/-- Number of dyadic blocks across levels `0, …, b` is `2 ^ (b + 1) - 1 < 2 ^ (b + 1)`. -/
private theorem card_dyadicBlocks_le (b : ℕ) :
    (Finset.univ.filter fun p : Fin (b + 1) × Fin (2 ^ b) ↦
      p.2.val < 2 ^ (b - p.1.val)).card ≤ 2 ^ (b + 1) := by
  classical
  have hsum : (Finset.univ.filter fun p : Fin (b + 1) × Fin (2 ^ b) ↦
      p.2.val < 2 ^ (b - p.1.val)).card =
      ∑ ℓ : Fin (b + 1),
        (Finset.univ.filter fun u : Fin (2 ^ b) ↦ u.val < 2 ^ (b - ℓ.val)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro ⟨ℓ, u⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(ℓ, u), by simp [h], rfl⟩
  rw [hsum]
  have hle : ∀ ℓ : Fin (b + 1),
      (Finset.univ.filter fun u : Fin (2 ^ b) ↦ u.val < 2 ^ (b - ℓ.val)).card ≤
        2 ^ (b - ℓ.val) := by
    intro ℓ
    have hcard : (Finset.univ.filter fun u : Fin (2 ^ b) ↦ u.val < 2 ^ (b - ℓ.val)).card =
        ((Finset.range (2 ^ (b - ℓ.val)))).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; simp [hu]
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro v hv
        simp only [Finset.mem_range] at hv
        have hv' : v < 2 ^ b :=
          lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
        exact ⟨⟨v, hv'⟩, by simp [hv], rfl⟩
    rw [hcard, Finset.card_range]
  have hgeom_exact : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), 2 ^ (n - i)) + 1 = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
      have hshift : ∑ i ∈ Finset.range (n + 1), 2 ^ (n + 1 - i) =
          2 * ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ']
      rw [hshift, pow_succ']
      omega
  calc ∑ ℓ : Fin (b + 1), (Finset.univ.filter fun u : Fin (2 ^ b) ↦ u.val < 2 ^ (b - ℓ.val)).card
      ≤ ∑ ℓ : Fin (b + 1), 2 ^ (b - ℓ.val) := Finset.sum_le_sum fun ℓ _ ↦ hle ℓ
    _ = ∑ i ∈ Finset.range (b + 1), 2 ^ (b - i) := Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ (b - i)) _
    _ ≤ 2 ^ (b + 1) := by have := hgeom_exact b; omega

/-- **Theorem `thm:cms-range` — Simultaneous Range Accuracy (Cormode–Muthukrishnan 2005;
`arXiv:2604.20394`, Section 2.1)**:
For `k ≥ 1`, `d ≥ 1`, and any stream `s` over `Fin N × ℕ`, with probability at least
`1 - 2^(⌈log₂ N⌉ + 1) / 2^d`, the dyadic Count-Min sketch simultaneously estimates EVERY
interval `[l, r) ⊆ [0, N)` within `[f_R, f_R + W / k]`. -/
theorem dyadicCountMin_errorProb_le {N k d : ℕ} [NeZero d] (hk : 0 < k) (s : List (Fin N × ℕ)) :
    (dyadicCountMinRandom N k d).errorProb
      (fun t est ↦ ∀ l r : ℕ,
        (rangeWeight t l r : ℝ) ≤ (est (l, r) : ℝ) ∧
        (est (l, r) : ℝ) ≤ (rangeWeight t l r : ℝ) + (totalWeight t : ℝ) / (k : ℝ)) s ≤
      (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
  classical
  set b := featureBits N
  set L := b + 1
  set mBits := dyadicWidthBits N k
  set ε_blk : ℝ := (1 : ℝ) / (2 * (L : ℝ) * (k : ℝ))
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.succ_pos b
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hεpos : 0 < ε_blk := by positivity
  have hw_ge : 2 ≤ ((2 ^ mBits : ℕ) : ℝ) * ε_blk := by
    have hpow : 4 * L * k ≤ 2 ^ mBits := Nat.le_pow_clog (by norm_num) (4 * L * k)
    have hpowR : (4 : ℝ) * (L : ℝ) * (k : ℝ) ≤ (2 ^ mBits : ℕ) := by exact_mod_cast hpow
    simp only [ε_blk]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  let blocks : Finset (Fin L × Fin (2 ^ b)) :=
    Finset.univ.filter fun p ↦ p.2.val < 2 ^ (b - p.1.val)
  let badBlk : Fin L × Fin (2 ^ b) → Finset (DyadicCMSSeed N k d) := fun p ↦
    Finset.univ.filter fun seeds ↦
      (CountMin.frequency (levelStream p.1 s) (encodeDyadicBlock b p.2.val p.2.isLt) : ℝ) +
        ε_blk * (CountMin.mass (levelStream p.1 s) : ℝ) <
      (CountMin.estimate (fun r ↦ CountMin.indexedHash (seeds r))
        (CountMin.run (fun r ↦ CountMin.indexedHash (seeds r)) (levelStream p.1 s))
        (encodeDyadicBlock b p.2.val p.2.isLt) : ℝ)
  have hbad_sub :
      (Finset.univ.filter fun seeds : DyadicCMSSeed N k d ↦
        ¬∀ l r : ℕ,
          (rangeWeight s l r : ℝ) ≤ ((dyadicCountMin N k d seeds).run s (l, r) : ℝ) ∧
          ((dyadicCountMin N k d seeds).run s (l, r) : ℝ) ≤
            (rangeWeight s l r : ℝ) + (totalWeight s : ℝ) / (k : ℝ)) ⊆
      blocks.biUnion badBlk := by
    intro seeds hseeds
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseeds
    by_contra hnot
    apply hseeds
    intro l r
    refine ⟨by exact_mod_cast rangeWeight_le_run_dyadicCountMin seeds s l r, ?_⟩
    have hgood : ∀ p ∈ blocks,
        (CountMin.estimate (fun r ↦ CountMin.indexedHash (seeds r))
          (CountMin.run (fun r ↦ CountMin.indexedHash (seeds r)) (levelStream p.1 s))
          (encodeDyadicBlock b p.2.val p.2.isLt) : ℝ) ≤
        (CountMin.frequency (levelStream p.1 s) (encodeDyadicBlock b p.2.val p.2.isLt) : ℝ) +
          ε_blk * (totalWeight s : ℝ) := by
      intro p hp
      have hnb : seeds ∉ badBlk p := fun hm ↦ hnot (Finset.mem_biUnion.mpr ⟨p, hp, hm⟩)
      simp only [badBlk, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
      have hmass : CountMin.mass (levelStream p.1 s) = totalWeight s := by
        simp [CountMin.mass, levelStream, totalWeight, List.map_map, Function.comp_def]
      rwa [hmass] at hnb
    have hsum_le :
        ((dyadicCountMin N k d seeds).run s (l, r) : ℝ) ≤
          (rangeWeight s l r : ℝ) +
            ((dyadicDecomp b l r).length : ℝ) * (ε_blk * (totalWeight s : ℝ)) := by
      rw [Algorithm.run, state_dyadicCountMin, ← sum_frequency_dyadicDecomp_eq_rangeWeight s l r]
      simp only [dyadicCountMin]
      have hlist : ∀ M : List (ℕ × ℕ),
          (∀ p ∈ M, p.1 ≤ b ∧ p.2 < 2 ^ (b - p.1)) →
          (((M.map fun p : ℕ × ℕ ↦
            if hℓ : p.1 < L then
              if hu : p.2 < 2 ^ b then
                CountMin.estimate (fun r ↦ CountMin.indexedHash (seeds r))
                  (CountMin.run (fun r ↦ CountMin.indexedHash (seeds r)) (levelStream ⟨p.1, hℓ⟩ s))
                  (encodeDyadicBlock b p.2 hu)
              else 0
            else 0).sum : ℕ) : ℝ) ≤
          (((M.map fun p : ℕ × ℕ ↦
            if hℓ : p.1 < L then
              if hu : p.2 < 2 ^ b then
                CountMin.frequency (levelStream ⟨p.1, hℓ⟩ s) (encodeDyadicBlock b p.2 hu)
              else 0
            else 0).sum : ℕ) : ℝ) +
          (M.length : ℝ) * (ε_blk * (totalWeight s : ℝ)) := by
        intro M hM
        induction M with
        | nil => simp
        | cons q qs ihM =>
          obtain ⟨hqℓ, hqu⟩ := hM q List.mem_cons_self
          have hℓ : q.1 < L := Nat.lt_succ_of_le hqℓ
          have hu : q.2 < 2 ^ b :=
            lt_of_lt_of_le hqu (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
          have hmem : (⟨q.1, hℓ⟩, ⟨q.2, hu⟩) ∈ blocks := by
            simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hqu
          have hqgood := hgood (⟨q.1, hℓ⟩, ⟨q.2, hu⟩) hmem
          have hqs := ihM fun p hp ↦ hM p (List.mem_cons_of_mem q hp)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            dite_eq_left hℓ, dite_eq_left hu] at hqs ⊢
          linarith
      exact hlist (dyadicDecomp b l r) (dyadicDecomp_bounds b l r)
    have hlen : ((dyadicDecomp b l r).length : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast dyadicDecomp_length_le b l r
    have hmul : ((dyadicDecomp b l r).length : ℝ) * (ε_blk * (totalWeight s : ℝ)) ≤
        (totalWeight s : ℝ) / (k : ℝ) := by
      have hnn : 0 ≤ ε_blk * (totalWeight s : ℝ) := by positivity
      calc ((dyadicDecomp b l r).length : ℝ) * (ε_blk * (totalWeight s : ℝ))
          ≤ (2 * (L : ℝ)) * (ε_blk * (totalWeight s : ℝ)) :=
            mul_le_mul_of_nonneg_right hlen hnn
        _ = (totalWeight s : ℝ) / (k : ℝ) := by
            simp only [ε_blk]
            field_simp [hLpos.ne', hkpos.ne']
    linarith
  rw [dyadicCountMinRandom, Randomized.errorProb_map_uniformOfFintype]
  calc (Finset.dens (Finset.univ.filter fun seeds : DyadicCMSSeed N k d ↦
          ¬∀ l r : ℕ,
            (rangeWeight s l r : ℝ) ≤ ((dyadicCountMin N k d seeds).run s (l, r) : ℝ) ∧
            ((dyadicCountMin N k d seeds).run s (l, r) : ℝ) ≤
              (rangeWeight s l r : ℝ) + (totalWeight s : ℝ) / (k : ℝ)) : ℝ)
      ≤ (Finset.dens (blocks.biUnion badBlk) : ℝ) := by
        exact_mod_cast Finset.dens_mono hbad_sub
    _ ≤ ∑ p ∈ blocks, (Finset.dens (badBlk p) : ℝ) := dens_biUnion_le blocks badBlk
    _ ≤ ∑ _p ∈ blocks, (2 ^ d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have : NeZero (2 ^ mBits) := ⟨(Nat.two_pow_pos mBits).ne'⟩
        exact CountMin.dens_estimate_error_le_inv_two_pow (d := d)
          (CountMin.indexedHash (n := b) (m := mBits))
          (CountMin.isTwoUniversal_indexedHash b mBits)
          (levelStream p.1 s) (encodeDyadicBlock b p.2.val p.2.isLt) hεpos hw_ge
    _ = (blocks.card : ℝ) * (2 ^ d : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ L : ℝ) * (2 ^ d : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_dyadicBlocks_le b
    _ = (2 ^ L : ℝ) / (2 ^ d : ℝ) := div_eq_mul_inv _ _ |>.symm

/-- **Theorem `thm:cms-range` — Space Bound (`SpaceLE`)**:
On streams of length at most `m` with weights in `{0, …, M}`, every dyadic Count-Min sketch
uses at most `bitBudget` bits of memory whenever
`(m * M + 1) ^ ((⌈log₂ N⌉ + 1) * d * 2 ^ dyadicWidthBits N k) ≤ 2 ^ bitBudget`.
In particular, `bitBudget = (⌈log₂ N⌉ + 1) * d * 2 ^ dyadicWidthBits N k * ⌈log₂ (m * M + 1)⌉`
is `Õ(k)` bits (linear in `k` and polylogarithmic in `N, m, M, 1/δ`). -/
theorem dyadicCountMin_spaceLE {N M k d m bitBudget : ℕ} [NeZero d]
    (hb : (m * M + 1) ^ ((featureBits N + 1) * d * 2 ^ dyadicWidthBits N k) ≤ 2 ^ bitBudget) :
    Randomized.SpaceLE ((dyadicCountMinRandom N k d).map fun A ↦
      A.reduce [] (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val)) id) m bitBudget := by
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA'
  obtain ⟨seeds, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  set L := featureBits N + 1
  set w := 2 ^ dyadicWidthBits N k
  let φ : DyadicCMSState N k d → (Fin L → Fin d → Fin w → Fin (m * M + 1)) := fun st ℓ r c ↦
    if h : CountMin.get (st.2 ℓ) r c < m * M + 1 then ⟨CountMin.get (st.2 ℓ) r c, h⟩
    else ⟨0, Nat.succ_pos _⟩
  refine spaceLE_of_injOn_fintype φ ?_ ?_
  · rintro q₁ ⟨s₁, hs₁, rfl⟩ q₂ ⟨s₂, hs₂, rfl⟩ hφ
    have hst : ∀ s : List (Fin N × Fin (M + 1)), s.length ≤ m →
        ∀ ℓ r c, CountMin.get
          ((((dyadicCountMin N k d seeds).reduce []
            (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val)) id).state s).2 ℓ) r c ≤ m * M := by
      intro s hs ℓ r c
      rw [Algorithm.state_reduce, List.nil_append, state_dyadicCountMin]
      refine (CountMin.run_get_le_mass _ _ r c).trans ?_
      have hmass : ∀ l : List (Fin N × Fin (M + 1)),
          CountMin.mass (levelStream ℓ (l.map fun p ↦ (p.1, p.2.val))) ≤ l.length * M := by
        intro l
        simp only [CountMin.mass, levelStream, List.map_map, Function.comp_def]
        induction l with
        | nil => simp
        | cons u us ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hu : u.2.val ≤ M := Nat.le_of_lt_succ u.2.isLt
          nlinarith
      exact (hmass s).trans (Nat.mul_le_mul_right M hs)
    have h1 := hst s₁ hs₁
    have h2 := hst s₂ hs₂
    simp only [Algorithm.state_reduce, List.nil_append, state_dyadicCountMin] at h1 h2 hφ ⊢
    refine Prod.ext rfl (funext fun ℓ ↦ Vector.ext fun r hr ↦ Vector.ext fun c hc ↦ ?_)
    have hget := congrFun (congrFun (congrFun hφ ℓ) ⟨r, hr⟩) ⟨c, hc⟩
    have hb1 : CountMin.get (CountMin.run (fun r ↦ CountMin.indexedHash (seeds r))
        (levelStream ℓ (s₁.map fun p ↦ (p.1, p.2.val)))) ⟨r, hr⟩ ⟨c, hc⟩ < m * M + 1 :=
      Nat.lt_succ_of_le (h1 ℓ ⟨r, hr⟩ ⟨c, hc⟩)
    have hb2 : CountMin.get (CountMin.run (fun r ↦ CountMin.indexedHash (seeds r))
        (levelStream ℓ (s₂.map fun p ↦ (p.1, p.2.val)))) ⟨r, hr⟩ ⟨c, hc⟩ < m * M + 1 :=
      Nat.lt_succ_of_le (h2 ℓ ⟨r, hr⟩ ⟨c, hc⟩)
    simp only [φ, dite_eq_left hb1, dite_eq_left hb2, Fin.mk.injEq] at hget
    exact hget
  · simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul]
    have hmul : w * (d * L) = L * d * w := by ring
    rw [hmul]
    exact hb

/-- Width upper bound showing `2 ^ dyadicWidthBits N k ≤ 8 * (featureBits N + 1) * k` for `k ≥ 1`,
confirming `Õ(k)` space complexity. -/
theorem dyadicWidth_le {N k : ℕ} (hk : 0 < k) :
    2 ^ dyadicWidthBits N k ≤ 8 * (featureBits N + 1) * k := by
  have hpos : 0 < 4 * (featureBits N + 1) * k := by positivity
  unfold dyadicWidthBits
  set n := 4 * (featureBits N + 1) * k
  have h2n : 8 * (featureBits N + 1) * k = 2 * n := by simp only [n]; ring
  rw [h2n]
  rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with hc | hc
  · rw [hc, pow_zero]; omega
  · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (Nat.sub_lt hc Nat.zero_lt_one)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc]
    omega

/-- Standard closed-form bit budget sufficient for `dyadicCountMin_spaceLE`:
`((⌈log₂ N⌉ + 1) * d * 2 ^ dyadicWidthBits N k) * ⌈log₂ (m * M + 1)⌉`. -/
def dyadicCMSBits (N M k d m : ℕ) : ℕ :=
  (featureBits N + 1) * d * 2 ^ dyadicWidthBits N k * Nat.clog 2 (m * M + 1)

theorem dyadicCMSBits_spec (N M k d m : ℕ) :
    (m * M + 1) ^ ((featureBits N + 1) * d * 2 ^ dyadicWidthBits N k) ≤
      2 ^ dyadicCMSBits N M k d m := by
  calc (m * M + 1) ^ ((featureBits N + 1) * d * 2 ^ dyadicWidthBits N k)
      ≤ (2 ^ Nat.clog 2 (m * M + 1)) ^ ((featureBits N + 1) * d * 2 ^ dyadicWidthBits N k) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (m * M + 1)) _
    _ = 2 ^ dyadicCMSBits N M k d m := by
        rw [← pow_mul, Nat.mul_comm, dyadicCMSBits]

/-! ### Three-Moment Dyadic Count-Min Sketch (`lem:cms-moments-independent`) -/

/-- Combined state of three dyadic Count-Min sketches tracking counts, first moments, and
second moments of an insertion-only stream over `Fin N × Fin (M + 1)`. -/
abbrev ThreeMomentState (N k d : ℕ) : Type :=
  DyadicCMSState N k d × DyadicCMSState N k d × DyadicCMSState N k d

/-- Output triple `(n̂_R, ŝ_R, q̂_R)` for every interval query `(l, r)`. -/
abbrev ThreeMomentEst : Type := (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)

/-- Deterministic three-moment one-pass streaming algorithm for fixed seeds. -/
def threeMomentSketch (N M k d : ℕ) [NeZero d]
    (seeds : DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d) :
    Algorithm (ThreeMomentState N k d) (Fin N × Fin (M + 1)) ThreeMomentEst where
  init :=
    ((dyadicCountMin N k d seeds.1).init,
     (dyadicCountMin N k d seeds.2.1).init,
     (dyadicCountMin N k d seeds.2.2).init)
  update := fun (st1, st2, st3) u ↦
    ((dyadicCountMin N k d seeds.1).update st1 (u.1, 1),
     (dyadicCountMin N k d seeds.2.1).update st2 (u.1, u.2.val),
     (dyadicCountMin N k d seeds.2.2).update st3 (u.1, u.2.val ^ 2))
  output := fun (st1, st2, st3) ↦
    ((dyadicCountMin N k d seeds.1).output st1,
     (dyadicCountMin N k d seeds.2.1).output st2,
     (dyadicCountMin N k d seeds.2.2).output st3)

/-- Randomized three-moment sketch with three independent uniform seed banks. -/
noncomputable def threeMomentSketchRandom (N M k d : ℕ) [NeZero d] :
    Randomized (ThreeMomentState N k d) (Fin N × Fin (M + 1)) ThreeMomentEst :=
  (PMF.uniformOfFintype (DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d)).map
    (threeMomentSketch N M k d)

/-- State decomposition of `threeMomentSketch` into its three component sketches. -/
theorem state_threeMomentSketch {N M k d : ℕ} [NeZero d]
    (seeds : DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d)
    (s : List (Fin N × Fin (M + 1))) :
    (threeMomentSketch N M k d seeds).state s =
      ((dyadicCountMin N k d seeds.1).state (s.map fun u ↦ (u.1, 1)),
       (dyadicCountMin N k d seeds.2.1).state (s.map fun u ↦ (u.1, u.2.val)),
       (dyadicCountMin N k d seeds.2.2).state (s.map fun u ↦ (u.1, u.2.val ^ 2))) := by
  have hfrom : ∀ (st : ThreeMomentState N k d) (t : List (Fin N × Fin (M + 1))),
      (threeMomentSketch N M k d seeds).stateFrom st t =
        ((dyadicCountMin N k d seeds.1).stateFrom st.1 (t.map fun u ↦ (u.1, 1)),
         (dyadicCountMin N k d seeds.2.1).stateFrom st.2.1 (t.map fun u ↦ (u.1, u.2.val)),
         (dyadicCountMin N k d seeds.2.2).stateFrom st.2.2 (t.map fun u ↦ (u.1, u.2.val ^ 2))) := by
    intro st t
    induction t generalizing st with
    | nil => simp [Algorithm.stateFrom]
    | cons u ts ih =>
      rw [Algorithm.stateFrom_cons, List.map_cons, List.map_cons, List.map_cons]
      exact ih _
  exact hfrom _ s

/-- Range weights of the three derived streams match `rangeCount`, `rangeFirstMoment`, and
`rangeSecondMoment` of `liftNatStream s`. -/
theorem rangeWeight_threeStreams {N M : ℕ} (s : List (Fin N × Fin (M + 1))) (l r : ℕ) :
    (rangeWeight (s.map fun u ↦ (u.1, 1)) l r : ℝ) = (rangeCount (liftNatStream s) l r : ℝ) ∧
    (rangeWeight (s.map fun u ↦ (u.1, u.2.val)) l r : ℝ) =
      rangeFirstMoment (liftNatStream s) l r ∧
    (rangeWeight (s.map fun u ↦ (u.1, u.2.val ^ 2)) l r : ℝ) =
      rangeSecondMoment (liftNatStream s) l r := by
  induction s with
  | nil => simp [rangeWeight]
  | cons u us ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [liftNatStream_cons, rangeCount_cons, rangeFirstMoment_cons, rangeSecondMoment_cons]
    simp only [List.map_cons, rangeWeight, List.sum_cons] at h1 h2 h3 ⊢
    by_cases h : l ≤ u.1.val ∧ u.1.val < r
    · simp only [h, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [h, ↓reduceIte, zero_add]
      exact ⟨h1, h2, h3⟩

/-- Total weights of the three derived streams are bounded by `m`, `M * m`, and `M² * m`. -/
theorem totalWeight_threeStreams_le {N M : ℕ} (s : List (Fin N × Fin (M + 1))) :
    totalWeight (s.map fun u ↦ (u.1, 1)) = s.length ∧
    totalWeight (s.map fun u ↦ (u.1, u.2.val)) ≤ M * s.length ∧
    totalWeight (s.map fun u ↦ (u.1, u.2.val ^ 2)) ≤ M ^ 2 * s.length := by
  induction s with
  | nil => simp [totalWeight]
  | cons u us ih =>
    rcases ih with ⟨h1, h2, h3⟩
    simp only [totalWeight, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 h3 ⊢
    have hu : u.2.val ≤ M := Nat.le_of_lt_succ u.2.isLt
    have hu2 : u.2.val ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hu 2
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega

/-- Good event of Lemma `lem:cms-moments-independent`: simultaneously for all intervals
`R = (l, r] ⊆ [N]`, the three sketch estimates overestimate `n_R, s_R, q_R` by nonnegative
errors bounded by `β m`, `β M m`, and `β M² m`. -/
@[expose] def ThreeMomentGood {N M : ℕ} (β : ℝ) (s : List (Fin N × Fin (M + 1)))
    (est : ThreeMomentEst) : Prop :=
  ∀ l r : ℕ,
    (rangeCount (liftNatStream s) l r : ℝ) ≤ (est.1 (l, r) : ℝ) ∧
    (est.1 (l, r) : ℝ) ≤ (rangeCount (liftNatStream s) l r : ℝ) + β * (s.length : ℝ) ∧
    rangeFirstMoment (liftNatStream s) l r ≤ (est.2.1 (l, r) : ℝ) ∧
    (est.2.1 (l, r) : ℝ) ≤
      rangeFirstMoment (liftNatStream s) l r + β * (M : ℝ) * (s.length : ℝ) ∧
    rangeSecondMoment (liftNatStream s) l r ≤ (est.2.2 (l, r) : ℝ) ∧
    (est.2.2 (l, r) : ℝ) ≤
      rangeSecondMoment (liftNatStream s) l r + β * (M : ℝ) ^ 2 * (s.length : ℝ)

/-- **Lemma `lem:cms-moments-independent` (`arXiv:2604.20394`, Section 2.1)**:
With `1 / k ≤ β`, the three-moment dyadic Count-Min sketch fails `ThreeMomentGood β s` with
probability at most `3 * 2^(⌈log₂ N⌉ + 1) / 2^d`. -/
theorem threeMomentSketch_errorProb_le {N M k d : ℕ} [NeZero d] {β : ℝ} (hk : 0 < k)
    (hβ : (1 : ℝ) / (k : ℝ) ≤ β) (s : List (Fin N × Fin (M + 1))) :
    (threeMomentSketchRandom N M k d).errorProb (ThreeMomentGood β) s ≤
      3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
  classical
  set S := DyadicCMSSeed N k d
  set s1 : List (Fin N × ℕ) := s.map fun u ↦ (u.1, 1)
  set s2 : List (Fin N × ℕ) := s.map fun u ↦ (u.1, u.2.val)
  set s3 : List (Fin N × ℕ) := s.map fun u ↦ (u.1, u.2.val ^ 2)
  let P (t : List (Fin N × ℕ)) (seeds : S) : Prop :=
    ∀ l r : ℕ,
      (rangeWeight t l r : ℝ) ≤ ((dyadicCountMin N k d seeds).run t (l, r) : ℝ) ∧
      ((dyadicCountMin N k d seeds).run t (l, r) : ℝ) ≤
        (rangeWeight t l r : ℝ) + (totalWeight t : ℝ) / (k : ℝ)
  let B1 : Finset (S × S × S) := Finset.univ.filter fun ω ↦ ¬P s1 ω.1
  let B2 : Finset (S × S × S) := Finset.univ.filter fun ω ↦ ¬P s2 ω.2.1
  let B3 : Finset (S × S × S) := Finset.univ.filter fun ω ↦ ¬P s3 ω.2.2
  have hsub :
      (Finset.univ.filter fun ω : S × S × S ↦
        ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω).run s)) ⊆ B1 ∪ B2 ∪ B3 := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_contra hnot
    apply hω
    have h1 : P s1 ω.1 := by
      by_contra hc
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [B1, hc])))
    have h2 : P s2 ω.2.1 := by
      by_contra hc
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [B2, hc])))
    have h3 : P s3 ω.2.2 := by
      by_contra hc; exact hnot (Finset.mem_union_right _ (by simp [B3, hc]))
    have hrun : (threeMomentSketch N M k d ω).run s =
        ((dyadicCountMin N k d ω.1).run s1,
         (dyadicCountMin N k d ω.2.1).run s2,
         (dyadicCountMin N k d ω.2.2).run s3) := by
      rw [Algorithm.run, state_threeMomentSketch]
      rfl
    rw [hrun]
    have ⟨hw1, hw2, hw3⟩ := totalWeight_threeStreams_le s
    intro l r
    have ⟨hr1, hr2, hr3⟩ := rangeWeight_threeStreams s l r
    have ⟨hl1, hu1⟩ := h1 l r
    have ⟨hl2, hu2⟩ := h2 l r
    have ⟨hl3, hu3⟩ := h3 l r
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hm_nn : (0 : ℝ) ≤ s.length := Nat.cast_nonneg _
    have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hw1R : (totalWeight s1 : ℝ) / (k : ℝ) ≤ β * (s.length : ℝ) := by
      rw [show totalWeight s1 = s.length from hw1, div_eq_mul_inv, mul_comm]
      have h1k : (k : ℝ)⁻¹ ≤ β := by simpa [one_div] using hβ
      exact mul_le_mul_of_nonneg_right h1k hm_nn
    have hw2R : (totalWeight s2 : ℝ) / (k : ℝ) ≤ β * (M : ℝ) * (s.length : ℝ) := by
      have hw2' : (totalWeight s2 : ℝ) ≤ (M : ℝ) * (s.length : ℝ) := by exact_mod_cast hw2
      calc (totalWeight s2 : ℝ) / (k : ℝ)
          ≤ ((M : ℝ) * (s.length : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hw2' hkpos.le
        _ = (1 / (k : ℝ)) * ((M : ℝ) * (s.length : ℝ)) := by ring
        _ ≤ β * ((M : ℝ) * (s.length : ℝ)) := mul_le_mul_of_nonneg_right hβ (by positivity)
        _ = β * (M : ℝ) * (s.length : ℝ) := by ring
    have hw3R : (totalWeight s3 : ℝ) / (k : ℝ) ≤ β * (M : ℝ) ^ 2 * (s.length : ℝ) := by
      have hw3' : (totalWeight s3 : ℝ) ≤ (M : ℝ) ^ 2 * (s.length : ℝ) := by exact_mod_cast hw3
      calc (totalWeight s3 : ℝ) / (k : ℝ)
          ≤ ((M : ℝ) ^ 2 * (s.length : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hw3' hkpos.le
        _ = (1 / (k : ℝ)) * ((M : ℝ) ^ 2 * (s.length : ℝ)) := by ring
        _ ≤ β * ((M : ℝ) ^ 2 * (s.length : ℝ)) := mul_le_mul_of_nonneg_right hβ (by positivity)
        _ = β * (M : ℝ) ^ 2 * (s.length : ℝ) := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  have hdens_proj : ∀ (t : List (Fin N × ℕ)) (f : S × S × S → S)
      (e : S × S × S ≃ S × (S × S)) (hf : ∀ ω, f ω = (e ω).1),
      (Finset.dens (Finset.univ.filter fun ω : S × S × S ↦ ¬P t (f ω)) : ℝ) =
        (Finset.dens (Finset.univ.filter fun seeds : S ↦ ¬P t seeds) : ℝ) := by
    intro t f e hf
    have hcard_eq : (Finset.univ.filter fun ω : S × S × S ↦ ¬P t (f ω)).card =
        (Finset.univ.filter fun seeds : S ↦ ¬P t seeds).card * Fintype.card (S × S) := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rwa [← hf ω]
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, e.apply_symm_apply]
        exact hp
    have hcard_all : Fintype.card (S × S × S) = Fintype.card S * Fintype.card (S × S) := by
      simp [Fintype.card_prod]
    have hSpos : (0 : ℝ) < Fintype.card (S × S) := by
      exact_mod_cast Fintype.card_pos (α := S × S)
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, hcard_eq, hcard_all, Nat.cast_mul,
      NNRat.cast_mul]
    exact mul_div_mul_right _ _ hSpos.ne'
  have hB1 : (Finset.dens B1 : ℝ) ≤ (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
    have heq := hdens_proj s1 Prod.fst (Equiv.refl _) (fun _ ↦ rfl)
    rw [show B1 = Finset.univ.filter fun ω : S × S × S ↦ ¬P s1 ω.1 from rfl, heq]
    have herr := dyadicCountMin_errorProb_le (N := N) (k := k) (d := d) hk s1
    rwa [dyadicCountMinRandom, Randomized.errorProb_map_uniformOfFintype] at herr
  have hB2 : (Finset.dens B2 : ℝ) ≤ (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
    let e : S × S × S ≃ S × (S × S) :=
      { toFun := fun ω ↦ (ω.2.1, (ω.1, ω.2.2))
        invFun := fun p ↦ (p.2.1, (p.1, p.2.2))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have heq := hdens_proj s2 (fun ω ↦ ω.2.1) e (fun _ ↦ rfl)
    rw [show B2 = Finset.univ.filter fun ω : S × S × S ↦ ¬P s2 ω.2.1 from rfl, heq]
    have herr := dyadicCountMin_errorProb_le (N := N) (k := k) (d := d) hk s2
    rwa [dyadicCountMinRandom, Randomized.errorProb_map_uniformOfFintype] at herr
  have hB3 : (Finset.dens B3 : ℝ) ≤ (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
    let e : S × S × S ≃ S × (S × S) :=
      { toFun := fun ω ↦ (ω.2.2, (ω.1, ω.2.1))
        invFun := fun p ↦ (p.2.1, (p.2.2, p.1))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have heq := hdens_proj s3 (fun ω ↦ ω.2.2) e (fun _ ↦ rfl)
    rw [show B3 = Finset.univ.filter fun ω : S × S × S ↦ ¬P s3 ω.2.2 from rfl, heq]
    have herr := dyadicCountMin_errorProb_le (N := N) (k := k) (d := d) hk s3
    rwa [dyadicCountMinRandom, Randomized.errorProb_map_uniformOfFintype] at herr
  have hunion : (Finset.dens (B1 ∪ B2 ∪ B3) : ℝ) ≤
      (Finset.dens B1 : ℝ) + (Finset.dens B2 : ℝ) + (Finset.dens B3 : ℝ) := by
    have hcard : (B1 ∪ B2 ∪ B3).card ≤ B1.card + B2.card + B3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hc : (0 : ℝ) < Fintype.card (S × S × S) := by exact_mod_cast Fintype.card_pos
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hc.le
  rw [threeMomentSketchRandom, Randomized.errorProb_map_uniformOfFintype]
  have hmono : (Finset.dens (Finset.univ.filter fun ω : S × S × S ↦
      ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω).run s)) : ℝ) ≤
      (Finset.dens (B1 ∪ B2 ∪ B3) : ℝ) := by exact_mod_cast Finset.dens_mono hsub
  have h3x : (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) +
      (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) +
      (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) =
      3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by ring
  linarith

/-- Explicit bit budget for `threeMomentSketchRandom` on streams of length `≤ m`:
`3 * dyadicCMSBits N (M ^ 2) k d m` bits (`Õ(k)`). -/
def threeMomentBits (N M k d m : ℕ) : ℕ :=
  dyadicCMSBits N 1 k d m + dyadicCMSBits N M k d m + dyadicCMSBits N (M ^ 2) k d m

/-- Explicit polylogarithmic-times-`k` upper bound on `threeMomentBits` for `M ≥ 1`, `k ≥ 1`,
showing `threeMomentBits N M k d m = O(k * d * (log N)² * log(m M² + 1))`. -/
theorem threeMomentBits_le {N M k d m : ℕ} (hM : 1 ≤ M) (hk : 0 < k) :
    threeMomentBits N M k d m ≤
      24 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) := by
  have h1M2 : 1 ≤ M ^ 2 := by nlinarith
  have hMM2 : M ≤ M ^ 2 := by nlinarith
  have hclog1 : Nat.clog 2 (m * 1 + 1) ≤ Nat.clog 2 (m * M ^ 2 + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left m h1M2) 1)
  have hclogM : Nat.clog 2 (m * M + 1) ≤ Nat.clog 2 (m * M ^ 2 + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left m hMM2) 1)
  have hw := dyadicWidth_le (N := N) hk
  have hterm : ∀ M' : ℕ, Nat.clog 2 (m * M' + 1) ≤ Nat.clog 2 (m * M ^ 2 + 1) →
      dyadicCMSBits N M' k d m ≤
        8 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) := by
    intro M' hc
    rw [dyadicCMSBits]
    calc (featureBits N + 1) * d * 2 ^ dyadicWidthBits N k * Nat.clog 2 (m * M' + 1)
        ≤ (featureBits N + 1) * d * (8 * (featureBits N + 1) * k) *
            Nat.clog 2 (m * M ^ 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hc
      _ = 8 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) := by ring
  rw [threeMomentBits]
  have h1 := hterm 1 hclog1
  have h2 := hterm M hclogM
  have h3 := hterm (M ^ 2) le_rfl
  calc dyadicCMSBits N 1 k d m + dyadicCMSBits N M k d m + dyadicCMSBits N (M ^ 2) k d m
      ≤ 8 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) +
        8 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) +
        8 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) := by omega
    _ = 24 * (featureBits N + 1) ^ 2 * d * k * Nat.clog 2 (m * M ^ 2 + 1) := by ring

/-- Space bound for `threeMomentSketchRandom` (`SpaceLE`). -/
theorem threeMomentSketch_spaceLE {N M k d m : ℕ} [NeZero d] :
    (threeMomentSketchRandom N M k d).SpaceLE m (threeMomentBits N M k d m) := by
  intro A hA
  obtain ⟨seeds, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  have h1 : ((dyadicCountMin N k d seeds.1).reduce []
      (fun p : Fin N × Fin (M + 1) ↦ (p.1, (1 : ℕ))) id).SpaceLE m (dyadicCMSBits N 1 k d m) := by
    have hsp := dyadicCountMin_spaceLE (N := N) (M := 1) (k := k) (d := d) (m := m)
      (dyadicCMSBits_spec N 1 k d m)
    have hmem : (dyadicCountMin N k d seeds.1).reduce []
        (fun p : Fin N × Fin 2 ↦ (p.1, p.2.val)) id ∈
        ((dyadicCountMinRandom N k d).map fun A ↦
          A.reduce [] (fun p : Fin N × Fin 2 ↦ (p.1, p.2.val)) id).support := by
      rw [PMF.mem_support_map_iff]
      refine ⟨dyadicCountMin N k d seeds.1, ?_, rfl⟩
      rw [dyadicCountMinRandom, PMF.mem_support_map_iff]
      exact ⟨seeds.1, by simp, rfl⟩
    obtain ⟨enc, henc⟩ := hsp _ hmem
    refine ⟨enc, henc.mono ?_⟩
    rintro q ⟨s, hs, rfl⟩
    refine ⟨s.map fun p ↦ (p.1, (1 : Fin 2)), by simpa using hs, ?_⟩
    simp [Algorithm.state_reduce, List.map_map, Function.comp_def]
  have h2 : ((dyadicCountMin N k d seeds.2.1).reduce []
      (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val)) id).SpaceLE m (dyadicCMSBits N M k d m) := by
    have hsp := dyadicCountMin_spaceLE (N := N) (M := M) (k := k) (d := d) (m := m)
      (dyadicCMSBits_spec N M k d m)
    refine hsp _ ?_
    rw [PMF.mem_support_map_iff]
    refine ⟨dyadicCountMin N k d seeds.2.1, ?_, rfl⟩
    rw [dyadicCountMinRandom, PMF.mem_support_map_iff]
    exact ⟨seeds.2.1, by simp, rfl⟩
  have h3 : ((dyadicCountMin N k d seeds.2.2).reduce []
      (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val ^ 2)) id).SpaceLE m
      (dyadicCMSBits N (M ^ 2) k d m) := by
    have hsp := dyadicCountMin_spaceLE (N := N) (M := M ^ 2) (k := k) (d := d) (m := m)
      (dyadicCMSBits_spec N (M ^ 2) k d m)
    have hmem : (dyadicCountMin N k d seeds.2.2).reduce []
        (fun p : Fin N × Fin (M ^ 2 + 1) ↦ (p.1, p.2.val)) id ∈
        ((dyadicCountMinRandom N k d).map fun A ↦
          A.reduce [] (fun p : Fin N × Fin (M ^ 2 + 1) ↦ (p.1, p.2.val)) id).support := by
      rw [PMF.mem_support_map_iff]
      refine ⟨dyadicCountMin N k d seeds.2.2, ?_, rfl⟩
      rw [dyadicCountMinRandom, PMF.mem_support_map_iff]
      exact ⟨seeds.2.2, by simp, rfl⟩
    obtain ⟨enc, henc⟩ := hsp _ hmem
    refine ⟨enc, henc.mono ?_⟩
    rintro q ⟨s, hs, rfl⟩
    refine ⟨s.map fun p ↦ (p.1, ⟨p.2.val ^ 2,
      Nat.lt_succ_of_le (Nat.pow_le_pow_left (Nat.le_of_lt_succ p.2.isLt) 2)⟩),
      by simpa using hs, ?_⟩
    simp [Algorithm.state_reduce, List.map_map, Function.comp_def]
  obtain ⟨enc1, henc1⟩ := h1
  obtain ⟨enc2, henc2⟩ := h2
  obtain ⟨enc3, henc3⟩ := h3
  refine spaceLE_of_injOn_fintype
    (ι := BitString (dyadicCMSBits N 1 k d m) × BitString (dyadicCMSBits N M k d m) ×
      BitString (dyadicCMSBits N (M ^ 2) k d m))
    (fun st ↦ (enc1 st.1, enc2 st.2.1, enc3 st.2.2)) ?_ ?_
  · rintro q₁ ⟨s₁, hs₁, rfl⟩ q₂ ⟨s₂, hs₂, rfl⟩ h
    simp only [Prod.mk.injEq, state_threeMomentSketch] at h ⊢
    have hr1 : ∀ s : List (Fin N × Fin (M + 1)), s.length ≤ m →
        (dyadicCountMin N k d seeds.1).state (s.map fun u ↦ (u.1, 1)) ∈
          ((dyadicCountMin N k d seeds.1).reduce []
            (fun p : Fin N × Fin (M + 1) ↦ (p.1, (1 : ℕ))) id).reachable m :=
      fun s hs ↦ ⟨s, hs, by simp [Algorithm.state_reduce]⟩
    have hr2 : ∀ s : List (Fin N × Fin (M + 1)), s.length ≤ m →
        (dyadicCountMin N k d seeds.2.1).state (s.map fun u ↦ (u.1, u.2.val)) ∈
          ((dyadicCountMin N k d seeds.2.1).reduce []
            (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val)) id).reachable m :=
      fun s hs ↦ ⟨s, hs, by simp [Algorithm.state_reduce]⟩
    have hr3 : ∀ s : List (Fin N × Fin (M + 1)), s.length ≤ m →
        (dyadicCountMin N k d seeds.2.2).state (s.map fun u ↦ (u.1, u.2.val ^ 2)) ∈
          ((dyadicCountMin N k d seeds.2.2).reduce []
            (fun p : Fin N × Fin (M + 1) ↦ (p.1, p.2.val ^ 2)) id).reachable m :=
      fun s hs ↦ ⟨s, hs, by simp [Algorithm.state_reduce]⟩
    exact ⟨henc1 (hr1 s₁ hs₁) (hr1 s₂ hs₂) h.1,
      henc2 (hr2 s₁ hs₁) (hr2 s₂ hs₂) h.2.1,
      henc3 (hr3 s₁ hs₁) (hr3 s₂ hs₂) h.2.2⟩
  · simp only [threeMomentBits, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← pow_add, Nat.add_assoc]
    exact le_rfl

/-- Fraction of seed triples on which `threeMomentSketch` fails `ThreeMomentGood β`. -/
theorem threeMomentSketch_dens_bad_le {N M k d : ℕ} [NeZero d] {β : ℝ} (hk : 0 < k)
    (hβ : (1 : ℝ) / (k : ℝ) ≤ β) (s : List (Fin N × Fin (M + 1)))
    [DecidablePred fun ω : DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d ↦
      ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω).run s)] :
    (Finset.dens (Finset.univ.filter fun ω ↦
      ¬ThreeMomentGood β s ((threeMomentSketch N M k d ω).run s)) : ℝ) ≤
      3 * (2 ^ (featureBits N + 1) : ℝ) / (2 ^ d : ℝ) := by
  have herr := threeMomentSketch_errorProb_le (N := N) (M := M) (k := k) (d := d) hk hβ s
  rwa [threeMomentSketchRandom, Randomized.errorProb_map_uniformOfFintype] at herr

/-- Per-seed `SpaceLE` bound for `threeMomentSketch`. -/
theorem threeMomentSketch_spaceLE_seed {N M k d m : ℕ} [NeZero d]
    (seeds : DyadicCMSSeed N k d × DyadicCMSSeed N k d × DyadicCMSSeed N k d) :
    (threeMomentSketch N M k d seeds).SpaceLE m (threeMomentBits N M k d m) := by
  refine threeMomentSketch_spaceLE (N := N) (M := M) (k := k) (d := d) (m := m) _ ?_
  rw [threeMomentSketchRandom, PMF.mem_support_map_iff]
  exact ⟨seeds, PMF.mem_support_uniformOfFintype _, rfl⟩

end Papers.arxiv_2604_20394
