module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.Rectangle

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local `x`-Monotone Convex Chains Inside `Q₂`

Formalizes Lemma 3 (`lem:local-chains`) of `arXiv:2608.09854`: in the normalized frame of Lemma 2
outcome (2) (`u + v = 0`, strip `|x| ≤ 3L` of `ch(P)` contained in `Q₂`), if neither hull path
from `u` to `v` has length at most `κ |uv|`, then `∂ch(P) ∩ Q₂` decomposes into two strictly
`x`-monotone convex chains `A` and `B`, each meeting both short sides of `Q₂`, with `u` and `v`
on opposite chains and `P ∩ Q₂ = V(A) ∪ V(B)`.

## Main definitions

* `LocalChainsConfig`, `LocalChainsConfig.isLower`, `LocalChainsConfig.isUpper`,
  `LocalChainsConfig.reflectYConfig`.

## Main results

* `LocalChainsConfig.lower_x_strictMono`, `LocalChainsConfig.upper_x_strictAnti`,
  `LocalChainsConfig.lower_subchain_in_Q2_and_mono`,
  `LocalChainsConfig.upper_subchain_in_Q2_and_mono`,
  `LocalChainsConfig.arcs_meet_short_sides`.
* `CCWPolygon.local_chains_of_rectangle` (Lemma `lem:local-chains`).
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-- Structural configuration produced by Lemma 3 (`lem:local-chains`) in the normalized coordinate
system where `u + v = 0`, `L = dist u v > 0`, and the strip `|x| ≤ 3L` of `ch(P)` lies inside
`Q₂ = [-3L, 3L] × [-12/17 L, 12/17 L]`.

Vertices of `C` partition cyclically in CCW order into four disjoint blocks:
1. left exterior (`x < -3L`, containing `kL`),
2. lower chain `isLower` (`CycOrder kL k kR ∧ |x| ≤ 3L`, strictly `x`-increasing going CCW),
3. right exterior (`3L < x`, containing `kR`),
4. upper chain `isUpper` (`CycOrder kR k kL ∧ |x| ≤ 3L`, strictly `x`-decreasing going CCW). -/
structure LocalChainsConfig {P : Finset Point} (C : CCWPolygon P) (i j : Fin P.card) where
  /-- Leftmost vertex index of `C` (strictly left of `Q₂`). -/
  kL : Fin P.card
  /-- Rightmost vertex index of `C` (strictly right of `Q₂`). -/
  kR : Fin P.card
  /-- `u + v = 0` (midpoint is the origin). -/
  mid_zero : C.pt i + C.pt j = 0
  /-- `L = dist (C.pt i) (C.pt j) > 0`. -/
  L_pos : 0 < dist (C.pt i) (C.pt j)
  /-- Strip containment in `Q₂`. -/
  strip : ∀ z ∈ convexHull ℝ (P : Set Point),
    |z 0| ≤ 3 * dist (C.pt i) (C.pt j) → |z 1| ≤ (12 / 17 : ℝ) * dist (C.pt i) (C.pt j)
  /-- `kL` minimizes `x` across `P`. -/
  kL_min : ∀ k : Fin P.card, (C.pt kL) 0 ≤ (C.pt k) 0
  /-- `kR` maximizes `x` across `P`. -/
  kR_max : ∀ k : Fin P.card, (C.pt k) 0 ≤ (C.pt kR) 0
  /-- `kL` lies strictly left of `Q₂`. -/
  kL_left : (C.pt kL) 0 < -3 * dist (C.pt i) (C.pt j)
  /-- `kR` lies strictly right of `Q₂`. -/
  kR_right : 3 * dist (C.pt i) (C.pt j) < (C.pt kR) 0
  /-- `u` and `v` lie on opposite local chains (`isUpper` vs `isLower`). -/
  uv_opposite :
    (CycOrder kR i kL ∧ CycOrder kL j kR) ∨ (CycOrder kL i kR ∧ CycOrder kR j kL)

namespace LocalChainsConfig

variable {P : Finset Point} {C : CCWPolygon P} {i j : Fin P.card}

/-- Scale parameter `L = |uv|`. -/
noncomputable def L (_ : LocalChainsConfig C i j) : ℝ := dist (C.pt i) (C.pt j)

theorem L_eq (cfg : LocalChainsConfig C i j) : cfg.L = dist (C.pt i) (C.pt j) := by rfl

theorem L_pos' (cfg : LocalChainsConfig C i j) : 0 < cfg.L := cfg.L_pos

theorem kL_ne_kR (cfg : LocalChainsConfig C i j) : cfg.kL ≠ cfg.kR := by
  intro h
  have h1 := cfg.kL_left
  have h2 := cfg.kR_right
  have hL := cfg.L_pos
  rw [h] at h1; linarith

theorem u_abs_x_le (cfg : LocalChainsConfig C i j) : |(C.pt i) 0| ≤ cfg.L / 2 := by
  have hmid := congrArg (fun p : Point ↦ p 0) cfg.mid_zero
  simp only [PiLp.add_apply, PiLp.zero_apply] at hmid
  have h1 := abs_sub_zero_le_dist (C.pt i) (C.pt j)
  have h2 : (C.pt i) 0 - (C.pt j) 0 = 2 * (C.pt i) 0 := by linarith
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  rw [cfg.L_eq]; linarith

theorem v_abs_x_le (cfg : LocalChainsConfig C i j) : |(C.pt j) 0| ≤ cfg.L / 2 := by
  have hmid := congrArg (fun p : Point ↦ p 0) cfg.mid_zero
  simp only [PiLp.add_apply, PiLp.zero_apply] at hmid
  have hjeq : (C.pt j) 0 = -(C.pt i) 0 := by linarith
  rw [hjeq, abs_neg]; exact cfg.u_abs_x_le

theorem u_abs_y_le (cfg : LocalChainsConfig C i j) : |(C.pt i) 1| ≤ cfg.L / 2 := by
  have hmid := congrArg (fun p : Point ↦ p 1) cfg.mid_zero
  simp only [PiLp.add_apply, PiLp.zero_apply] at hmid
  have h1 := abs_sub_one_le_dist (C.pt i) (C.pt j)
  have h2 : (C.pt i) 1 - (C.pt j) 1 = 2 * (C.pt i) 1 := by linarith
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  rw [cfg.L_eq]; linarith

theorem v_abs_y_le (cfg : LocalChainsConfig C i j) : |(C.pt j) 1| ≤ cfg.L / 2 := by
  have hmid := congrArg (fun p : Point ↦ p 1) cfg.mid_zero
  simp only [PiLp.add_apply, PiLp.zero_apply] at hmid
  have hjeq : (C.pt j) 1 = -(C.pt i) 1 := by linarith
  rw [hjeq, abs_neg]; exact cfg.u_abs_y_le

/-- Vertices of the lower chain inside `Q₂`. -/
def isLower (cfg : LocalChainsConfig C i j) (k : Fin P.card) : Prop :=
  CycOrder cfg.kL k cfg.kR ∧ |(C.pt k) 0| ≤ 3 * cfg.L

/-- Vertices of the upper chain inside `Q₂`. -/
def isUpper (cfg : LocalChainsConfig C i j) (k : Fin P.card) : Prop :=
  CycOrder cfg.kR k cfg.kL ∧ |(C.pt k) 0| ≤ 3 * cfg.L

theorem isLower_iff (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    cfg.isLower k ↔ CycOrder cfg.kL k cfg.kR ∧ |(C.pt k) 0| ≤ 3 * cfg.L := by rfl

theorem isUpper_iff (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    cfg.isUpper k ↔ CycOrder cfg.kR k cfg.kL ∧ |(C.pt k) 0| ≤ 3 * cfg.L := by rfl

theorem isLower_cycOrder (cfg : LocalChainsConfig C i j) {k : Fin P.card} (h : cfg.isLower k) :
    CycOrder cfg.kL k cfg.kR := h.1

theorem isLower_abs_x (cfg : LocalChainsConfig C i j) {k : Fin P.card} (h : cfg.isLower k) :
    |(C.pt k) 0| ≤ 3 * cfg.L := h.2

theorem isUpper_cycOrder (cfg : LocalChainsConfig C i j) {k : Fin P.card} (h : cfg.isUpper k) :
    CycOrder cfg.kR k cfg.kL := h.1

theorem isUpper_abs_x (cfg : LocalChainsConfig C i j) {k : Fin P.card} (h : cfg.isUpper k) :
    |(C.pt k) 0| ≤ 3 * cfg.L := h.2

/-- Vertices in `Q₂` (`|x| ≤ 3L`) automatically satisfy `|y| ≤ 12/17 * L`. -/
theorem abs_y_le_of_abs_x_le (cfg : LocalChainsConfig C i j) (k : Fin P.card)
    (hx : |(C.pt k) 0| ≤ 3 * cfg.L) : |(C.pt k) 1| ≤ (12 / 17 : ℝ) * cfg.L :=
  cfg.strip (C.pt k) (subset_convexHull ℝ (P : Set Point) (C.pt_mem k)) hx

/-- Every vertex in `Q₂` belongs to either `isLower` or `isUpper`. -/
theorem mem_Q2_isLower_or_isUpper (cfg : LocalChainsConfig C i j) (k : Fin P.card)
    (hx : |(C.pt k) 0| ≤ 3 * cfg.L) : cfg.isLower k ∨ cfg.isUpper k := by
  have hkL : k ≠ cfg.kL := by
    intro h; subst h; rw [abs_le] at hx; linarith [cfg.kL_left, cfg.L_eq]
  have hkR : k ≠ cfg.kR := by
    intro h; subst h; rw [abs_le] at hx; linarith [cfg.kR_right, cfg.L_eq]
  rcases cycOrder_or_swap (Ne.symm hkL) cfg.kL_ne_kR hkR with h | h
  · left; exact ⟨h, hx⟩
  · right; exact ⟨h.cycle, hx⟩

/-- `isLower` and `isUpper` are disjoint. -/
theorem not_isLower_and_isUpper (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    ¬ (cfg.isLower k ∧ cfg.isUpper k) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  exact h1.asymm h2.cycle.cycle

private lemma coord_x_affine (a b : Point) (t : ℝ) :
    (AffineMap.lineMap a b t) 0 = (1 - t) * a 0 + t * b 0 := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma neg_coord_x_affine (a b : Point) (t : ℝ) :
    -((AffineMap.lineMap a b t) 0) = (1 - t) * -(a 0) + t * -(b 0) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Weak `x`-monotonicity along the lower arc `ccwHullPath kL kR`. -/
theorem lower_arc_x_mono (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (h1 : CycOrder cfg.kL a b) (h2 : CycOrder cfg.kL b cfg.kR) :
    (C.pt a) 0 ≤ (C.pt b) 0 := by
  by_contra hgt
  push Not at hgt
  let t := ((C.pt a) 0 + (C.pt b) 0) / 2
  have h1' : (C.pt cfg.kL) 0 ≤ t :=
    (lt_of_le_of_lt (cfg.kL_min b) (by dsimp [t]; linarith)).le
  have h2' : t < (C.pt a) 0 := by dsimp [t]; linarith
  have h3' : (C.pt b) 0 ≤ t := by dsimp [t]; linarith
  have h4' : t < (C.pt cfg.kR) 0 := lt_of_lt_of_le (by dsimp [t]; linarith) (cfg.kR_max a)
  exact C.not_interleave_linear (f := fun p ↦ p 0) coord_x_affine t h1' h3' h2' h4'
    ⟨h1, h2.cycle⟩

/-- Weak `x`-antitonicity along the upper arc `ccwHullPath kR kL`. -/
theorem upper_arc_x_anti (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (h1 : CycOrder cfg.kR a b) (h2 : CycOrder cfg.kR b cfg.kL) :
    (C.pt b) 0 ≤ (C.pt a) 0 := by
  by_contra hgt
  push Not at hgt
  let t := ((C.pt a) 0 + (C.pt b) 0) / 2
  have h1' : -((C.pt cfg.kR) 0) ≤ -t := by dsimp [t]; linarith [cfg.kR_max b]
  have h2' : -t < -((C.pt a) 0) := by dsimp [t]; linarith
  have h3' : -((C.pt b) 0) ≤ -t := by dsimp [t]; linarith
  have h4' : -t < -((C.pt cfg.kL) 0) := by dsimp [t]; linarith [cfg.kL_min a]
  exact C.not_interleave_linear (f := fun p ↦ -(p 0)) neg_coord_x_affine (-t) h1' h3' h2' h4'
    ⟨h1, h2.cycle⟩

/-- Strict `x`-monotonicity on `isLower` inside `Q₂`. -/
theorem lower_x_strictMono (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (h1 : CycOrder cfg.kL a b) (h2 : CycOrder cfg.kL b cfg.kR)
    (ha : |(C.pt a) 0| ≤ 3 * cfg.L) (hb : |(C.pt b) 0| ≤ 3 * cfg.L) :
    (C.pt a) 0 < (C.pt b) 0 := by
  refine lt_of_le_of_ne (cfg.lower_arc_x_mono h1 h2) fun heq ↦ ?_
  have ho1 : 0 < orient (C.pt cfg.kL) (C.pt a) (C.pt b) := C.orient_pos_pt h1
  have ho2 : 0 < orient (C.pt a) (C.pt b) (C.pt cfg.kR) := C.orient_pos_pt (h1.tail h2)
  rw [orient_eq, ← heq] at ho1 ho2
  have hxL : (C.pt cfg.kL) 0 < (C.pt a) 0 := by
    rw [abs_le] at ha; linarith [cfg.kL_left, cfg.L_eq]
  have hxR : (C.pt a) 0 < (C.pt cfg.kR) 0 := by
    rw [abs_le] at hb; linarith [cfg.kR_right, cfg.L_eq]
  nlinarith

/-- Strict `x`-antitonicity on `isUpper` inside `Q₂` (going CCW, i.e., right-to-left). -/
theorem upper_x_strictAnti (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (h1 : CycOrder cfg.kR a b) (h2 : CycOrder cfg.kR b cfg.kL)
    (ha : |(C.pt a) 0| ≤ 3 * cfg.L) (hb : |(C.pt b) 0| ≤ 3 * cfg.L) :
    (C.pt b) 0 < (C.pt a) 0 := by
  refine lt_of_le_of_ne (cfg.upper_arc_x_anti h1 h2) fun heq ↦ ?_
  have ho1 : 0 < orient (C.pt cfg.kR) (C.pt a) (C.pt b) := C.orient_pos_pt h1
  have ho2 : 0 < orient (C.pt a) (C.pt b) (C.pt cfg.kL) := C.orient_pos_pt (h1.tail h2)
  rw [orient_eq, ← heq] at ho1 ho2
  have hxL : (C.pt cfg.kL) 0 < (C.pt a) 0 := by
    rw [abs_le] at ha; linarith [cfg.kL_left, cfg.L_eq]
  have hxR : (C.pt a) 0 < (C.pt cfg.kR) 0 := by
    rw [abs_le] at hb; linarith [cfg.kR_right, cfg.L_eq]
  nlinarith

/-- Cyclic order on `isLower` agrees with `x`-coordinate order. -/
theorem lower_cycOrder_iff_x_lt (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isLower a) (hb : cfg.isLower b) :
    CycOrder cfg.kL a b ↔ (C.pt a) 0 < (C.pt b) 0 := by
  constructor
  · intro h; exact cfg.lower_x_strictMono h hb.1 ha.2 hb.2
  · intro hlt
    have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rcases cycOrder_or_swap ha.1.ne_ij hb.1.ne_ij hab with h | h
    · exact h
    · exfalso
      have hgt := cfg.lower_x_strictMono h ha.1 hb.2 ha.2
      linarith

/-- Cyclic order on `isUpper` agrees with reverse `x`-coordinate order. -/
theorem upper_cycOrder_iff_x_gt (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isUpper b) :
    CycOrder cfg.kR a b ↔ (C.pt b) 0 < (C.pt a) 0 := by
  constructor
  · intro h; exact cfg.upper_x_strictAnti h hb.1 ha.2 hb.2
  · intro hlt
    have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rcases cycOrder_or_swap ha.1.ne_ij hb.1.ne_ij hab with h | h
    · exact h
    · exfalso
      have hgt := cfg.upper_x_strictAnti h ha.1 hb.2 ha.2
      linarith

private lemma cycOrder_of_vals {n : ℕ} {i j k : Fin n}
    (h : (i.val < j.val ∧ j.val < k.val) ∨ (j.val < k.val ∧ k.val < i.val) ∨
      (k.val < i.val ∧ i.val < j.val)) : CycOrder i j k := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact CycOrder.of_lt h1 h2
  · exact (CycOrder.of_lt h1 h2).cycle.cycle
  · exact (CycOrder.of_lt h1 h2).cycle

/-- Helper: cyclic-order interpolation between `x` and `y` along an arc from `a`. -/
private lemma cycOrder_split_between {n : ℕ} {a x k y : Fin n}
    (hxy : CycOrder a x y) (hxk : CycOrder x k y) :
    CycOrder a x k ∧ CycOrder a k y := by
  rcases hxy.lt_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hxk.lt_cases with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    exact ⟨cycOrder_of_vals (by omega), cycOrder_of_vals (by omega)⟩

/-- Helper: `CycOrder a (cycShift x p) (cycShift x q)` for `p < q ≤ cycDist x y` when
`CycOrder a x y`. -/
private lemma cycOrder_shift_between {n : ℕ} {a x y : Fin n}
    (hxy : CycOrder a x y) {p q : ℕ} (hpq : p < q) (hq : q ≤ cycDist x y) :
    CycOrder a (cycShift x p) (cycShift x q) := by
  have hd_lt : cycDist x y < n := cycDist_lt x y
  have hp_lt : p < n := by omega
  have hq_lt : q < n := by omega
  by_cases hp0 : p = 0
  · subst hp0
    rw [cycShift_zero]
    by_cases hqy : q = cycDist x y
    · rw [hqy, cycShift_cycDist]; exact hxy
    · have hxq : CycOrder x (cycShift x q) y := by
        rw [cycOrder_iff, cycDist_cycShift x hq_lt]; omega
      exact (cycOrder_split_between hxy hxq).1
  · have hxpq : CycOrder x (cycShift x p) (cycShift x q) := by
      rw [cycOrder_iff, cycDist_cycShift x hp_lt, cycDist_cycShift x hq_lt]; omega
    by_cases hqy : q = cycDist x y
    · rw [hqy, cycShift_cycDist] at hxpq ⊢
      exact (cycOrder_split_between hxy hxpq).2
    · have hxq : CycOrder x (cycShift x q) y := by
        rw [cycOrder_iff, cycDist_cycShift x hq_lt]; omega
      have haxq : CycOrder a x (cycShift x q) := (cycOrder_split_between hxy hxq).1
      exact (cycOrder_split_between haxq hxpq).2

/-- Any subchain between two vertices of `isLower` lies inside `Q₂`, is `x`-monotone, and is
realized by a walk in the greedy triangulation of the same length. -/
theorem lower_subchain_in_Q2_and_mono (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isLower a) (hb : cfg.isLower b) :
    ∃ γ : List Point, IsStrictConvexChain γ ∧ IsXMonotone γ ∧
      γ.head? = some (C.pt a) ∧ γ.getLast? = some (C.pt b) ∧
      (∀ z ∈ γ, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) ∧
      (∀ {L : List (Sym2 Point)}, IsGreedyOrder P L →
        ∃ w : (greedyTriangulation P L).Walk (C.pt a) (C.pt b), walkLength w = chainLength γ) := by
  have hccw_case : ∀ x y : Fin P.card, cfg.isLower x → cfg.isLower y →
      (x = y ∨ CycOrder cfg.kL x y) →
      IsXMonotone (C.ccwHullPath x y) ∧
      (∀ z ∈ C.ccwHullPath x y, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) := by
    intro x y hx hy hxy
    have hmem_lower : ∀ z ∈ C.ccwHullPath x y,
        ∃ k : Fin P.card, C.pt k = z ∧ cfg.isLower k := by
      intro z hz
      rw [C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      refine ⟨k, rfl, ?_⟩
      rcases hk with rfl | rfl | hord
      · exact hx
      · exact hy
      · rcases hxy with rfl | hordxy
        · exact (hord.ne_ik rfl).elim
        · obtain ⟨hk1, hk2⟩ := cycOrder_split_between hordxy hord
          have hkR : CycOrder cfg.kL k cfg.kR := hk2.trans_right hy.1
          have h1 := cfg.lower_arc_x_mono hk1 hkR
          have h2 := cfg.lower_arc_x_mono hk2 hy.1
          refine ⟨hkR, abs_le.mpr ⟨?_, ?_⟩⟩
          · linarith [(abs_le.mp hx.2).1]
          · linarith [(abs_le.mp hy.2).2]
    refine ⟨(isXMonotone_iff _).mpr (Or.inl ?_), fun z hz ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [C.ccwHullPath_eq, List.length_map, List.length_range] at hp hq
      simp only [C.ccwHullPath_eq, List.getElem_map, List.getElem_range]
      rcases hxy with rfl | hordxy
      · simp at hp hq; omega
      · have hkq : cfg.isLower (cycShift x q) := by
          obtain ⟨k, hkeq, hk⟩ := hmem_lower _ (by
            rw [C.ccwHullPath_eq, List.mem_map]; exact ⟨q, List.mem_range.mpr hq, rfl⟩)
          rwa [C.pt_injective hkeq] at hk
        have hord_pq : CycOrder cfg.kL (cycShift x p) (cycShift x q) :=
          cycOrder_shift_between hordxy hpq (by omega)
        exact cfg.lower_arc_x_mono hord_pq hkq.1
    · obtain ⟨k, rfl, hk⟩ := hmem_lower z hz
      exact ⟨hk.2, cfg.abs_y_le_of_abs_x_le k hk.2⟩
  by_cases hab : a = b
  · obtain ⟨hm, hrect⟩ := hccw_case a b ha hb (Or.inl hab)
    exact ⟨C.ccwHullPath a b, C.ccwHullPath_isStrictConvexChain a b, hm,
      C.ccwHullPath_head? a b, C.ccwHullPath_getLast? a b, hrect,
      fun hL ↦ ⟨C.ccwHullWalk hL a b, C.walkLength_ccwHullWalk hL a b⟩⟩
  · rcases cycOrder_or_swap ha.1.ne_ij hb.1.ne_ij hab with hord | hord
    · obtain ⟨hm, hrect⟩ := hccw_case a b ha hb (Or.inr hord)
      exact ⟨C.ccwHullPath a b, C.ccwHullPath_isStrictConvexChain a b, hm,
        C.ccwHullPath_head? a b, C.ccwHullPath_getLast? a b, hrect,
        fun hL ↦ ⟨C.ccwHullWalk hL a b, C.walkLength_ccwHullWalk hL a b⟩⟩
    · obtain ⟨hm, hrect⟩ := hccw_case b a hb ha (Or.inr hord)
      refine ⟨C.cwHullPath a b, C.cwHullPath_isStrictConvexChain a b, ?_,
        C.cwHullPath_head? a b, C.cwHullPath_getLast? a b, ?_,
        fun hL ↦ ⟨C.cwHullWalk hL a b, C.walkLength_cwHullWalk hL a b⟩⟩
      · rw [isXMonotone_iff] at hm ⊢
        rw [C.cwHullPath_eq]
        rcases hm with hinc | hdec
        · exact Or.inr (List.pairwise_reverse.mpr hinc)
        · exact Or.inl (List.pairwise_reverse.mpr hdec)
      · intro z hz
        rw [C.cwHullPath_eq, List.mem_reverse] at hz
        exact hrect z hz

/-- Any subchain between two vertices of `isUpper` lies inside `Q₂`, is `x`-monotone, and is
realized by a walk in the greedy triangulation of the same length. -/
theorem upper_subchain_in_Q2_and_mono (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isUpper b) :
    ∃ γ : List Point, IsStrictConvexChain γ ∧ IsXMonotone γ ∧
      γ.head? = some (C.pt a) ∧ γ.getLast? = some (C.pt b) ∧
      (∀ z ∈ γ, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) ∧
      (∀ {L : List (Sym2 Point)}, IsGreedyOrder P L →
        ∃ w : (greedyTriangulation P L).Walk (C.pt a) (C.pt b), walkLength w = chainLength γ) := by
  have hccw_case : ∀ x y : Fin P.card, cfg.isUpper x → cfg.isUpper y →
      (x = y ∨ CycOrder cfg.kR x y) →
      IsXMonotone (C.ccwHullPath x y) ∧
      (∀ z ∈ C.ccwHullPath x y, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) := by
    intro x y hx hy hxy
    have hmem_upper : ∀ z ∈ C.ccwHullPath x y,
        ∃ k : Fin P.card, C.pt k = z ∧ cfg.isUpper k := by
      intro z hz
      rw [C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      refine ⟨k, rfl, ?_⟩
      rcases hk with rfl | rfl | hord
      · exact hx
      · exact hy
      · rcases hxy with rfl | hordxy
        · exact (hord.ne_ik rfl).elim
        · obtain ⟨hk1, hk2⟩ := cycOrder_split_between hordxy hord
          have hkL : CycOrder cfg.kR k cfg.kL := hk2.trans_right hy.1
          have h1 := cfg.upper_arc_x_anti hk1 hkL
          have h2 := cfg.upper_arc_x_anti hk2 hy.1
          refine ⟨hkL, abs_le.mpr ⟨?_, ?_⟩⟩
          · linarith [(abs_le.mp hy.2).1]
          · linarith [(abs_le.mp hx.2).2]
    refine ⟨(isXMonotone_iff _).mpr (Or.inr ?_), fun z hz ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [C.ccwHullPath_eq, List.length_map, List.length_range] at hp hq
      simp only [C.ccwHullPath_eq, List.getElem_map, List.getElem_range]
      rcases hxy with rfl | hordxy
      · simp at hp hq; omega
      · have hkq : cfg.isUpper (cycShift x q) := by
          obtain ⟨k, hkeq, hk⟩ := hmem_upper _ (by
            rw [C.ccwHullPath_eq, List.mem_map]; exact ⟨q, List.mem_range.mpr hq, rfl⟩)
          rwa [C.pt_injective hkeq] at hk
        have hord_pq : CycOrder cfg.kR (cycShift x p) (cycShift x q) :=
          cycOrder_shift_between hordxy hpq (by omega)
        exact cfg.upper_arc_x_anti hord_pq hkq.1
    · obtain ⟨k, rfl, hk⟩ := hmem_upper z hz
      exact ⟨hk.2, cfg.abs_y_le_of_abs_x_le k hk.2⟩
  by_cases hab : a = b
  · obtain ⟨hm, hrect⟩ := hccw_case a b ha hb (Or.inl hab)
    exact ⟨C.ccwHullPath a b, C.ccwHullPath_isStrictConvexChain a b, hm,
      C.ccwHullPath_head? a b, C.ccwHullPath_getLast? a b, hrect,
      fun hL ↦ ⟨C.ccwHullWalk hL a b, C.walkLength_ccwHullWalk hL a b⟩⟩
  · rcases cycOrder_or_swap ha.1.ne_ij hb.1.ne_ij hab with hord | hord
    · obtain ⟨hm, hrect⟩ := hccw_case a b ha hb (Or.inr hord)
      exact ⟨C.ccwHullPath a b, C.ccwHullPath_isStrictConvexChain a b, hm,
        C.ccwHullPath_head? a b, C.ccwHullPath_getLast? a b, hrect,
        fun hL ↦ ⟨C.ccwHullWalk hL a b, C.walkLength_ccwHullWalk hL a b⟩⟩
    · obtain ⟨hm, hrect⟩ := hccw_case b a hb ha (Or.inr hord)
      refine ⟨C.cwHullPath a b, C.cwHullPath_isStrictConvexChain a b, ?_,
        C.cwHullPath_head? a b, C.cwHullPath_getLast? a b, ?_,
        fun hL ↦ ⟨C.cwHullWalk hL a b, C.walkLength_cwHullWalk hL a b⟩⟩
      · rw [isXMonotone_iff] at hm ⊢
        rw [C.cwHullPath_eq]
        rcases hm with hinc | hdec
        · exact Or.inr (List.pairwise_reverse.mpr hinc)
        · exact Or.inl (List.pairwise_reverse.mpr hdec)
      · intro z hz
        rw [C.cwHullPath_eq, List.mem_reverse] at hz
        exact hrect z hz

/-- Both the lower and upper arcs of `∂ch(P)` intersect both short sides `x = -3L` and `x = 3L`
of `Q₂`. -/
theorem arcs_meet_short_sides (cfg : LocalChainsConfig C i j) :
    (∃ k : Fin P.card, (k = cfg.kL ∨ CycOrder cfg.kL k cfg.kR) ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
        p 0 = -3 * cfg.L ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L) ∧
    (∃ k : Fin P.card, (k = cfg.kL ∨ CycOrder cfg.kL k cfg.kR) ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
        p 0 = 3 * cfg.L ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L) ∧
    (∃ k : Fin P.card, (k = cfg.kR ∨ CycOrder cfg.kR k cfg.kL) ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
        p 0 = 3 * cfg.L ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L) ∧
    (∃ k : Fin P.card, (k = cfg.kR ∨ CycOrder cfg.kR k cfg.kL) ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
        p 0 = -3 * cfg.L ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L) := by
  have hcross_up : ∀ (a b : Fin P.card) (c : ℝ), (C.pt a) 0 < c → c < (C.pt b) 0 →
      |c| ≤ 3 * cfg.L →
      ∃ k : Fin P.card, (k = a ∨ CycOrder a k b) ∧
        ∃ t ∈ Icc (0 : ℝ) 1,
          let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
          p 0 = c ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L := by
    intro a b c ha hb hc
    let S := (Finset.range (cycDist a b + 1)).filter (fun s ↦ c ≤ (C.pt (cycShift a s)) 0)
    have hSne : S.Nonempty := ⟨cycDist a b, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [cycShift_cycDist]; exact hb.le⟩⟩
    set s₀ := S.min' hSne with hs₀_def
    have hs₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hs₀_pos : 0 < s₀ := by
      by_contra h0
      have heq : s₀ = 0 := by omega
      have h2 := hs₀_mem.2
      rw [← hs₀_def, heq, cycShift_zero] at h2; linarith
    have hprev_lt : (C.pt (cycShift a (s₀ - 1))) 0 < c := by
      by_contra hge
      push Not at hge
      have hmem : s₀ - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hs₀_mem.1; omega), hge⟩
      have hle := Finset.min'_le S (s₀ - 1) hmem
      omega
    set k := cycShift a (s₀ - 1)
    have hk_next : cycNext k = cycShift a s₀ := by
      dsimp [k]; rw [← cycShift_succ, Nat.sub_add_cancel hs₀_pos]
    have hk_arc : k = a ∨ CycOrder a k b := by
      by_cases hs1 : s₀ - 1 = 0
      · left; dsimp [k]; rw [hs1, cycShift_zero]
      · right
        have h1 := Finset.mem_range.mp hs₀_mem.1
        have hlt : s₀ - 1 < P.card := lt_trans (by omega) (cycDist_lt a b)
        rw [cycOrder_iff, cycDist_cycShift a hlt]; omega
    have hcx2 : c ≤ (C.pt (cycNext k)) 0 := by rw [hk_next]; exact hs₀_mem.2
    have hx_lt : (C.pt k) 0 < (C.pt (cycNext k)) 0 := lt_of_lt_of_le hprev_lt hcx2
    set t := (c - (C.pt k) 0) / ((C.pt (cycNext k)) 0 - (C.pt k) 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp0 : (AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t) 0 = c := by
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      have hne : (C.pt (cycNext k)) 0 - (C.pt k) 0 ≠ 0 := by linarith
      field_simp [hne]; ring
    refine ⟨k, hk_arc, t, ⟨ht0, ht1⟩, hp0, ?_⟩
    have hp_mem : AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t ∈
        convexHull ℝ (P : Set Point) :=
      (convex_convexHull ℝ (P : Set Point)).lineMap_mem
        (subset_convexHull ℝ _ (C.pt_mem k))
        (subset_convexHull ℝ _ (C.pt_mem (cycNext k))) ⟨ht0, ht1⟩
    exact cfg.strip _ hp_mem (by rw [hp0]; exact hc)
  have hcross_dn : ∀ (a b : Fin P.card) (c : ℝ), c < (C.pt a) 0 → (C.pt b) 0 < c →
      |c| ≤ 3 * cfg.L →
      ∃ k : Fin P.card, (k = a ∨ CycOrder a k b) ∧
        ∃ t ∈ Icc (0 : ℝ) 1,
          let p := AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t
          p 0 = c ∧ |p 1| ≤ (12 / 17 : ℝ) * cfg.L := by
    intro a b c ha hb hc
    let S := (Finset.range (cycDist a b + 1)).filter (fun s ↦ (C.pt (cycShift a s)) 0 ≤ c)
    have hSne : S.Nonempty := ⟨cycDist a b, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [cycShift_cycDist]; exact hb.le⟩⟩
    set s₀ := S.min' hSne with hs₀_def
    have hs₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hs₀_pos : 0 < s₀ := by
      by_contra h0
      have heq : s₀ = 0 := by omega
      have h2 := hs₀_mem.2
      rw [← hs₀_def, heq, cycShift_zero] at h2; linarith
    have hprev_gt : c < (C.pt (cycShift a (s₀ - 1))) 0 := by
      by_contra hle
      push Not at hle
      have hmem : s₀ - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hs₀_mem.1; omega), hle⟩
      have hle' := Finset.min'_le S (s₀ - 1) hmem
      omega
    set k := cycShift a (s₀ - 1)
    have hk_next : cycNext k = cycShift a s₀ := by
      dsimp [k]; rw [← cycShift_succ, Nat.sub_add_cancel hs₀_pos]
    have hk_arc : k = a ∨ CycOrder a k b := by
      by_cases hs1 : s₀ - 1 = 0
      · left; dsimp [k]; rw [hs1, cycShift_zero]
      · right
        have h1 := Finset.mem_range.mp hs₀_mem.1
        have hlt : s₀ - 1 < P.card := lt_trans (by omega) (cycDist_lt a b)
        rw [cycOrder_iff, cycDist_cycShift a hlt]; omega
    have hx2c : (C.pt (cycNext k)) 0 ≤ c := by rw [hk_next]; exact hs₀_mem.2
    have hx_gt : (C.pt (cycNext k)) 0 < (C.pt k) 0 := lt_of_le_of_lt hx2c hprev_gt
    set t := ((C.pt k) 0 - c) / ((C.pt k) 0 - (C.pt (cycNext k)) 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp0 : (AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t) 0 = c := by
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      have hne : (C.pt k) 0 - (C.pt (cycNext k)) 0 ≠ 0 := by linarith
      field_simp [hne]; ring
    refine ⟨k, hk_arc, t, ⟨ht0, ht1⟩, hp0, ?_⟩
    have hp_mem : AffineMap.lineMap (C.pt k) (C.pt (cycNext k)) t ∈
        convexHull ℝ (P : Set Point) :=
      (convex_convexHull ℝ (P : Set Point)).lineMap_mem
        (subset_convexHull ℝ _ (C.pt_mem k))
        (subset_convexHull ℝ _ (C.pt_mem (cycNext k))) ⟨ht0, ht1⟩
    exact cfg.strip _ hp_mem (by rw [hp0]; exact hc)
  have hL := cfg.L_pos
  have hLeq := cfg.L_eq
  have habs_neg : |-3 * cfg.L| ≤ 3 * cfg.L := by
    rw [abs_of_neg (by linarith)]; linarith
  have habs_pos : |3 * cfg.L| ≤ 3 * cfg.L := by
    rw [abs_of_pos (by linarith)]
  refine ⟨hcross_up cfg.kL cfg.kR (-3 * cfg.L) (by linarith [cfg.kL_left])
      (by linarith [cfg.kR_right]) habs_neg,
    hcross_up cfg.kL cfg.kR (3 * cfg.L) (by linarith [cfg.kL_left])
      (by linarith [cfg.kR_right]) habs_pos,
    hcross_dn cfg.kR cfg.kL (3 * cfg.L) (by linarith [cfg.kR_right])
      (by linarith [cfg.kL_left]) habs_pos,
    hcross_dn cfg.kR cfg.kL (-3 * cfg.L) (by linarith [cfg.kR_right])
      (by linarith [cfg.kL_left]) habs_neg⟩

/-- Reflect a `LocalChainsConfig` vertically via `reflectY`, swapping `isUpper` and `isLower`. -/
noncomputable def reflectYConfig (cfg : LocalChainsConfig C i j) :
    let hcard := Finset.card_image_of_injective P reflectY_injective
    let i' : Fin (P.image reflectY).card := Fin.cast hcard.symm (Fin.rev i)
    let j' : Fin (P.image reflectY).card := Fin.cast hcard.symm (Fin.rev j)
    LocalChainsConfig C.mapReflectY i' j' := by
  classical
  set hcard := Finset.card_image_of_injective P reflectY_injective
  let fIdx : Fin P.card → Fin (P.image reflectY).card := fun k ↦ Fin.cast hcard.symm (Fin.rev k)
  have hfpt : ∀ k : Fin P.card, C.mapReflectY.pt (fIdx k) = reflectY (C.pt k) := by
    intro k; rw [C.mapReflectY_pt]; simp [fIdx]
  have hdist_eq : dist (C.mapReflectY.pt (fIdx i)) (C.mapReflectY.pt (fIdx j)) =
      dist (C.pt i) (C.pt j) := by
    rw [hfpt i, hfpt j, dist_reflectY]
  have hord_rev : ∀ a b c : Fin P.card, CycOrder a b c →
      CycOrder (fIdx a) (fIdx c) (fIdx b) := fun a b c h ↦
    cycOrder_finCast hcard.symm (cycOrder_rev h)
  refine
    { kL := fIdx cfg.kL
      kR := fIdx cfg.kR
      mid_zero := by
        rw [hfpt i, hfpt j]
        refine point_ext ?_ ?_
        · have h := congrArg (fun p : Point ↦ p 0) cfg.mid_zero
          simp only [PiLp.add_apply, PiLp.zero_apply, reflectY_zero] at h ⊢; exact h
        · have h := congrArg (fun p : Point ↦ p 1) cfg.mid_zero
          simp only [PiLp.add_apply, PiLp.zero_apply, reflectY_one] at h ⊢; linarith
      L_pos := by rw [hdist_eq]; exact cfg.L_pos
      strip := by
        intro z hz hzx
        rw [Finset.coe_image, ← image_convexHull_reflectY] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        rw [hdist_eq] at hzx ⊢
        simp only [reflectY_zero, reflectY_one, abs_neg] at hzx ⊢
        exact cfg.strip p hp hzx
      kL_min := by
        intro k
        let k0 : Fin P.card := Fin.rev (Fin.cast hcard k)
        have hk : C.mapReflectY.pt k = reflectY (C.pt k0) := C.mapReflectY_pt k
        rw [hfpt cfg.kL, hk, reflectY_zero, reflectY_zero]
        exact cfg.kL_min k0
      kR_max := by
        intro k
        let k0 : Fin P.card := Fin.rev (Fin.cast hcard k)
        have hk : C.mapReflectY.pt k = reflectY (C.pt k0) := C.mapReflectY_pt k
        rw [hfpt cfg.kR, hk, reflectY_zero, reflectY_zero]
        exact cfg.kR_max k0
      kL_left := by rw [hfpt cfg.kL, reflectY_zero, hdist_eq]; exact cfg.kL_left
      kR_right := by rw [hfpt cfg.kR, reflectY_zero, hdist_eq]; exact cfg.kR_right
      uv_opposite := by
        rcases cfg.uv_opposite with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right
          exact ⟨(hord_rev cfg.kR i cfg.kL h1).cycle, (hord_rev cfg.kL j cfg.kR h2).cycle⟩
        · left
          exact ⟨(hord_rev cfg.kL i cfg.kR h1).cycle, (hord_rev cfg.kR j cfg.kL h2).cycle⟩ }

theorem reflectYConfig_kL (cfg : LocalChainsConfig C i j) :
    cfg.reflectYConfig.kL =
      Fin.cast (Finset.card_image_of_injective P reflectY_injective).symm (Fin.rev cfg.kL) := by
  rfl

theorem reflectYConfig_kR (cfg : LocalChainsConfig C i j) :
    cfg.reflectYConfig.kR =
      Fin.cast (Finset.card_image_of_injective P reflectY_injective).symm (Fin.rev cfg.kR) := by
  rfl

end LocalChainsConfig

/-- **Lemma 3 (`lem:local-chains`)**: In the coordinate system of Lemma 2 outcome (2)
(`u + v = 0` and every point of `ch(P)` with `|x| ≤ 3L` satisfies `|y| ≤ 12/17 * L`), if neither
hull path from `u` to `v` has length at most `κ L`, then `P` admits a `LocalChainsConfig` whose
lower and upper chains are strictly `x`-monotone inside `Q₂`, meet both short sides of `Q₂`,
partition `P ∩ Q₂`, and separate `u` from `v`. -/
theorem CCWPolygon.local_chains_of_rectangle {P : Finset Point} (C : CCWPolygon P)
    {i j : Fin P.card} (hmid : C.pt i + C.pt j = 0)
    (hstrip : ∀ z ∈ convexHull ℝ (P : Set Point),
      |z 0| ≤ 3 * dist (C.pt i) (C.pt j) → |z 1| ≤ (12 / 17 : ℝ) * dist (C.pt i) (C.pt j))
    (hccw_gt : kappaGT * dist (C.pt i) (C.pt j) < chainLength (C.ccwHullPath i j))
    (hcw_gt : kappaGT * dist (C.pt i) (C.pt j) < chainLength (C.cwHullPath i j)) :
    Nonempty (LocalChainsConfig C i j) := by
  set u := C.pt i
  set v := C.pt j
  set L := dist u v
  have hij : i ≠ j := by
    intro h; subst h
    have hp : C.ccwHullPath i i = [C.pt i] := by simp [C.ccwHullPath_eq, cycShift_zero]
    rw [hp, chainLength_singleton] at hccw_gt
    have hL0 : L = 0 := dist_self (C.pt i)
    rw [hL0, mul_zero] at hccw_gt
    exact lt_irrefl 0 hccw_gt
  have hL_pos : 0 < L := dist_pos.mpr fun h ↦ hij (C.pt_injective h)
  have hu_x : |u 0| ≤ L / 2 := by
    have hm := congrArg (fun p : Point ↦ p 0) hmid
    simp only [PiLp.add_apply, PiLp.zero_apply] at hm
    have h1 := abs_sub_zero_le_dist u v
    have h2 : u 0 - v 0 = 2 * u 0 := by linarith
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have hv_x : |v 0| ≤ L / 2 := by
    have hm := congrArg (fun p : Point ↦ p 0) hmid
    simp only [PiLp.add_apply, PiLp.zero_apply] at hm
    have hveq : v 0 = -u 0 := by linarith
    rw [hveq, abs_neg]; exact hu_x
  have hfin_ne : (Finset.univ : Finset (Fin P.card)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨kL, _, hkL_min⟩ := Finset.exists_min_image Finset.univ (fun k ↦ (C.pt k) 0) hfin_ne
  obtain ⟨kR, _, hkR_max⟩ := Finset.exists_max_image Finset.univ (fun k ↦ (C.pt k) 0) hfin_ne
  have hx_aff : ∀ (a b : Point) (t : ℝ),
      (AffineMap.lineMap a b t) 0 = (1 - t) * a 0 + t * b 0 := fun a b t ↦ by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hnx_aff : ∀ (a b : Point) (t : ℝ),
      -((AffineMap.lineMap a b t) 0) = (1 - t) * -(a 0) + t * -(b 0) :=
    fun a b t ↦ by
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnot_in_strip : ∀ γ : List Point, IsStrictConvexChain γ →
      (∀ z ∈ γ, z ∈ (P : Set Point)) →
      (∀ z ∈ γ, |z 0| ≤ 3 * L) → ¬ (kappaGT * L < chainLength γ) := by
    intro γ hconv hP hbx hgt
    have hrect : ∀ z ∈ γ, |z 0| ≤ 3 * L ∧ |z 1| ≤ (12 / 17 : ℝ) * L := fun z hz ↦
      ⟨hbx z hz, hstrip z (subset_convexHull ℝ _ (hP z hz)) (hbx z hz)⟩
    have hper := hullPath_length_le_rect_per (b := 3) (h := 12 / 17) (L := L)
      (by norm_num) (by norm_num) hL_pos.le hconv hrect
    have hcoeff := per_Q2_coeff_lt_kappaGT
    have h4 : 4 * (3 : ℝ) * L + 4 * (12 / 17 : ℝ) * L = (252 / 17 : ℝ) * L := by ring
    nlinarith
  have hmem_P_ccw : ∀ z ∈ C.ccwHullPath i j, z ∈ (P : Set Point) := by
    intro z hz; obtain ⟨k, _, rfl⟩ := (C.mem_ccwHullPath_iff i j).mp hz; exact C.pt_mem k
  have hmem_P_cw : ∀ z ∈ C.cwHullPath i j, z ∈ (P : Set Point) := by
    intro z hz; rw [C.cwHullPath_eq, List.mem_reverse] at hz
    obtain ⟨k, _, rfl⟩ := (C.mem_ccwHullPath_iff j i).mp hz; exact C.pt_mem k
  -- Step 1: `kL` lies strictly left of `Q₂`.
  have hkL_left : (C.pt kL) 0 < -3 * L := by
    by_contra hge; push Not at hge
    have hall_lo : ∀ k : Fin P.card, -3 * L ≤ (C.pt k) 0 := fun k ↦
      le_trans hge (hkL_min k (Finset.mem_univ k))
    have hno_both : ¬ ((∃ k₁ : Fin P.card, CycOrder i k₁ j ∧ 3 * L < (C.pt k₁) 0) ∧
        (∃ k₂ : Fin P.card, CycOrder j k₂ i ∧ 3 * L < (C.pt k₂) 0)) := by
      rintro ⟨⟨k₁, h1, hx1⟩, ⟨k₂, h2, hx2⟩⟩
      have hu_le : (C.pt i) 0 ≤ 3 * L := by rw [abs_le] at hu_x; linarith
      have hv_le : (C.pt j) 0 ≤ 3 * L := by rw [abs_le] at hv_x; linarith
      exact C.not_interleave_linear (f := fun p ↦ p 0) hx_aff (3 * L) hu_le hv_le hx1 hx2 ⟨h1, h2⟩
    by_cases h1 : ∃ k₁ : Fin P.card, CycOrder i k₁ j ∧ 3 * L < (C.pt k₁) 0
    · have h2 : ∀ k₂ : Fin P.card, CycOrder j k₂ i → (C.pt k₂) 0 ≤ 3 * L := fun k₂ hord ↦ by
        by_contra hgt; push Not at hgt; exact hno_both ⟨h1, ⟨k₂, hord, hgt⟩⟩
      refine hnot_in_strip (C.cwHullPath i j) (C.cwHullPath_isStrictConvexChain i j)
        hmem_P_cw (fun z hz ↦ ?_) hcw_gt
      rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [abs_le]
      refine ⟨by linarith [hall_lo k], ?_⟩
      rcases hk with rfl | rfl | hord
      · rw [abs_le] at hv_x; linarith
      · rw [abs_le] at hu_x; linarith
      · exact h2 k hord
    · push Not at h1
      refine hnot_in_strip (C.ccwHullPath i j) (C.ccwHullPath_isStrictConvexChain i j)
        hmem_P_ccw (fun z hz ↦ ?_) hccw_gt
      obtain ⟨k, hk, rfl⟩ := (C.mem_ccwHullPath_iff i j).mp hz
      rw [abs_le]
      refine ⟨by linarith [hall_lo k], ?_⟩
      rcases hk with rfl | rfl | hord
      · rw [abs_le] at hu_x; linarith
      · rw [abs_le] at hv_x; linarith
      · exact h1 k hord
  -- Step 2: `kR` lies strictly right of `Q₂`.
  have hkR_right : 3 * L < (C.pt kR) 0 := by
    by_contra hle; push Not at hle
    have hall_hi : ∀ k : Fin P.card, (C.pt k) 0 ≤ 3 * L := fun k ↦
      le_trans (hkR_max k (Finset.mem_univ k)) hle
    have hno_both : ¬ ((∃ k₁ : Fin P.card, CycOrder i k₁ j ∧ (C.pt k₁) 0 < -3 * L) ∧
        (∃ k₂ : Fin P.card, CycOrder j k₂ i ∧ (C.pt k₂) 0 < -3 * L)) := by
      rintro ⟨⟨k₁, h1, hx1⟩, ⟨k₂, h2, hx2⟩⟩
      have hu_ge : -((C.pt i) 0) ≤ 3 * L := by rw [abs_le] at hu_x; linarith
      have hv_ge : -((C.pt j) 0) ≤ 3 * L := by rw [abs_le] at hv_x; linarith
      exact C.not_interleave_linear (f := fun p ↦ -(p 0)) hnx_aff (3 * L) hu_ge hv_ge
        (by linarith) (by linarith) ⟨h1, h2⟩
    by_cases h1 : ∃ k₁ : Fin P.card, CycOrder i k₁ j ∧ (C.pt k₁) 0 < -3 * L
    · have h2 : ∀ k₂ : Fin P.card, CycOrder j k₂ i → -3 * L ≤ (C.pt k₂) 0 := fun k₂ hord ↦ by
        by_contra hlt; push Not at hlt; exact hno_both ⟨h1, ⟨k₂, hord, hlt⟩⟩
      refine hnot_in_strip (C.cwHullPath i j) (C.cwHullPath_isStrictConvexChain i j)
        hmem_P_cw (fun z hz ↦ ?_) hcw_gt
      rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [abs_le]
      refine ⟨?_, hall_hi k⟩
      rcases hk with rfl | rfl | hord
      · rw [abs_le] at hv_x; linarith
      · rw [abs_le] at hu_x; linarith
      · linarith [h2 k hord]
    · push Not at h1
      refine hnot_in_strip (C.ccwHullPath i j) (C.ccwHullPath_isStrictConvexChain i j)
        hmem_P_ccw (fun z hz ↦ ?_) hccw_gt
      obtain ⟨k, hk, rfl⟩ := (C.mem_ccwHullPath_iff i j).mp hz
      rw [abs_le]
      refine ⟨?_, hall_hi k⟩
      rcases hk with rfl | rfl | hord
      · rw [abs_le] at hu_x; linarith
      · rw [abs_le] at hv_x; linarith
      · linarith [h1 k hord]
  -- Step 3: `u` and `v` lie on opposite arcs between `kL` and `kR`.
  have hkLR : kL ≠ kR := fun h ↦ by rw [h] at hkL_left; linarith
  have hnot_kL_i : i ≠ kL := fun h ↦ by subst h; rw [abs_le] at hu_x; linarith
  have hnot_kR_i : i ≠ kR := fun h ↦ by subst h; rw [abs_le] at hu_x; linarith
  have hnot_kL_j : j ≠ kL := fun h ↦ by subst h; rw [abs_le] at hv_x; linarith
  have hnot_kR_j : j ≠ kR := fun h ↦ by subst h; rw [abs_le] at hv_x; linarith
  have hmono_lo : ∀ a b : Fin P.card, CycOrder kL a b → CycOrder kL b kR →
      (C.pt a) 0 ≤ (C.pt b) 0 := by
    intro a b h1 h2
    by_contra hgt; push Not at hgt
    let t := ((C.pt a) 0 + (C.pt b) 0) / 2
    exact C.not_interleave_linear (f := fun p ↦ p 0) hx_aff t
      (lt_of_le_of_lt (hkL_min b (Finset.mem_univ b)) (by dsimp [t]; linarith)).le
      (by dsimp [t]; linarith) (by dsimp [t]; linarith)
      (lt_of_lt_of_le (by dsimp [t]; linarith) (hkR_max a (Finset.mem_univ a)))
      ⟨h1, h2.cycle⟩
  have hanti_hi : ∀ a b : Fin P.card, CycOrder kR a b → CycOrder kR b kL →
      (C.pt b) 0 ≤ (C.pt a) 0 := by
    intro a b h1 h2
    by_contra hgt; push Not at hgt
    let t := ((C.pt a) 0 + (C.pt b) 0) / 2
    exact C.not_interleave_linear (f := fun p ↦ -(p 0)) hnx_aff (-t)
      (by dsimp [t]; linarith [hkR_max b (Finset.mem_univ b)]) (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith [hkL_min a (Finset.mem_univ a)])
      ⟨h1, h2.cycle⟩
  have huv_opp : (CycOrder kR i kL ∧ CycOrder kL j kR) ∨ (CycOrder kL i kR ∧ CycOrder kR j kL) := by
    rcases cycOrder_or_swap (Ne.symm hnot_kL_i) hkLR hnot_kR_i with hi_lo | hi_hi <;>
      rcases cycOrder_or_swap (Ne.symm hnot_kL_j) hkLR hnot_kR_j with hj_lo | hj_hi
    · exfalso
      rcases cycOrder_or_swap (Ne.symm hnot_kL_i) (Ne.symm hnot_kL_j) hij with hij_o | hji_o
      · refine hnot_in_strip (C.ccwHullPath i j) (C.ccwHullPath_isStrictConvexChain i j)
          hmem_P_ccw (fun z hz ↦ ?_) hccw_gt
        obtain ⟨k, hk, rfl⟩ := (C.mem_ccwHullPath_iff i j).mp hz
        rcases hk with rfl | rfl | hord
        · linarith [hu_x]
        · linarith [hv_x]
        · obtain ⟨hk1, hk2⟩ := LocalChainsConfig.cycOrder_split_between hij_o hord
          have h1 := hmono_lo i k hk1 (hk2.trans_right hj_lo)
          have h2 := hmono_lo k j hk2 hj_lo
          rw [abs_le] at hu_x hv_x ⊢; constructor <;> linarith
      · refine hnot_in_strip (C.cwHullPath i j) (C.cwHullPath_isStrictConvexChain i j)
          hmem_P_cw (fun z hz ↦ ?_) hcw_gt
        rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        rcases hk with rfl | rfl | hord
        · linarith [hv_x]
        · linarith [hu_x]
        · obtain ⟨hk1, hk2⟩ := LocalChainsConfig.cycOrder_split_between hji_o hord
          have h1 := hmono_lo j k hk1 (hk2.trans_right hi_lo)
          have h2 := hmono_lo k i hk2 hi_lo
          rw [abs_le] at hu_x hv_x ⊢; constructor <;> linarith
    · exact Or.inr ⟨hi_lo, hj_hi.cycle⟩
    · exact Or.inl ⟨hi_hi.cycle, hj_lo⟩
    · exfalso
      have hi_u := hi_hi.cycle
      have hj_u := hj_hi.cycle
      rcases cycOrder_or_swap (Ne.symm hnot_kR_i) (Ne.symm hnot_kR_j) hij with hij_o | hji_o
      · refine hnot_in_strip (C.ccwHullPath i j) (C.ccwHullPath_isStrictConvexChain i j)
          hmem_P_ccw (fun z hz ↦ ?_) hccw_gt
        obtain ⟨k, hk, rfl⟩ := (C.mem_ccwHullPath_iff i j).mp hz
        rcases hk with rfl | rfl | hord
        · linarith [hu_x]
        · linarith [hv_x]
        · obtain ⟨hk1, hk2⟩ := LocalChainsConfig.cycOrder_split_between hij_o hord
          have h1 := hanti_hi i k hk1 (hk2.trans_right hj_u)
          have h2 := hanti_hi k j hk2 hj_u
          rw [abs_le] at hu_x hv_x ⊢; constructor <;> linarith
      · refine hnot_in_strip (C.cwHullPath i j) (C.cwHullPath_isStrictConvexChain i j)
          hmem_P_cw (fun z hz ↦ ?_) hcw_gt
        rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        rcases hk with rfl | rfl | hord
        · linarith [hv_x]
        · linarith [hu_x]
        · obtain ⟨hk1, hk2⟩ := LocalChainsConfig.cycOrder_split_between hji_o hord
          have h1 := hanti_hi j k hk1 (hk2.trans_right hi_u)
          have h2 := hanti_hi k i hk2 hi_u
          rw [abs_le] at hu_x hv_x ⊢; constructor <;> linarith
  exact ⟨{
    kL := kL
    kR := kR
    mid_zero := hmid
    L_pos := hL_pos
    strip := hstrip
    kL_min := fun k ↦ hkL_min k (Finset.mem_univ k)
    kR_max := fun k ↦ hkR_max k (Finset.mem_univ k)
    kL_left := hkL_left
    kR_right := hkR_right
    uv_opposite := huv_opp }⟩

end Papers.arxiv_2608_09854
