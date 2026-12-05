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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2608_09854.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Polygon Cyclic Ordering and Diagonal-Crossing Interleaving

Develops the counterclockwise cyclic representation of a finite planar point set in convex
position (`CCWPolygon`), proves its existence by algebraic slope sorting around a leftmost vertex,
establishes the equivalence between diagonal crossing and cyclic-order interleaving, and shows that
every convex-hull edge belongs to every greedy triangulation (`arXiv:2608.09854`, Sections 2 and 4).

## Main definitions

* `cycDist`, `CycOrder`, `cycNext`, `cycPrev`, `cycShift`: cyclic ordering primitives on `Fin n`.
* `CCWPolygon`: counterclockwise vertex bijection `Fin P.card ≃ P` with positive orientation on all
  cyclically ordered triples.
* `CCWPolygon.ccwHullPath`, `CCWPolygon.cwHullPath`, `CCWPolygon.ccwHullWalk`,
  `CCWPolygon.cwHullWalk`, `CCWPolygon.interiorAngle`: hull paths, walks, and interior angles.

## Main results

* `barycentric_eq_of_orient_pos`, `mem_convexHull_triple_iff_orient`: barycentric triangle
  characterization via `orient`.
* `exists_ccwPolygon`: every finite set `P` of at least 3 points in convex position admits a
  `CCWPolygon P`.
* `CCWPolygon.hullEdge_adj_greedyTriangulation`: every hull edge belongs to the greedy
  triangulation.
* `CCWPolygon.segmentsCross_iff_interleave`: diagonals cross iff their endpoints interleave in
  cyclic order.
* `CCWPolygon.not_interleave_linear`: halfplane contiguity on a convex polygon.
* `greedyTriangulation_reachable`: every greedy triangulation of a convex point set is connected.
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Barycentric orientation characterization of planar triangles -/

/-- For three points `a, b, c` with `orient a b c > 0`, any point `p` expands in barycentric
coordinates with coefficients `orient p b c / D`, `orient a p c / D`, `orient a b p / D`. -/
theorem barycentric_eq_of_orient_pos {a b c p : Point} (hD : 0 < orient a b c) :
    let D := orient a b c
    (orient p b c / D) + (orient a p c / D) + (orient a b p / D) = 1 ∧
      (orient p b c / D) • a + (orient a p c / D) • b + (orient a b p / D) • c = p := by
  have hDne : orient a b c ≠ 0 := hD.ne'
  refine ⟨?_, point_ext ?_ ?_⟩
  · field_simp [hDne]; simp only [orient_eq]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hDne]; simp only [orient_eq]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hDne]; simp only [orient_eq]; ring

/-- A planar point `p` belongs to the closed triangle `convexHull ℝ {a, b, c}` (with
`orient a b c > 0`) iff all three sub-triangle orientations are nonnegative. -/
theorem mem_convexHull_triple_iff_orient {a b c p : Point} (hD : 0 < orient a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set Point) ↔
      0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p := by
  constructor
  · intro hp
    have hside : ∀ u v w : Point, 0 ≤ orient u v w →
        ∀ q ∈ convexHull ℝ ({u, v, w} : Set Point), 0 ≤ orient u v q := by
      intro u v w h0 q hq
      have hconv : Convex ℝ {z : Point | 0 ≤ orient u v z} := by
        intro x hx y hy r s hr hs hrs
        change 0 ≤ orient u v (r • x + s • y)
        rw [orient_convex_combo_right u v x y hrs]
        exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)
      have hsub : ({u, v, w} : Set Point) ⊆ {z : Point | 0 ≤ orient u v z} := by
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · simp
        · simp
        · exact h0
      exact convexHull_min hsub hconv hq
    refine ⟨hside a b c hD.le p hp, ?_, ?_⟩
    · apply hside b c a (by rw [← orient_cycle a b c]; exact hD.le) p
      have heq : ({b, c, a} : Set Point) = {a, b, c} := by ext z; simp [or_comm, or_left_comm]
      rwa [heq]
    · apply hside c a b (by rw [orient_cycle c a b]; exact hD.le) p
      have heq : ({c, a, b} : Set Point) = {a, b, c} := by ext z; simp [or_comm, or_left_comm]
      rwa [heq]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hsum, hcomb⟩ := barycentric_eq_of_orient_pos (p := p) hD
    set α := orient p b c / orient a b c
    set β := orient a p c / orient a b c
    set γ := orient a b p / orient a b c
    have hα : 0 ≤ α := by
      dsimp [α]; rw [orient_cycle]; exact div_nonneg h2 hD.le
    have hβ : 0 ≤ β := by
      dsimp [β]; rw [orient_cycle, orient_cycle]; exact div_nonneg h3 hD.le
    have hγ : 0 ≤ γ := div_nonneg h1 hD.le
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull _ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull _ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull _ _ (by simp)
    have hconv := convex_convexHull ℝ ({a, b, c} : Set Point)
    by_cases hαβ : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith [hsum]
      have hp_eq : p = c := by
        rw [← hcomb, hα0, hβ0, hγ1, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      rw [hp_eq]; exact hc
    · have hpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hαβ)
      let t := α + β
      let q := (α / t) • a + (β / t) • b
      have hq : q ∈ convexHull ℝ ({a, b, c} : Set Point) := by
        refine hconv ha hb (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) ?_
        dsimp [t]; field_simp [hpos.ne']
      have hp_eq : t • q + γ • c = p := by
        have hq_exp : t • q = α • a + β • b := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne']
        rw [hq_exp, hcomb]
      rw [← hp_eq]
      exact hconv hq hc hpos.le hγ hsum

/-! ### Cyclic order on `Fin n` -/

/-- Counterclockwise cyclic distance from `i` to `j` in `Fin n`. -/
def cycDist {n : ℕ} (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else j.val + n - i.val

@[simp] theorem cycDist_self {n : ℕ} (i : Fin n) : cycDist i i = 0 := by
  unfold cycDist; simp

theorem cycDist_lt {n : ℕ} (i j : Fin n) : cycDist i j < n := by
  unfold cycDist; split_ifs <;> omega

theorem cycDist_eq_zero_iff {n : ℕ} (i j : Fin n) : cycDist i j = 0 ↔ i = j := by
  unfold cycDist
  constructor
  · intro h; apply Fin.ext; split_ifs at h <;> omega
  · rintro rfl; simp

theorem cycDist_pos_iff {n : ℕ} (i j : Fin n) : 0 < cycDist i j ↔ i ≠ j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cycDist_eq_zero_iff]

theorem cycDist_add_symm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    cycDist i j + cycDist j i = n := by
  have hv : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
  unfold cycDist; split_ifs <;> omega

/-- Strict counterclockwise cyclic order on three indices in `Fin n`: `j` lies strictly between
`i` and `k` going counterclockwise. -/
def CycOrder {n : ℕ} (i j k : Fin n) : Prop :=
  0 < cycDist i j ∧ cycDist i j < cycDist i k

/-- Characterization of `CycOrder` in terms of `cycDist`. -/
theorem cycOrder_iff {n : ℕ} (i j k : Fin n) :
    CycOrder i j k ↔ 0 < cycDist i j ∧ cycDist i j < cycDist i k := by rfl

/-- Three indices in `CycOrder` satisfy one of the three linear orderings. -/
theorem CycOrder.lt_cases {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) :
    (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
  unfold CycOrder cycDist at h
  by_cases hij : i.val ≤ j.val <;> by_cases hik : i.val ≤ k.val
  · simp only [hij, hik, ↓reduceIte] at h
    exact Or.inl ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
  · simp only [hij, hik, ↓reduceIte] at h
    exact Or.inr (Or.inr ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩)
  · simp only [hij, hik, ↓reduceIte] at h; omega
  · simp only [hij, hik, ↓reduceIte] at h
    exact Or.inr (Or.inl ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩)

/-- Four-element cyclic rotation from `CycOrder a b c` and `CycOrder a c d`. -/
theorem CycOrder.four_cycle {n : ℕ} {a b c d : Fin n}
    (h1 : CycOrder a b c) (h2 : CycOrder a c d) : CycOrder d a b := by
  unfold CycOrder cycDist at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem CycOrder.ne_ij {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) : i ≠ j :=
  (cycDist_pos_iff i j).mp h.1

theorem CycOrder.ne_ik {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) : i ≠ k :=
  (cycDist_pos_iff i k).mp (lt_trans h.1 h.2)

theorem CycOrder.ne_jk {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) : j ≠ k := by
  intro heq; subst heq; exact lt_irrefl _ h.2

/-- Cyclic rotation invariance of `CycOrder`. -/
theorem CycOrder.cycle {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) : CycOrder j k i := by
  unfold CycOrder cycDist at h ⊢
  split_ifs at h ⊢ <;> omega

/-- Asymmetry of `CycOrder`. -/
theorem CycOrder.asymm {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) : ¬ CycOrder i k j := by
  unfold CycOrder at h ⊢; omega

/-- Any three pairwise distinct indices in `Fin n` are cyclically ordered in one direction. -/
theorem cycOrder_or_swap {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    CycOrder i j k ∨ CycOrder i k j := by
  have h1 : 0 < cycDist i j := (cycDist_pos_iff i j).mpr hij
  have h2 : 0 < cycDist i k := (cycDist_pos_iff i k).mpr hik
  have hne : cycDist i j ≠ cycDist i k := by
    intro heq
    have hval : j.val = k.val := by unfold cycDist at heq; split_ifs at heq <;> omega
    exact hjk (Fin.ext hval)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact ⟨h1, hlt⟩
  · right; exact ⟨h2, hgt⟩

theorem CycOrder.trans_right {n : ℕ} {i j k l : Fin n}
    (h1 : CycOrder i j k) (h2 : CycOrder i k l) : CycOrder i j l :=
  ⟨h1.1, lt_trans h1.2 h2.2⟩

theorem CycOrder.tail {n : ℕ} {i j k l : Fin n}
    (h1 : CycOrder i j k) (h2 : CycOrder i k l) : CycOrder j k l := by
  unfold CycOrder cycDist at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem CycOrder.of_lt {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    CycOrder i j k := by
  unfold CycOrder cycDist
  have h1 : i.val < j.val := hij
  have h2 : j.val < k.val := hjk
  split_ifs <;> omega

/-- Cyclic shift forward by `s` steps in `Fin n`. -/
def cycShift {n : ℕ} (i : Fin n) (s : ℕ) : Fin n :=
  ⟨(i.val + s) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Next vertex index counterclockwise in `Fin n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n := cycShift i 1

/-- Previous vertex index clockwise in `Fin n`. -/
def cycPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem cycShift_val {n : ℕ} (i : Fin n) (s : ℕ) : (cycShift i s).val = (i.val + s) % n := by
  rfl

theorem cycNext_val {n : ℕ} (i : Fin n) : (cycNext i).val = (i.val + 1) % n := by rfl

theorem cycPrev_val {n : ℕ} (i : Fin n) : (cycPrev i).val = (i.val + n - 1) % n := by rfl

@[simp] theorem cycShift_zero {n : ℕ} (i : Fin n) : cycShift i 0 = i := by
  apply Fin.ext; simp [cycShift_val, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem cycShift_one {n : ℕ} (i : Fin n) : cycShift i 1 = cycNext i := by rfl

theorem cycShift_succ {n : ℕ} (i : Fin n) (s : ℕ) :
    cycShift i (s + 1) = cycNext (cycShift i s) := by
  apply Fin.ext
  simp only [cycShift_val, cycNext_val, Nat.mod_add_mod, Nat.add_assoc]

theorem cycShift_cycDist {n : ℕ} (i j : Fin n) : cycShift i (cycDist i j) = j := by
  apply Fin.ext
  rw [cycShift_val]
  unfold cycDist
  split_ifs with h
  · have h1 : i.val + (j.val - i.val) = j.val := by omega
    rw [h1, Nat.mod_eq_of_lt j.isLt]
  · have h1 : i.val + (j.val + n - i.val) = j.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem cycDist_cycShift {n : ℕ} (i : Fin n) {s : ℕ} (hs : s < n) :
    cycDist i (cycShift i s) = s := by
  unfold cycDist
  rw [cycShift_val]
  by_cases h : i.val + s < n
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
  · have hlt : i.val + s - n < n := by omega
    have hmod : (i.val + s) % n = i.val + s - n := by
      calc (i.val + s) % n = ((i.val + s - n) + n) % n := by congr 1; omega
        _ = (i.val + s - n) % n := Nat.add_mod_right _ _
        _ = i.val + s - n := Nat.mod_eq_of_lt hlt
    rw [hmod]; split_ifs <;> omega

theorem cycPrev_cycNext {n : ℕ} (i : Fin n) : cycPrev (cycNext i) = i := by
  apply Fin.ext
  rw [cycPrev_val, cycNext_val]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self]
    have h1 : 0 + n - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt i.isLt]

theorem cycNext_cycPrev {n : ℕ} (i : Fin n) : cycNext (cycPrev i) = i := by
  apply Fin.ext
  rw [cycNext_val, cycPrev_val]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases h : i.val = 0
  · have h0 : 0 + n - 1 = n - 1 := by omega
    rw [h, h0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

theorem cycDist_cycNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycDist i (cycNext i) = 1 :=
  cycDist_cycShift i (by omega)

theorem cycNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycNext i ≠ i := by
  intro h
  have := cycDist_cycNext hn i
  rw [h, cycDist_self] at this
  omega

theorem cycPrev_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycPrev i ≠ i := by
  intro h
  have h1 := congrArg cycNext h
  rw [cycNext_cycPrev] at h1
  exact cycNext_ne hn i h1.symm

theorem cycPrev_ne_cycNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycPrev i ≠ cycNext i := by
  intro h
  have h1 := cycDist_cycNext (by omega) (cycPrev i)
  rw [cycNext_cycPrev] at h1
  have h2 := cycDist_cycNext (by omega) i
  have h3 : cycDist i (cycPrev i) = n - 1 := by
    have := cycDist_add_symm (cycPrev_ne (by omega) i)
    omega
  rw [h] at h3
  omega

theorem cycOrder_cycNext_of_ne {n : ℕ} (hn : 2 ≤ n) {i k : Fin n}
    (hki : k ≠ i) (hkn : k ≠ cycNext i) : CycOrder i (cycNext i) k := by
  have hd1 : cycDist i (cycNext i) = 1 := cycDist_cycNext hn i
  have hdk : 0 < cycDist i k := (cycDist_pos_iff i k).mpr hki.symm
  have hne1 : cycDist i k ≠ 1 := by
    intro h1
    have := cycShift_cycDist i k
    rw [h1] at this
    exact hkn this.symm
  exact ⟨by omega, by omega⟩

theorem cycOrder_cycPrev_self_cycNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    CycOrder (cycPrev i) i (cycNext i) := by
  have h1 : i = cycNext (cycPrev i) := (cycNext_cycPrev i).symm
  have h2 := cycOrder_cycNext_of_ne (by omega) (i := cycPrev i) (k := cycNext i)
    (cycPrev_ne_cycNext hn i).symm
    (by rw [cycNext_cycPrev]; exact cycNext_ne (by omega) i)
  rwa [cycNext_cycPrev] at h2

/-! ### Counterclockwise convex polygon representation -/

/-- Counterclockwise cyclic representation of a finite planar point set `P` in convex position
with `3 ≤ P.card`. -/
structure CCWPolygon (P : Finset Point) where
  /-- At least three vertices. -/
  three_le : 3 ≤ P.card
  /-- Bijection from `Fin P.card` to `P`. -/
  equiv : Fin P.card ≃ P
  /-- Every cyclically ordered triple has strictly positive orientation determinant. -/
  orient_pos : ∀ i j k : Fin P.card,
    CycOrder i j k → 0 < orient (equiv i).1 (equiv j).1 (equiv k).1

namespace CCWPolygon

variable {P : Finset Point}

/-- The planar point at vertex index `i`. -/
def pt (C : CCWPolygon P) (i : Fin P.card) : Point := (C.equiv i).1

/-- Formula for `CCWPolygon.pt`. -/
theorem pt_eq (C : CCWPolygon P) (i : Fin P.card) : C.pt i = (C.equiv i).1 := by rfl

theorem pt_mem (C : CCWPolygon P) (i : Fin P.card) : C.pt i ∈ P := (C.equiv i).2

theorem pt_injective (C : CCWPolygon P) : Function.Injective C.pt := fun _ _ h ↦
  C.equiv.injective (Subtype.ext h)

theorem pt_inj (C : CCWPolygon P) {i j : Fin P.card} : C.pt i = C.pt j ↔ i = j :=
  C.pt_injective.eq_iff

theorem orient_pos_pt (C : CCWPolygon P) {i j k : Fin P.card} (h : CycOrder i j k) :
    0 < orient (C.pt i) (C.pt j) (C.pt k) :=
  C.orient_pos i j k h

/-- Inverse index of any point `p ∈ P`. -/
def idx (C : CCWPolygon P) (p : Point) (hp : p ∈ P) : Fin P.card := C.equiv.symm ⟨p, hp⟩

@[simp] theorem pt_idx (C : CCWPolygon P) {p : Point} (hp : p ∈ P) : C.pt (C.idx p hp) = p := by
  simp [pt, idx]

@[simp] theorem idx_pt (C : CCWPolygon P) (i : Fin P.card) : C.idx (C.pt i) (C.pt_mem i) = i := by
  simp [pt, idx]

/-- Every hull edge `pt i → pt (cycNext i)` keeps all vertices on its closed left side. -/
theorem orient_hullEdge_nonneg (C : CCWPolygon P) (i k : Fin P.card) :
    0 ≤ orient (C.pt i) (C.pt (cycNext i)) (C.pt k) := by
  have h3 := C.three_le
  by_cases h1 : k = i
  · subst h1; simp
  · by_cases h2 : k = cycNext i
    · subst h2; simp
    · exact (C.orient_pos_pt (cycOrder_cycNext_of_ne (by omega) h1 h2)).le

/-- Every hull edge `pt i → pt (cycNext i)` belongs to every greedy triangulation of `P`. -/
theorem hullEdge_adj_greedyTriangulation (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i : Fin P.card) :
    (greedyTriangulation P L).Adj (C.pt i) (C.pt (cycNext i)) := by
  have h3 := C.three_le
  refine mem_greedyTriangulation_of_not_cross_any hL (C.pt_mem i) (C.pt_mem (cycNext i))
    (fun h ↦ cycNext_ne (by omega) i (C.pt_injective h).symm) fun p hp q hq hpq hne ↦ ?_
  set kp := C.idx p hp
  set kq := C.idx q hq
  have hp_eq : C.pt kp = p := C.pt_idx hp
  have hq_eq : C.pt kq = q := C.pt_idx hq
  rw [← hp_eq, ← hq_eq]
  have hpos : 0 < orient (C.pt i) (C.pt (cycNext i)) (C.pt kp) ∨
      0 < orient (C.pt i) (C.pt (cycNext i)) (C.pt kq) := by
    by_cases hkp : kp = i ∨ kp = cycNext i
    · right
      have hkq1 : kq ≠ i := by
        intro hqi
        rcases hkp with hpi | hpn
        · exact hpq (by rw [← hp_eq, ← hq_eq, hpi, hqi])
        · exact hne (by rw [← hp_eq, ← hq_eq, hpn, hqi, Sym2.eq_swap])
      have hkq2 : kq ≠ cycNext i := by
        intro hqn
        rcases hkp with hpi | hpn
        · exact hne (by rw [← hp_eq, ← hq_eq, hpi, hqn])
        · exact hpq (by rw [← hp_eq, ← hq_eq, hpn, hqn])
      exact C.orient_pos_pt (cycOrder_cycNext_of_ne (by omega) hkq1 hkq2)
    · left
      push Not at hkp
      exact C.orient_pos_pt (cycOrder_cycNext_of_ne (by omega) hkp.1 hkp.2)
  exact not_segmentsCross_of_orient_nonneg (C.orient_hullEdge_nonneg i kp)
    (C.orient_hullEdge_nonneg i kq) hpos

/-- **Diagonal crossing ↔ cyclic interleaving**: for distinct chords `ij` and `kl` of a
strictly convex polygon, the segments cross iff their endpoints alternate in cyclic order. -/
theorem segmentsCross_iff_interleave (C : CCWPolygon P) {i j k l : Fin P.card}
    (hij : i ≠ j) (hkl : k ≠ l) (hne : s(i, j) ≠ s(k, l)) :
    SegmentsCross (C.pt i) (C.pt j) (C.pt k) (C.pt l) ↔
      (CycOrder i k j ∧ CycOrder j l i) ∨ (CycOrder i l j ∧ CycOrder j k i) := by
  have hneg_of_ord : ∀ a b c : Fin P.card, CycOrder a c b → orient (C.pt a) (C.pt b) (C.pt c) < 0 :=
    fun a b c h ↦ by
      have hp := C.orient_pos_pt h
      rw [orient_swap_bc] at hp; linarith
  have hpos_of_ord : ∀ a b c : Fin P.card, CycOrder b c a → 0 < orient (C.pt a) (C.pt b) (C.pt c) :=
    fun a b c h ↦ C.orient_pos_pt h.cycle.cycle
  constructor
  · intro hcross
    by_contra hno
    push Not at hno
    have hside : ∀ x : Fin P.card, x = i ∨ x = j ∨ CycOrder i x j ∨ CycOrder j x i := by
      intro x
      by_cases hxi : x = i
      · exact Or.inl hxi
      · by_cases hxj : x = j
        · exact Or.inr (Or.inl hxj)
        · rcases cycOrder_or_swap (i := i) (j := x) (k := j) (Ne.symm hxi) hij hxj with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h.cycle))
    have hne_pair : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne rfl
      · exact hne Sym2.eq_swap
    rcases hside k with hki | hkj | hk1 | hk2 <;> rcases hside l with hli | hlj | hl1 | hl2
    · exact hkl (hki.trans hli.symm)
    · exact hne_pair (Or.inl ⟨hki, hlj⟩)
    · exact not_segmentsCross_of_orient_nonpos (by rw [hki]; simp) (hneg_of_ord i j l hl1).le
        (Or.inr (hneg_of_ord i j l hl1)) hcross
    · exact not_segmentsCross_of_orient_nonneg (by rw [hki]; simp) (hpos_of_ord i j l hl2).le
        (Or.inr (hpos_of_ord i j l hl2)) hcross
    · exact hne_pair (Or.inr ⟨hkj, hli⟩)
    · exact hkl (hkj.trans hlj.symm)
    · exact not_segmentsCross_of_orient_nonpos (by rw [hkj]; simp) (hneg_of_ord i j l hl1).le
        (Or.inr (hneg_of_ord i j l hl1)) hcross
    · exact not_segmentsCross_of_orient_nonneg (by rw [hkj]; simp) (hpos_of_ord i j l hl2).le
        (Or.inr (hpos_of_ord i j l hl2)) hcross
    · exact not_segmentsCross_of_orient_nonpos (hneg_of_ord i j k hk1).le (by rw [hli]; simp)
        (Or.inl (hneg_of_ord i j k hk1)) hcross
    · exact not_segmentsCross_of_orient_nonpos (hneg_of_ord i j k hk1).le (by rw [hlj]; simp)
        (Or.inl (hneg_of_ord i j k hk1)) hcross
    · exact not_segmentsCross_of_orient_nonpos (hneg_of_ord i j k hk1).le
        (hneg_of_ord i j l hl1).le (Or.inl (hneg_of_ord i j k hk1)) hcross
    · exact hno.1 hk1 hl2
    · exact not_segmentsCross_of_orient_nonneg (hpos_of_ord i j k hk2).le (by rw [hli]; simp)
        (Or.inl (hpos_of_ord i j k hk2)) hcross
    · exact not_segmentsCross_of_orient_nonneg (hpos_of_ord i j k hk2).le (by rw [hlj]; simp)
        (Or.inl (hpos_of_ord i j k hk2)) hcross
    · exact hno.2 hl1 hk2
    · exact not_segmentsCross_of_orient_nonneg (hpos_of_ord i j k hk2).le
        (hpos_of_ord i j l hl2).le (Or.inl (hpos_of_ord i j k hk2)) hcross
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine segmentsCross_of_orient_signs ?_ ?_
      · have hc := hneg_of_ord i j k h1
        have hd := hpos_of_ord i j l h2
        nlinarith
      · have hkj : CycOrder k j l := by
          unfold CycOrder cycDist at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        have hli : CycOrder l i k := by
          unfold CycOrder cycDist at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        have ha := hpos_of_ord k l i hli
        have hb := hneg_of_ord k l j hkj
        nlinarith
    · refine (segmentsCross_of_orient_signs ?_ ?_).swap_right
      · have hc := hneg_of_ord i j l h1
        have hd := hpos_of_ord i j k h2
        nlinarith
      · have hlj : CycOrder l j k := by
          unfold CycOrder cycDist at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        have hki : CycOrder k i l := by
          unfold CycOrder cycDist at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
        have ha := hpos_of_ord l k i hki
        have hb := hneg_of_ord l k j hlj
        nlinarith

/-- The counterclockwise hull path from `C.pt i` to `C.pt j`. -/
def ccwHullPath (C : CCWPolygon P) (i j : Fin P.card) : List Point :=
  (List.range (cycDist i j + 1)).map (fun s ↦ C.pt (cycShift i s))

/-- Explicit vertex-list formula for `ccwHullPath`. -/
theorem ccwHullPath_eq (C : CCWPolygon P) (i j : Fin P.card) :
    C.ccwHullPath i j = (List.range (cycDist i j + 1)).map (fun s ↦ C.pt (cycShift i s)) := by rfl

/-- The clockwise hull path from `C.pt i` to `C.pt j` (reverse of the CCW path from `j` to `i`). -/
def cwHullPath (C : CCWPolygon P) (i j : Fin P.card) : List Point :=
  (C.ccwHullPath j i).reverse

/-- Explicit formula for `cwHullPath` as the reversal of `ccwHullPath`. -/
theorem cwHullPath_eq (C : CCWPolygon P) (i j : Fin P.card) :
    C.cwHullPath i j = (C.ccwHullPath j i).reverse := by rfl

/-- Membership characterization for `ccwHullPath`. -/
theorem mem_ccwHullPath_iff (C : CCWPolygon P) (i j : Fin P.card) {z : Point} :
    z ∈ C.ccwHullPath i j ↔
      ∃ k : Fin P.card, (k = i ∨ k = j ∨ CycOrder i k j) ∧ C.pt k = z := by
  rw [C.ccwHullPath_eq, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [List.mem_range] at hs
    refine ⟨cycShift i s, ?_, rfl⟩
    by_cases hs0 : s = 0
    · left; rw [hs0, cycShift_zero]
    · by_cases hsd : s = cycDist i j
      · right; left; rw [hsd, cycShift_cycDist]
      · right; right
        have hlt : s < P.card := lt_trans (by omega) (cycDist_lt i j)
        rw [cycOrder_iff, cycDist_cycShift i hlt]
        omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨cycDist i k, List.mem_range.mpr ?_, by rw [cycShift_cycDist]⟩
    rcases hk with rfl | rfl | hord
    · simp
    · omega
    · rw [cycOrder_iff] at hord; omega

theorem ccwHullPath_head? (C : CCWPolygon P) (i j : Fin P.card) :
    (C.ccwHullPath i j).head? = some (C.pt i) := by
  rw [C.ccwHullPath_eq, List.range_eq_range', List.range'_succ, List.map_cons, List.head?_cons,
    cycShift_zero]

theorem ccwHullPath_getLast? (C : CCWPolygon P) (i j : Fin P.card) :
    (C.ccwHullPath i j).getLast? = some (C.pt j) := by
  rw [C.ccwHullPath_eq, List.range_succ, List.map_append, List.map_singleton,
    List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, cycShift_cycDist]

theorem cwHullPath_head? (C : CCWPolygon P) (i j : Fin P.card) :
    (C.cwHullPath i j).head? = some (C.pt i) := by
  rw [C.cwHullPath_eq, List.head?_reverse, C.ccwHullPath_getLast?]

theorem cwHullPath_getLast? (C : CCWPolygon P) (i j : Fin P.card) :
    (C.cwHullPath i j).getLast? = some (C.pt j) := by
  rw [C.cwHullPath_eq, List.getLast?_reverse, C.ccwHullPath_head?]

/-- Walk in the greedy triangulation following the CCW hull path for `s` steps from `i`. -/
noncomputable def ccwStepsWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i : Fin P.card) :
    ∀ s : ℕ, (greedyTriangulation P L).Walk (C.pt i) (C.pt (cycShift i s))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by rw [cycShift_zero])
  | s + 1 =>
    (C.ccwStepsWalk hL i s).append
      (SimpleGraph.Walk.cons
        (by rw [cycShift_succ]; exact C.hullEdge_adj_greedyTriangulation hL (cycShift i s))
        SimpleGraph.Walk.nil)

private lemma chainLength_range_map_succ (f : ℕ → Point) (m : ℕ) :
    chainLength ((List.range (m + 2)).map f) =
      chainLength ((List.range (m + 1)).map f) + dist (f m) (f (m + 1)) := by
  have hcons : ∀ (l : List Point) (x : Point),
      chainLength (l ++ [x]) = match l.getLast? with
        | none => 0
        | some y => chainLength l + dist y x := by
    intro l x
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        simp only [List.cons_append, chainLength_cons_cons, List.getLast?_cons_cons] at ih ⊢
        rw [ih]
        cases hlast : (b :: t').getLast? with
        | none => simp at hlast
        | some y => simp [add_assoc]
  rw [List.range_succ, List.map_append, List.map_singleton, hcons]
  have hlast : ((List.range (m + 1)).map f).getLast? = some (f m) := by
    rw [List.range_succ, List.map_append, List.map_singleton,
      List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  rw [hlast]

/-- The walk length of `ccwStepsWalk` equals the polygonal chain length of the first `s` edges. -/
theorem walkLength_ccwStepsWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i : Fin P.card) (s : ℕ) :
    walkLength (C.ccwStepsWalk hL i s) =
      chainLength ((List.range (s + 1)).map (fun k ↦ C.pt (cycShift i k))) := by
  induction s with
  | zero =>
    simp [ccwStepsWalk]
  | succ s ih =>
    simp only [ccwStepsWalk, walkLength_append, walkLength_cons, walkLength_nil, add_zero, ih]
    rw [chainLength_range_map_succ]

/-- The CCW hull walk from `C.pt i` to `C.pt j` in the greedy triangulation. -/
noncomputable def ccwHullWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    (greedyTriangulation P L).Walk (C.pt i) (C.pt j) :=
  (C.ccwStepsWalk hL i (cycDist i j)).copy rfl (by rw [cycShift_cycDist])

/-- The CW hull walk from `C.pt i` to `C.pt j` in the greedy triangulation. -/
noncomputable def cwHullWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    (greedyTriangulation P L).Walk (C.pt i) (C.pt j) :=
  (C.ccwHullWalk hL j i).reverse

/-- Walk length of `ccwHullWalk` equals `chainLength (C.ccwHullPath i j)`. -/
theorem walkLength_ccwHullWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    walkLength (C.ccwHullWalk hL i j) = chainLength (C.ccwHullPath i j) := by
  rw [ccwHullWalk, walkLength_copy, C.walkLength_ccwStepsWalk, ccwHullPath]

/-- Walk length of `cwHullWalk` equals `chainLength (C.cwHullPath i j)`. -/
theorem walkLength_cwHullWalk (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    walkLength (C.cwHullWalk hL i j) = chainLength (C.cwHullPath i j) := by
  rw [cwHullWalk, walkLength_reverse, C.walkLength_ccwHullWalk, cwHullPath, chainLength_reverse]

/-- Graph distance in the greedy triangulation is at most the CCW hull path length. -/
theorem graphDist_le_ccwHullPath (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    graphDist (greedyTriangulation P L) (C.pt i) (C.pt j) ≤ chainLength (C.ccwHullPath i j) := by
  rw [← C.walkLength_ccwHullWalk hL i j]
  exact graphDist_le_walkLength _

/-- Graph distance in the greedy triangulation is at most the CW hull path length. -/
theorem graphDist_le_cwHullPath (C : CCWPolygon P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) (i j : Fin P.card) :
    graphDist (greedyTriangulation P L) (C.pt i) (C.pt j) ≤ chainLength (C.cwHullPath i j) := by
  rw [← C.walkLength_cwHullWalk hL i j]
  exact graphDist_le_walkLength _

/-- Interior angle `∠ v` of the convex hull at vertex `C.pt i`. -/
noncomputable def interiorAngle (C : CCWPolygon P) (i : Fin P.card) : ℝ :=
  EuclideanGeometry.angle (C.pt (cycPrev i)) (C.pt i) (C.pt (cycNext i))

/-- Formula for `CCWPolygon.interiorAngle`. -/
theorem interiorAngle_eq (C : CCWPolygon P) (i : Fin P.card) :
    C.interiorAngle i = EuclideanGeometry.angle (C.pt (cycPrev i)) (C.pt i) (C.pt (cycNext i)) := by
  rfl

/-- Vertices of a strictly convex polygon in any open/closed halfplane `{p | f p ≤ c}` form a
contiguous cyclic interval: no four vertices can alternate between the two sides. -/
theorem not_interleave_linear {f : Point → ℝ} (hf : ∀ a b t,
    f (AffineMap.lineMap a b t) = (1 - t) * f a + t * f b)
    (C : CCWPolygon P) {i j k l : Fin P.card} (c : ℝ)
    (hi : f (C.pt i) ≤ c) (hj : f (C.pt j) ≤ c)
    (hk : c < f (C.pt k)) (hl : c < f (C.pt l)) :
    ¬ (CycOrder i k j ∧ CycOrder j l i) := by
  rintro ⟨h1, h2⟩
  have hij : i ≠ j := h1.ne_ik
  have hkl : k ≠ l := by
    rintro rfl
    exact h1.asymm h2.cycle.cycle
  have hne : s(i, j) ≠ s(k, l) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hcross : SegmentsCross (C.pt i) (C.pt j) (C.pt k) (C.pt l) :=
    (C.segmentsCross_iff_interleave hij hkl hne).mpr (Or.inl ⟨h1, h2⟩)
  rcases (segmentsCross_iff _ _ _ _).mp hcross with ⟨p, hp1, hp2⟩
  rw [openSegment_eq_image_lineMap] at hp1 hp2
  rcases hp1 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hp2 with ⟨t, ⟨ht0, ht1⟩, hp⟩
  have hle : f (AffineMap.lineMap (C.pt i) (C.pt j) s) ≤ c := by
    rw [hf]; nlinarith
  have hgt : c < f (AffineMap.lineMap (C.pt k) (C.pt l) t) := by
    rw [hf]; nlinarith
  rw [hp] at hgt
  linarith

end CCWPolygon

/-! ### Existence of `CCWPolygon P` via algebraic slope sorting -/

/-- Slope of `p` relative to a leftmost-lowest anchor `p₀`, valued in `WithTop ℝ` with vertical
rays mapped to `⊤`. -/
private noncomputable def anchorSlope (p₀ p : Point) : WithTop ℝ :=
  if p 0 = p₀ 0 then ⊤ else ((p 1 - p₀ 1) / (p 0 - p₀ 0) : ℝ)

private lemma orient_pos_iff_anchorSlope_lt {p₀ a b : Point}
    (ha : p₀ 0 < a 0 ∨ (a 0 = p₀ 0 ∧ p₀ 1 < a 1))
    (hb : p₀ 0 < b 0 ∨ (b 0 = p₀ 0 ∧ p₀ 1 < b 1))
    (hne_col : orient p₀ a b ≠ 0) :
    0 < orient p₀ a b ↔ anchorSlope p₀ a < anchorSlope p₀ b := by
  unfold anchorSlope
  rcases ha with hax | ⟨hax, hay⟩ <;> rcases hb with hbx | ⟨hbx, hby⟩
  · simp only [hax.ne', hbx.ne', ↓reduceIte, WithTop.coe_lt_coe]
    have hda : 0 < a 0 - p₀ 0 := sub_pos.mpr hax
    have hdb : 0 < b 0 - p₀ 0 := sub_pos.mpr hbx
    rw [div_lt_div_iff₀ hda hdb, orient_eq]
    constructor <;> intro h <;> linarith
  · simp only [hax.ne', hbx, ↓reduceIte]
    have hpos : 0 < orient p₀ a b := by
      rw [orient_eq, hbx, sub_self, mul_zero, sub_zero]
      exact mul_pos (sub_pos.mpr hax) (sub_pos.mpr hby)
    exact ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ hpos⟩
  · simp only [hax, hbx.ne', ↓reduceIte]
    have hneg : orient p₀ a b < 0 := by
      rw [orient_eq, hax, sub_self, zero_mul, zero_sub]
      linarith [mul_pos (sub_pos.mpr hay) (sub_pos.mpr hbx)]
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h (not_lt_of_ge le_top)⟩
  · exfalso
    apply hne_col
    rw [orient_eq, hax, hbx]; ring

/-- **Existence of `CCWPolygon`**: Every finite planar point set `P` of at least 3 points in
convex position admits a counterclockwise convex polygon representation. -/
theorem exists_ccwPolygon {P : Finset Point} (hP : EuclideanGeometry.IsInConvexPosition P)
    (h3 : 3 ≤ P.card) : Nonempty (CCWPolygon P) := by
  classical
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hex_min : ∃ p₀ ∈ P, ∀ q ∈ P, p₀ 0 < q 0 ∨ (q 0 = p₀ 0 ∧ p₀ 1 ≤ q 1) := by
    let xs : Finset ℝ := P.image (fun p ↦ p 0)
    have hxs : xs.Nonempty := hne.image _
    let x₀ := xs.min' hxs
    let P₀ := P.filter (fun p ↦ p 0 = x₀)
    have hP₀ : P₀.Nonempty := by
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs)
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpx⟩⟩
    let ys : Finset ℝ := P₀.image (fun p ↦ p 1)
    have hys : ys.Nonempty := hP₀.image _
    let y₀ := ys.min' hys
    obtain ⟨p₀, hp₀, hp₀y⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys)
    obtain ⟨hp₀P, hp₀x⟩ := Finset.mem_filter.mp hp₀
    refine ⟨p₀, hp₀P, fun q hq ↦ ?_⟩
    have hle : x₀ ≤ q 0 := Finset.min'_le xs (q 0) (Finset.mem_image_of_mem _ hq)
    rcases lt_or_eq_of_le hle with hlt | heq
    · left; linarith
    · right
      refine ⟨by linarith, ?_⟩
      have hqP₀ : q ∈ P₀ := Finset.mem_filter.mpr ⟨hq, heq.symm⟩
      have hyle : y₀ ≤ q 1 := Finset.min'_le ys (q 1) (Finset.mem_image_of_mem _ hqP₀)
      linarith
  obtain ⟨p₀, hp₀P, hp₀min⟩ := hex_min
  have hp₀_strict : ∀ q ∈ P.erase p₀, p₀ 0 < q 0 ∨ (q 0 = p₀ 0 ∧ p₀ 1 < q 1) := by
    intro q hq
    obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp hq
    rcases hp₀min q hqP with h | ⟨hx, hy⟩
    · exact Or.inl h
    · refine Or.inr ⟨hx, lt_of_le_of_ne hy fun heq ↦ hqne (point_ext hx heq.symm)⟩
  let R := P.erase p₀
  let L : List Point := R.toList.mergeSort (fun a b ↦ decide (anchorSlope p₀ a ≤ anchorSlope p₀ b))
  have hperm : L.Perm R.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList R)
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ R := fun q ↦ by rw [hperm.mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun a b ↦ anchorSlope p₀ a ≤ anchorSlope p₀ b) := by
    have hp := List.pairwise_mergeSort (l := R.toList)
      (le := fun a b ↦ decide (anchorSlope p₀ a ≤ anchorSlope p₀ b))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (anchorSlope p₀ a) (anchorSlope p₀ b) with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h)
    exact hp.imp (fun h ↦ of_decide_eq_true h)
  let V : List Point := p₀ :: L
  have hV_nodup : V.Nodup := List.nodup_cons.mpr ⟨by simp [hL_mem, R], hL_nodup⟩
  have hV_mem : ∀ q, q ∈ V ↔ q ∈ P := fun q ↦ by
    simp only [V, List.mem_cons, hL_mem, R, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hq⟩); exacts [hp₀P, hq]
    · intro hq; by_cases h : q = p₀; exacts [Or.inl h, Or.inr ⟨h, hq⟩]
  have hV_len : V.length = P.card := by
    rw [List.length_cons, hperm.length_eq, Finset.length_toList, Finset.card_erase_of_mem hp₀P]
    omega
  have hV_orient_zero : ∀ {j k : Fin V.length}, 0 < j.val → j < k →
      (0 : ℝ) < orient V[0] V[j] V[k] := by
    intro j k hj hjk
    have hjL : j.val - 1 < L.length := by
      have := j.isLt; simp only [V, List.length_cons] at this; omega
    have hkL : k.val - 1 < L.length := by
      have := k.isLt; simp only [V, List.length_cons] at this; omega
    have hVj : V[j] = L[j.val - 1]'hjL := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0) with ⟨m, hm⟩
      simp [V, hm]
    have hVk : V[k] = L[k.val - 1]'hkL := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k.val ≠ 0) with ⟨m, hm⟩
      simp [V, hm]
    have hV0 : V[0] = p₀ := rfl
    rw [hV0, hVj, hVk]
    have hle : anchorSlope p₀ (L[j.val - 1]'hjL) ≤ anchorSlope p₀ (L[k.val - 1]'hkL) :=
      List.pairwise_iff_getElem.mp hL_sorted (j.val - 1) (k.val - 1) hjL hkL (by omega)
    have hmem_j : L[j.val - 1]'hjL ∈ R := (hL_mem _).mp (List.getElem_mem hjL)
    have hmem_k : L[k.val - 1]'hkL ∈ R := (hL_mem _).mp (List.getElem_mem hkL)
    have hne_jk : L[j.val - 1]'hjL ≠ L[k.val - 1]'hkL := fun heq ↦ by
      have hidx := (List.nodup_iff_injective_getElem.mp hL_nodup)
        (a₁ := ⟨j.val - 1, hjL⟩) (a₂ := ⟨k.val - 1, hkL⟩) heq
      have : j.val - 1 = k.val - 1 := congrArg Fin.val hidx
      omega
    have hcol := orient_ne_zero_of_isInConvexPosition hP hp₀P (Finset.mem_of_mem_erase hmem_j)
      (Finset.mem_of_mem_erase hmem_k) (Finset.ne_of_mem_erase hmem_j).symm
      (Finset.ne_of_mem_erase hmem_k).symm hne_jk
    have hlt : anchorSlope p₀ (L[j.val - 1]'hjL) < anchorSlope p₀ (L[k.val - 1]'hkL) := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases lt_or_gt_of_ne hcol with hneg | hpos
      · have := (orient_pos_iff_anchorSlope_lt (hp₀_strict _ hmem_k) (hp₀_strict _ hmem_j)
          (by rw [orient_swap_bc]; exact neg_ne_zero.mpr hcol)).mp
          (by rw [orient_swap_bc]; linarith)
        rw [heq] at this; exact lt_irrefl _ this
      · have := (orient_pos_iff_anchorSlope_lt (hp₀_strict _ hmem_j) (hp₀_strict _ hmem_k) hcol).mp
          hpos
        rw [heq] at this; exact lt_irrefl _ this
    exact (orient_pos_iff_anchorSlope_lt (hp₀_strict _ hmem_j) (hp₀_strict _ hmem_k) hcol).mpr hlt
  have hV_orient_lt : ∀ {i j k : Fin V.length}, i < j → j < k →
      (0 : ℝ) < orient V[i] V[j] V[k] := by
    intro i j k hij hjk
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]; exact hV_orient_zero (by omega) hjk
    · have ho_ij := hV_orient_zero (j := i) (k := j) (by omega) hij
      have ho_jk := hV_orient_zero (j := j) (k := k) (by omega) hjk
      have ho_ik := hV_orient_zero (j := i) (k := k) (by omega) (lt_trans hij hjk)
      have hne_ij : V[i] ≠ V[j] := fun h ↦ by
        have hidx := (List.nodup_iff_injective_getElem.mp hV_nodup) (a₁ := i) (a₂ := j) h
        have : i.val = j.val := congrArg Fin.val hidx
        omega
      have hne_ik : V[i] ≠ V[k] := fun h ↦ by
        have hidx := (List.nodup_iff_injective_getElem.mp hV_nodup) (a₁ := i) (a₂ := k) h
        have : i.val = k.val := congrArg Fin.val hidx
        omega
      have hne_jk : V[j] ≠ V[k] := fun h ↦ by
        have hidx := (List.nodup_iff_injective_getElem.mp hV_nodup) (a₁ := j) (a₂ := k) h
        have : j.val = k.val := congrArg Fin.val hidx
        omega
      have hne0 := orient_ne_zero_of_isInConvexPosition hP
        ((hV_mem _).mp (List.getElem_mem i.isLt))
        ((hV_mem _).mp (List.getElem_mem j.isLt))
        ((hV_mem _).mp (List.getElem_mem k.isLt)) hne_ij hne_ik hne_jk
      by_contra hle
      have hneg : orient V[i] V[j] V[k] < 0 := lt_of_le_of_ne (not_lt.mp hle) hne0
      have hmem : V[j] ∈ convexHull ℝ ({V[0], V[i], V[k]} : Set Point) := by
        rw [mem_convexHull_triple_iff_orient ho_ik]
        refine ⟨ho_ij.le, ?_, ?_⟩
        · rw [orient_swap_bc]; linarith
        · rw [orient_cycle]; exact ho_jk.le
      have hsub : ({V[0], V[i], V[k]} : Set Point) ⊆ (P : Set Point) \ {V[j]} := by
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff, mem_sdiff, Finset.mem_coe] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · refine ⟨(hV_mem _).mp (List.getElem_mem (show 0 < V.length by omega)), fun heq ↦ ?_⟩
          have hidx := (List.nodup_iff_injective_getElem.mp hV_nodup)
            (a₁ := ⟨0, by omega⟩) (a₂ := j) heq
          have : 0 = j.val := congrArg Fin.val hidx
          omega
        · exact ⟨(hV_mem _).mp (List.getElem_mem i.isLt), hne_ij⟩
        · exact ⟨(hV_mem _).mp (List.getElem_mem k.isLt), hne_jk.symm⟩
      exact EuclideanGeometry.isInConvexPosition_iff.mp hP V[j]
        ((hV_mem _).mp (List.getElem_mem j.isLt)) (convexHull_mono hsub hmem)
  let f : Fin P.card → P := fun i ↦ ⟨V[i.val]'(by omega), (hV_mem _).mp (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval : V[i.val]'(by omega) = V[j.val]'(by omega) := congrArg Subtype.val hij
    have hidx := (List.nodup_iff_injective_getElem.mp hV_nodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval
    exact Fin.ext (congrArg (fun x : Fin V.length ↦ x.val) hidx)
  let e : Fin P.card ≃ P :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨⟨h3, e, fun i j k hord ↦ ?_⟩⟩
  change 0 < orient (V[i.val]'(by omega)) (V[j.val]'(by omega)) (V[k.val]'(by omega))
  let i' : Fin V.length := ⟨i.val, by omega⟩
  let j' : Fin V.length := ⟨j.val, by omega⟩
  let k' : Fin V.length := ⟨k.val, by omega⟩
  change 0 < orient V[i'] V[j'] V[k']
  have h1 : CycOrder i j k := hord
  unfold CycOrder cycDist at h1
  by_cases hij : i.val ≤ j.val <;> by_cases hik : i.val ≤ k.val
  · simp only [hij, hik, ↓reduceIte] at h1
    exact hV_orient_lt (show i' < j' by change i.val < j.val; omega)
      (show j' < k' by change j.val < k.val; omega)
  · simp only [hij, hik, ↓reduceIte] at h1
    rw [orient_cycle, orient_cycle]
    exact hV_orient_lt (show k' < i' by change k.val < i.val; omega)
      (show i' < j' by change i.val < j.val; omega)
  · simp only [hij, hik, ↓reduceIte] at h1
    omega
  · simp only [hij, hik, ↓reduceIte] at h1
    rw [orient_cycle]
    exact hV_orient_lt (show j' < k' by change j.val < k.val; omega)
      (show k' < i' by change k.val < i.val; omega)

/-- Every greedy triangulation of a finite point set `P` in convex position is connected on `P`. -/
theorem greedyTriangulation_reachable {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) {u v : Point} (hu : u ∈ P) (hv : v ∈ P) :
    (greedyTriangulation P L).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases h3 : 3 ≤ P.card
    · obtain ⟨C⟩ := exists_ccwPolygon hP h3
      have w := C.ccwHullWalk hL (C.idx u hu) (C.idx v hv)
      rw [C.pt_idx hu, C.pt_idx hv] at w
      exact ⟨w⟩
    · have hsub : P ⊆ {u, v} := by
        have hpair : ({u, v} : Finset Point) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exacts [hu, hv]
        have hcard : ({u, v} : Finset Point).card = 2 := Finset.card_pair huv
        have hpeq : P.card = 2 := by
          have := Finset.card_le_card hpair; omega
        exact (Finset.eq_of_subset_of_card_le hpair (by omega)).symm.subset
      have hadj : (greedyTriangulation P L).Adj u v := by
        refine mem_greedyTriangulation_of_not_cross_any hL hu hv huv fun p hp q hq hpq hne ↦ ?_
        have hp2 := hsub hp
        have hq2 := hsub hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
        rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · exact (hpq rfl).elim
        · exact (hne rfl).elim
        · exact (hne Sym2.eq_swap).elim
        · exact (hpq rfl).elim
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩

end Papers.arxiv_2608_09854
