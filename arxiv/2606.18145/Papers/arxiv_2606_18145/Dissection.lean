module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18145.Code2DTTI

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Dissections, Lines, Squares, Segments, and Buffers

This file formalizes the recursive shifted-dissection geometry of Section 3 (`sec:overview`),
Lemma `lem:bufferproperties` (`main.tex:341-348`), and Lemma `crossings-cost` (`main.tex:419-424`)
of Gu–Wang–Kubica (`arXiv:2606.18145`).

## Main definitions

* `GridSpec`, `Shift`: lattice dissection parameters (`s₀ ≥ 3`, `i₀ ≥ 1`, `L = s₀ * 2^i₀`, `q ≥ 1`)
  and shift tuples `(a, b, c, d)` with `0 ≤ a, b < 2^i₀` and `0 ≤ c, d < s₀`.
* `GridLine`, `lineSites`, `lineLevel`: horizontal and vertical grid lines at spacing `s₀` and
  their shift-dependent levels (`1 ≤ lineLevel ≤ i₀`).
* `Square`, `squarePlaquettes`, `squareInterior`, `squareBoundary`, `subsquares`: recursive
  level-`i` squares (`0 ≤ i ≤ i₀`) and their four level-`(i + 1)` subsquares.
* `Segment`, `segSites`, `segInterior`, `segBuffer`, `segBuffer1`: level-`i` line segments
  (`1 ≤ i ≤ i₀`), interiors, and width-`2` (and width-`1` toric) buffers `B_T`.
* `lineCrossings`: `t(ℓ, e) = |supp e ∩ ℓ|`.

## Main results

* `card_a_lineLevel_vert_le`, `card_b_lineLevel_horiz_le`, `card_ab_lineLevel_eq_le`: exact
  shift-counting laws giving `Pr(level(ℓ) ≤ j) = 2^j / 2^i₀ = 2^j s₀ / L`.
* `buffer_disjoint_of_level_ge`, `lowerLevel_buffer_inter_subset_endPortals`,
  `card_lowerLevel_buffers_inter_le`: Lemma `lem:bufferproperties` (`main.tex:341-348`) with
  `A = 4q`, plus exact containment in the four endpoint-adjacent vertices `{1, 2, s - 2, s - 1}`.
* `sum_lineCrossings_le_two_mul_weight`: Lemma `crossings-cost` (`main.tex:419-424`),
  `∑_ℓ t(ℓ, e) ≤ 2 |e|`.
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 1. Dissection grid parameters and shifts -/

/-- Parameters of a recursive shifted dissection on an `L × L` torus with smallest square side
length `s₀ ≥ 3`, maximum level `i₀ ≥ 1`, lattice size `L = s₀ * 2^i₀`, and `q ≥ 1` qubits per
site. -/
@[ext]
structure GridSpec where
  /-- Side length of level-`i₀` (smallest) squares. -/
  s₀ : ℕ
  /-- Maximum dissection level (`L = s₀ * 2^i₀`). -/
  i₀ : ℕ
  /-- Number of qubits per lattice site. -/
  q : ℕ
  /-- Base side length satisfies `s₀ ≥ 3`. -/
  hs₀ : 3 ≤ s₀
  /-- At least one level of dissection (`i₀ ≥ 1`). -/
  hi₀ : 1 ≤ i₀
  /-- At least one qubit per site (`q ≥ 1`). -/
  hq : 1 ≤ q

namespace GridSpec

/-- Lattice side length `L = s₀ * 2 ^ i₀`. -/
@[expose] def L (G : GridSpec) : ℕ := G.s₀ * 2 ^ G.i₀

/-- `L` is strictly positive. -/
theorem L_pos (G : GridSpec) : 0 < G.L :=
  Nat.mul_pos (by have := G.hs₀; omega) (Nat.two_pow_pos G.i₀)

/-- `NeZero G.L` instance for `ZMod G.L`. -/
instance instNeZeroL (G : GridSpec) : NeZero G.L := ⟨G.L_pos.ne'⟩

/-- `s₀` is strictly positive. -/
theorem s₀_pos (G : GridSpec) : 0 < G.s₀ := by have := G.hs₀; omega

/-- `NeZero G.s₀` instance. -/
instance instNeZeroS₀ (G : GridSpec) : NeZero G.s₀ := ⟨G.s₀_pos.ne'⟩

/-- Number of horizontal (and vertical) grid lines `L / s₀ = 2 ^ i₀`. -/
@[expose] def numLines (G : GridSpec) : ℕ := 2 ^ G.i₀

/-- Explicit formula `G.numLines = 2 ^ G.i₀`. -/
theorem numLines_eq (G : GridSpec) : G.numLines = 2 ^ G.i₀ := rfl

/-- `numLines` is at least `2`. -/
theorem two_le_numLines (G : GridSpec) : 2 ≤ G.numLines := by
  unfold numLines
  have h1 : 2 ^ 1 ≤ 2 ^ G.i₀ := Nat.pow_le_pow_right (by decide) G.hi₀
  simpa using h1

/-- `L ≥ 6`. -/
theorem six_le_L (G : GridSpec) : 6 ≤ G.L := by
  unfold L
  have h1 := G.hs₀
  have h2 := G.two_le_numLines
  unfold numLines at h2
  nlinarith

/-- Side length of a level-`i` square: `sideLen i = s₀ * 2 ^ (i₀ - i)`. -/
@[expose] def sideLen (G : GridSpec) (i : ℕ) : ℕ := G.s₀ * 2 ^ (G.i₀ - i)

/-- Explicit formula for `G.sideLen i`. -/
theorem sideLen_eq (G : GridSpec) (i : ℕ) : G.sideLen i = G.s₀ * 2 ^ (G.i₀ - i) := by
  unfold sideLen; rfl

/-- Explicit formula for `G.L`. -/
theorem L_eq (G : GridSpec) : G.L = G.s₀ * 2 ^ G.i₀ := by
  unfold L; rfl

/-- At level `0`, `sideLen 0 = L`. -/
@[simp]
theorem sideLen_zero (G : GridSpec) : G.sideLen 0 = G.L := by
  simp [sideLen, L]

/-- At level `i₀`, `sideLen i₀ = s₀`. -/
@[simp]
theorem sideLen_i₀ (G : GridSpec) : G.sideLen G.i₀ = G.s₀ := by
  simp [sideLen]

/-- Every level `i` has `s₀ ≤ sideLen i`. -/
theorem s₀_le_sideLen (G : GridSpec) (i : ℕ) : G.s₀ ≤ G.sideLen i :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

/-- Every level `i` has `3 ≤ sideLen i`. -/
theorem three_le_sideLen (G : GridSpec) (i : ℕ) : 3 ≤ G.sideLen i :=
  G.hs₀.trans (G.s₀_le_sideLen i)

/-- `sideLen i` is strictly positive. -/
theorem sideLen_pos (G : GridSpec) (i : ℕ) : 0 < G.sideLen i := by
  have := G.three_le_sideLen i; omega

/-- `sideLen i = 2 * sideLen (i + 1)` for `i < i₀`. -/
theorem sideLen_eq_two_mul_succ (G : GridSpec) {i : ℕ} (hi : i < G.i₀) :
    G.sideLen i = 2 * G.sideLen (i + 1) := by
  unfold sideLen
  have hsub : G.i₀ - i = (G.i₀ - (i + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- `2 ^ i * sideLen i = L` for `i ≤ i₀`. -/
theorem two_pow_mul_sideLen (G : GridSpec) {i : ℕ} (hi : i ≤ G.i₀) :
    2 ^ i * G.sideLen i = G.L := by
  unfold sideLen L
  calc 2 ^ i * (G.s₀ * 2 ^ (G.i₀ - i))
      = G.s₀ * (2 ^ i * 2 ^ (G.i₀ - i)) := by ring
    _ = G.s₀ * 2 ^ (i + (G.i₀ - i)) := by rw [← pow_add]
    _ = G.s₀ * 2 ^ G.i₀ := by rw [Nat.add_sub_of_le hi]

/-- `sideLen i ∣ L` for `i ≤ i₀`. -/
theorem sideLen_dvd_L (G : GridSpec) {i : ℕ} (hi : i ≤ G.i₀) : G.sideLen i ∣ G.L :=
  ⟨2 ^ i, by rw [mul_comm]; exact (G.two_pow_mul_sideLen hi).symm⟩

/-- `s₀ ∣ sideLen i` for every `i`. -/
theorem s₀_dvd_sideLen (G : GridSpec) (i : ℕ) : G.s₀ ∣ G.sideLen i :=
  ⟨2 ^ (G.i₀ - i), rfl⟩

/-- `s₀ ∣ L`. -/
theorem s₀_dvd_L (G : GridSpec) : G.s₀ ∣ G.L :=
  ⟨2 ^ G.i₀, rfl⟩

/-- `sideLen j ∣ sideLen i` whenever `i ≤ j ≤ i₀`. -/
theorem sideLen_dvd_sideLen (G : GridSpec) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.i₀) :
    G.sideLen j ∣ G.sideLen i :=
  mul_dvd_mul_left G.s₀ (Nat.pow_dvd_pow 2 (by omega))

/-- `sideLen i < L` whenever `1 ≤ i ≤ i₀`. -/
theorem sideLen_lt_L (G : GridSpec) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) :
    G.sideLen i < G.L := by
  have hmul := G.two_pow_mul_sideLen hi2
  have h2 : 2 ≤ 2 ^ i := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi1
    simpa using this
  have hpos := G.sideLen_pos i
  nlinarith

/-- Modular obstruction for small offsets `d ∈ {-2, -1, 1, 2}` modulo `m ≥ 3` dividing `L`:
if `t - d ≡ (a₁ - a₂) * m (mod L)` with `t < m`, then `t ∈ {1, 2, m - 2, m - 1}`. -/
theorem small_offset_mod_cases (G : GridSpec) {m : ℕ} (hm : 3 ≤ m) (hdiv : m ∣ G.L)
    {t : ℕ} (ht : t < m) {d : ℤ} (hd : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2)
    {a₁ a₂ : ℤ} (heq : ((t : ℤ) - d : ZMod G.L) = ((a₁ * m - a₂ * m : ℤ) : ZMod G.L)) :
    (t = 1 ∧ d = 1) ∨ (t = 2 ∧ d = 2) ∨ (t = m - 1 ∧ d = -1) ∨ (t = m - 2 ∧ d = -2) := by
  have hZ : (G.L : ℤ) ∣ ((t : ℤ) - d - (a₁ * m - a₂ * m)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at heq ⊢
    exact sub_eq_zero.mpr heq
  have hmZ : (m : ℤ) ∣ (G.L : ℤ) := Int.ofNat_dvd.mpr hdiv
  have hmdvd : (m : ℤ) ∣ ((t : ℤ) - d) := by
    have h1 := hmZ.trans hZ
    have h2 : (m : ℤ) ∣ (a₁ * (m : ℤ) - a₂ * (m : ℤ)) :=
      dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    simpa using dvd_add h1 h2
  obtain ⟨q, hq⟩ := hmdvd
  rcases hd with rfl | rfl | rfl | rfl
  · have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    right; right; right; exact ⟨by omega, rfl⟩
  · have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    right; right; left; exact ⟨by omega, rfl⟩
  · have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    left; exact ⟨by omega, rfl⟩
  · have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    right; left; exact ⟨by omega, rfl⟩

/-- A small offset `d ∈ {-2, -1, 1, 2}` is never congruent to `(a₁ - a₂) * m` modulo `L` when
`3 ≤ m` and `m ∣ L`. -/
theorem small_offset_ne_sub_mul (G : GridSpec) {m : ℕ} (hm : 3 ≤ m) (hdiv : m ∣ G.L)
    {d : ℤ} (hd : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2)
    {a₁ a₂ : ℤ} (heq : (d : ZMod G.L) = ((a₁ * m - a₂ * m : ℤ) : ZMod G.L)) : False := by
  have hneg : (((0 : ℕ) : ℤ) - ((-d : ℤ) : ZMod G.L)) = ((a₁ * m - a₂ * m : ℤ) : ZMod G.L) := by
    push_cast; simpa using heq
  have hd' : -d = -2 ∨ -d = -1 ∨ -d = 1 ∨ -d = 2 := by
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hres := G.small_offset_mod_cases hm hdiv (t := 0) (by omega) hd' hneg
  rcases hres with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

end GridSpec

/-- A dissection shift `(a, b, c, d)` with `0 ≤ a, b < L / s₀ = 2^i₀` and `0 ≤ c, d < s₀`. -/
@[ext]
structure Shift (G : GridSpec) where
  /-- Coarse horizontal shift `a ∈ [0, 2^i₀)`. -/
  a : Fin (2 ^ G.i₀)
  /-- Coarse vertical shift `b ∈ [0, 2^i₀)`. -/
  b : Fin (2 ^ G.i₀)
  /-- Fine horizontal shift `c ∈ [0, s₀)`. -/
  c : Fin G.s₀
  /-- Fine vertical shift `d ∈ [0, s₀)`. -/
  d : Fin G.s₀

namespace Shift

/-- Equivalence between `Shift G` and the explicit finite product of shift components. -/
def equivTuple (G : GridSpec) :
    Shift G ≃ (Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀)) × (Fin G.s₀ × Fin G.s₀) where
  toFun s := ((s.a, s.b), (s.c, s.d))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (G : GridSpec) : Fintype (Shift G) :=
  Fintype.ofEquiv _ (equivTuple G).symm

instance instNonempty (G : GridSpec) : Nonempty (Shift G) :=
  ⟨⟨⟨0, Nat.two_pow_pos G.i₀⟩, ⟨0, Nat.two_pow_pos G.i₀⟩, ⟨0, G.s₀_pos⟩, ⟨0, G.s₀_pos⟩⟩⟩

/-- There are exactly `L^2` choices of shift `(a, b, c, d)`. -/
theorem card_shift (G : GridSpec) : Fintype.card (Shift G) = G.L ^ 2 := by
  rw [Fintype.card_congr (equivTuple G)]
  simp only [Fintype.card_prod, Fintype.card_fin, GridSpec.L]
  ring

/-- Horizontal translation origin `a * s₀ + c` as a natural number `< L`. -/
@[expose] def xOriginNat {G : GridSpec} (sh : Shift G) : ℕ := sh.a.val * G.s₀ + sh.c.val

/-- Vertical translation origin `b * s₀ + d` as a natural number `< L`. -/
@[expose] def yOriginNat {G : GridSpec} (sh : Shift G) : ℕ := sh.b.val * G.s₀ + sh.d.val

/-- Formula for `xOriginNat` in terms of `(a, c)`. -/
theorem xOriginNat_eq {G : GridSpec} (sh : Shift G) : sh.xOriginNat = sh.a.val * G.s₀ + sh.c.val :=
  rfl

/-- Formula for `yOriginNat` in terms of `(b, d)`. -/
theorem yOriginNat_eq {G : GridSpec} (sh : Shift G) : sh.yOriginNat = sh.b.val * G.s₀ + sh.d.val :=
  rfl

/-- `xOriginNat < L`. -/
theorem xOriginNat_lt {G : GridSpec} (sh : Shift G) : sh.xOriginNat < G.L := by
  unfold xOriginNat GridSpec.L
  have ha : sh.a.val + 1 ≤ 2 ^ G.i₀ := sh.a.isLt
  have hc : sh.c.val < G.s₀ := sh.c.isLt
  nlinarith

/-- `yOriginNat < L`. -/
theorem yOriginNat_lt {G : GridSpec} (sh : Shift G) : sh.yOriginNat < G.L := by
  unfold yOriginNat GridSpec.L
  have hb : sh.b.val + 1 ≤ 2 ^ G.i₀ := sh.b.isLt
  have hd : sh.d.val < G.s₀ := sh.d.isLt
  nlinarith

end Shift

/-! ### 2. Grid lines, levels, and shift-level probabilities -/

/-- Orientation of a grid line or line segment. -/
inductive Orientation
  /-- Horizontal line (`y` fixed). -/
  | horiz
  /-- Vertical line (`x` fixed). -/
  | vert
  deriving DecidableEq

instance : Fintype Orientation where
  elems := {.horiz, .vert}
  complete x := by cases x <;> simp

/-- A grid line at spacing `s₀`: either horizontal or vertical, indexed by `u : Fin (2 ^ i₀)`. -/
@[ext]
structure GridLine (G : GridSpec) where
  /-- Orientation (horizontal or vertical). -/
  orient : Orientation
  /-- Line index `u ∈ [0, 2^i₀)`. -/
  idx : Fin (2 ^ G.i₀)
  deriving DecidableEq

/-- Equivalence identifying `GridLine G` with `Orientation × Fin (2 ^ G.i₀)`. -/
def GridLine.equivProd (G : GridSpec) : GridLine G ≃ Orientation × Fin (2 ^ G.i₀) where
  toFun ℓ := (ℓ.orient, ℓ.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeGridLine (G : GridSpec) : Fintype (GridLine G) :=
  Fintype.ofEquiv _ (GridLine.equivProd G).symm

/-- Fixed coordinate of grid line `ℓ` given fine shift `(c, d)`: `u * s₀ + c` (vertical) or
`u * s₀ + d` (horizontal). -/
@[expose] def lineCoord {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G) : ZMod G.L :=
  match ℓ.orient with
  | .vert => ((ℓ.idx.val * G.s₀ + c.val : ℕ) : ZMod G.L)
  | .horiz => ((ℓ.idx.val * G.s₀ + d.val : ℕ) : ZMod G.L)

/-- Coordinate of a vertical grid line. -/
@[simp]
theorem lineCoord_vert {G : GridSpec} (c d : Fin G.s₀) (u : Fin (2 ^ G.i₀)) :
    lineCoord c d ⟨.vert, u⟩ = ((u.val * G.s₀ + c.val : ℕ) : ZMod G.L) := rfl

/-- Coordinate of a horizontal grid line. -/
@[simp]
theorem lineCoord_horiz {G : GridSpec} (c d : Fin G.s₀) (u : Fin (2 ^ G.i₀)) :
    lineCoord c d ⟨.horiz, u⟩ = ((u.val * G.s₀ + d.val : ℕ) : ZMod G.L) := rfl

/-- Coordinate of a grid line given `ℓ.orient = .vert`. -/
theorem lineCoord_of_vert {G : GridSpec} (c d : Fin G.s₀) {ℓ : GridLine G} (h : ℓ.orient = .vert) :
    lineCoord c d ℓ = ((ℓ.idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- Coordinate of a grid line given `ℓ.orient = .horiz`. -/
theorem lineCoord_of_horiz {G : GridSpec} (c d : Fin G.s₀) {ℓ : GridLine G}
    (h : ℓ.orient = .horiz) :
    lineCoord c d ℓ = ((ℓ.idx.val * G.s₀ + d.val : ℕ) : ZMod G.L) := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- The set of lattice vertices lying on grid line `ℓ` for fine shift `(c, d)`. -/
@[expose] def lineSites {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G) : Finset (Site G.L) :=
  match ℓ.orient with
  | .vert => Finset.univ.image fun y : ZMod G.L ↦ (lineCoord c d ℓ, y)
  | .horiz => Finset.univ.image fun x : ZMod G.L ↦ (x, lineCoord c d ℓ)

/-- Membership in `lineSites`. -/
theorem mem_lineSites {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G) (v : Site G.L) :
    v ∈ lineSites c d ℓ ↔
      match ℓ.orient with
      | .vert => v.1 = lineCoord c d ℓ
      | .horiz => v.2 = lineCoord c d ℓ := by
  cases h : ℓ.orient with
  | vert =>
    simp only [lineSites, h, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy⟩; rw [← hy]
    · intro hv; exact ⟨v.2, Prod.ext hv.symm rfl⟩
  | horiz =>
    simp only [lineSites, h, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩; rw [← hx]
    · intro hv; exact ⟨v.1, Prod.ext rfl hv.symm⟩

/-- Every lattice vertex lies on at most one vertical grid line and at most one horizontal grid
line (hence at most two grid lines total). -/
theorem card_lines_containing_le_two {G : GridSpec} (c d : Fin G.s₀) (v : Site G.L) :
    (Finset.univ.filter fun ℓ : GridLine G ↦ v ∈ lineSites c d ℓ).card ≤ 2 := by
  have hinj : ∀ o : Orientation,
      (Finset.univ.filter fun u : Fin (2 ^ G.i₀) ↦ v ∈ lineSites c d ⟨o, u⟩).card ≤ 1 := by
    intro o
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineSites] at hu₁ hu₂
    cases o with
    | vert =>
      have heq : ((u₁.val * G.s₀ + c.val : ℕ) : ZMod G.L) =
          ((u₂.val * G.s₀ + c.val : ℕ) : ZMod G.L) := hu₁.symm.trans hu₂
      have h1lt : u₁.val * G.s₀ + c.val < G.L := by
        unfold GridSpec.L; have := u₁.isLt; have := c.isLt; nlinarith
      have h2lt : u₂.val * G.s₀ + c.val < G.L := by
        unfold GridSpec.L; have := u₂.isLt; have := c.isLt; nlinarith
      have hnat : u₁.val * G.s₀ + c.val = u₂.val * G.s₀ + c.val := by
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
        rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right G.s₀_pos (Nat.add_right_cancel hnat))
    | horiz =>
      have heq : ((u₁.val * G.s₀ + d.val : ℕ) : ZMod G.L) =
          ((u₂.val * G.s₀ + d.val : ℕ) : ZMod G.L) := hu₁.symm.trans hu₂
      have h1lt : u₁.val * G.s₀ + d.val < G.L := by
        unfold GridSpec.L; have := u₁.isLt; have := d.isLt; nlinarith
      have h2lt : u₂.val * G.s₀ + d.val < G.L := by
        unfold GridSpec.L; have := u₂.isLt; have := d.isLt; nlinarith
      have hnat : u₁.val * G.s₀ + d.val = u₂.val * G.s₀ + d.val := by
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
        rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right G.s₀_pos (Nat.add_right_cancel hnat))
  let embH : Fin (2 ^ G.i₀) ↪ GridLine G :=
    ⟨fun u ↦ ⟨.horiz, u⟩, fun _ _ h ↦ by cases h; rfl⟩
  let embV : Fin (2 ^ G.i₀) ↪ GridLine G :=
    ⟨fun u ↦ ⟨.vert, u⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hsplit : (Finset.univ.filter fun ℓ : GridLine G ↦ v ∈ lineSites c d ℓ) =
      ((Finset.univ.filter fun u : Fin (2 ^ G.i₀) ↦ v ∈ lineSites c d ⟨.horiz, u⟩).map embH) ∪
      ((Finset.univ.filter fun u : Fin (2 ^ G.i₀) ↦ v ∈ lineSites c d ⟨.vert, u⟩).map embV) := by
    ext ⟨o, u⟩
    cases o with
    | horiz =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        embH, embV]
      constructor
      · intro h; exact Or.inl ⟨u, h, rfl⟩
      · rintro (⟨a, ha, heq⟩ | ⟨a, _, heq⟩)
        · cases heq; exact ha
        · cases heq
    | vert =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        embH, embV]
      constructor
      · intro h; exact Or.inr ⟨u, h, rfl⟩
      · rintro (⟨a, _, heq⟩ | ⟨a, ha, heq⟩)
        · cases heq
        · cases heq; exact ha
  rw [hsplit]
  calc _ ≤ _ + _ := Finset.card_union_le _ _
    _ = (Finset.univ.filter fun u : Fin (2 ^ G.i₀) ↦ v ∈ lineSites c d ⟨.horiz, u⟩).card +
        (Finset.univ.filter fun u : Fin (2 ^ G.i₀) ↦ v ∈ lineSites c d ⟨.vert, u⟩).card := by
          simp
    _ ≤ 1 + 1 := Nat.add_le_add (hinj .horiz) (hinj .vert)
    _ = 2 := rfl

/-- Crossing weight `t(ℓ, e) = |supp e ∩ ℓ|` of an error `e` along grid line `ℓ`
(`main.tex:416`). -/
@[expose] def lineCrossings {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (e : PauliError G.L G.q) : ℕ :=
  (errorSupport e ∩ siteQubits G.q (lineSites c d ℓ)).card

/-- Cardinality characterization of `lineCrossings`. -/
theorem lineCrossings_eq_card {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (e : PauliError G.L G.q) :
    lineCrossings c d ℓ e = (errorSupport e ∩ siteQubits G.q (lineSites c d ℓ)).card := rfl

/-- **Lemma `crossings-cost` (`main.tex:419-424`)**: for any error `e`,
`∑_ℓ t(ℓ, e) ≤ 2 |e|`. -/
theorem sum_lineCrossings_le_two_mul_weight {G : GridSpec} (c d : Fin G.s₀)
    (e : PauliError G.L G.q) :
    ∑ ℓ : GridLine G, lineCrossings c d ℓ e ≤ 2 * errorWeight e := by
  classical
  have hrew : ∀ ℓ : GridLine G,
      lineCrossings c d ℓ e =
        ∑ q_idx ∈ errorSupport e, if q_idx.1 ∈ lineSites c d ℓ then 1 else 0 := by
    intro ℓ
    unfold lineCrossings
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext q_idx
    simp
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc ∑ q_idx ∈ errorSupport e, ∑ ℓ : GridLine G, (if q_idx.1 ∈ lineSites c d ℓ then 1 else 0)
      = ∑ q_idx ∈ errorSupport e,
          (Finset.univ.filter fun ℓ : GridLine G ↦ q_idx.1 ∈ lineSites c d ℓ).card := by
        refine Finset.sum_congr rfl fun q_idx _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _q_idx ∈ errorSupport e, 2 :=
        Finset.sum_le_sum fun q_idx _ ↦ card_lines_containing_le_two c d q_idx.1
    _ = 2 * errorWeight e := by simp [mul_comm]

/-- Modular offset `(u - s) mod 2^i₀` between line index `u` and coarse shift `s`. -/
@[expose] def lineOffset {G : GridSpec} (u s : Fin (2 ^ G.i₀)) : ℕ :=
  (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀

/-- Modular formula for `lineOffset`. -/
theorem lineOffset_eq_mod {G : GridSpec} (u s : Fin (2 ^ G.i₀)) :
    lineOffset u s = (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀ := rfl

private theorem exists_level_of_offset (G : GridSpec) (off : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ G.i₀ ∧ 2 ^ (G.i₀ - i) ∣ off :=
  ⟨G.i₀, G.hi₀, le_rfl, by simp⟩

/-- The level of a grid line `ℓ` with respect to coarse shifts `(a, b)` (Footnote 2,
`main.tex:180`): the smallest `i ≥ 1` such that `2^(i₀ - i) ∣ (u - s) mod 2^i₀`. -/
def lineLevel {G : GridSpec} (a b : Fin (2 ^ G.i₀)) (ℓ : GridLine G) : ℕ :=
  Nat.find (exists_level_of_offset G
    (lineOffset ℓ.idx (match ℓ.orient with | .vert => a | .horiz => b)))

/-- `1 ≤ lineLevel a b ℓ`. -/
theorem one_le_lineLevel {G : GridSpec} (a b : Fin (2 ^ G.i₀)) (ℓ : GridLine G) :
    1 ≤ lineLevel a b ℓ :=
  (Nat.find_spec (exists_level_of_offset G
    (lineOffset ℓ.idx (match ℓ.orient with | .vert => a | .horiz => b)))).1

/-- `lineLevel a b ℓ ≤ G.i₀`. -/
theorem lineLevel_le_i₀ {G : GridSpec} (a b : Fin (2 ^ G.i₀)) (ℓ : GridLine G) :
    lineLevel a b ℓ ≤ G.i₀ :=
  (Nat.find_spec (exists_level_of_offset G
    (lineOffset ℓ.idx (match ℓ.orient with | .vert => a | .horiz => b)))).2.1

/-- `lineLevel a b ℓ ≤ j` iff `2 ^ (G.i₀ - j) ∣ lineOffset ℓ.idx s` (for `1 ≤ j ≤ i₀`). -/
theorem lineLevel_le_iff {G : GridSpec} (a b : Fin (2 ^ G.i₀)) (ℓ : GridLine G)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ G.i₀) :
    lineLevel a b ℓ ≤ j ↔
      2 ^ (G.i₀ - j) ∣ lineOffset ℓ.idx (match ℓ.orient with | .vert => a | .horiz => b) := by
  set off := lineOffset ℓ.idx (match ℓ.orient with | .vert => a | .horiz => b)
  change Nat.find (exists_level_of_offset G off) ≤ j ↔ 2 ^ (G.i₀ - j) ∣ off
  constructor
  · intro hle
    have hspec := (Nat.find_spec (exists_level_of_offset G off)).2.2
    exact (Nat.pow_dvd_pow 2 (by omega)).trans hspec
  · intro hdvd
    exact Nat.find_min' (exists_level_of_offset G off) ⟨hj1, hj2, hdvd⟩

/-- For a vertical line `ℓ`, `lineLevel a b ℓ` depends only on `a`. -/
theorem lineLevel_vert_indep_b {G : GridSpec} (a b₁ b₂ : Fin (2 ^ G.i₀)) (u : Fin (2 ^ G.i₀)) :
    lineLevel a b₁ ⟨.vert, u⟩ = lineLevel a b₂ ⟨.vert, u⟩ := by
  unfold lineLevel; rfl

/-- For a horizontal line `ℓ`, `lineLevel a b ℓ` depends only on `b`. -/
theorem lineLevel_horiz_indep_a {G : GridSpec} (a₁ a₂ b : Fin (2 ^ G.i₀)) (u : Fin (2 ^ G.i₀)) :
    lineLevel a₁ b ⟨.horiz, u⟩ = lineLevel a₂ b ⟨.horiz, u⟩ := by
  unfold lineLevel; rfl

/-- Exact count of coarse shifts `s ∈ Fin (2^i₀)` giving `2^(i₀ - j) ∣ lineOffset u s`: exactly
`2 ^ j` shifts (for `j ≤ i₀`). -/
theorem card_shift_dvd_lineOffset (G : GridSpec) (u : Fin (2 ^ G.i₀))
    {j : ℕ} (hj : j ≤ G.i₀) :
    (Finset.univ.filter fun s : Fin (2 ^ G.i₀) ↦ 2 ^ (G.i₀ - j) ∣ lineOffset u s).card =
      2 ^ j := by
  have hmul : 2 ^ j * 2 ^ (G.i₀ - j) = 2 ^ G.i₀ := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hpos : 0 < 2 ^ G.i₀ := Nat.two_pow_pos G.i₀
  let f : Fin (2 ^ j) → Fin (2 ^ G.i₀) := fun t ↦
    ⟨(u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀, Nat.mod_lt _ hpos⟩
  have hlt_mul : ∀ t : Fin (2 ^ j), t.val * 2 ^ (G.i₀ - j) < 2 ^ G.i₀ := by
    intro t
    calc t.val * 2 ^ (G.i₀ - j) < 2 ^ j * 2 ^ (G.i₀ - j) :=
          Nat.mul_lt_mul_of_pos_right t.isLt (Nat.two_pow_pos _)
      _ = 2 ^ G.i₀ := hmul
  have hoffset_f : ∀ t : Fin (2 ^ j), lineOffset u (f t) = t.val * 2 ^ (G.i₀ - j) := by
    intro t
    unfold lineOffset f
    have hlt := hlt_mul t
    have hmod : (u.val + 2 ^ G.i₀ - (u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀) %
        2 ^ G.i₀ = t.val * 2 ^ (G.i₀ - j) % 2 ^ G.i₀ := by
      by_cases hle : t.val * 2 ^ (G.i₀ - j) ≤ u.val
      · have h1 : (u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ =
            u.val - t.val * 2 ^ (G.i₀ - j) := by
          have : u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j) =
              (u.val - t.val * 2 ^ (G.i₀ - j)) + 2 ^ G.i₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
        rw [h1]
        have : u.val + 2 ^ G.i₀ - (u.val - t.val * 2 ^ (G.i₀ - j)) =
            t.val * 2 ^ (G.i₀ - j) + 2 ^ G.i₀ := by omega
        rw [this, Nat.add_mod_right]
      · have h1 : (u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ =
            u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j) :=
          Nat.mod_eq_of_lt (by have := u.isLt; omega)
        rw [h1]
        have : u.val + 2 ^ G.i₀ - (u.val + 2 ^ G.i₀ - t.val * 2 ^ (G.i₀ - j)) =
            t.val * 2 ^ (G.i₀ - j) := by omega
        rw [this]
    rw [hmod, Nat.mod_eq_of_lt hlt]
  have hbij : (Finset.univ : Finset (Fin (2 ^ j))).card =
      (Finset.univ.filter fun s : Fin (2 ^ G.i₀) ↦ 2 ^ (G.i₀ - j) ∣ lineOffset u s).card := by
    refine Finset.card_bij (fun (t : Fin (2 ^ j)) _ ↦ f t) ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hoffset_f t]
      exact dvd_mul_left _ _
    · intro t₁ _ t₂ _ heq
      have h1 := congrArg (lineOffset u) heq
      rw [hoffset_f t₁, hoffset_f t₂] at h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h1)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨q, hq⟩ := hs
      have hq_lt : q < 2 ^ j := by
        have hoff_lt : lineOffset u s < 2 ^ G.i₀ := Nat.mod_lt _ hpos
        rw [hq, ← hmul, mul_comm (2 ^ j)] at hoff_lt
        exact Nat.lt_of_mul_lt_mul_left hoff_lt
      refine ⟨⟨q, hq_lt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have h1 := hoffset_f ⟨q, hq_lt⟩
      change lineOffset u (f ⟨q, hq_lt⟩) = q * 2 ^ (G.i₀ - j) at h1
      have h2 : lineOffset u s = q * 2 ^ (G.i₀ - j) := by rw [hq, mul_comm]
      have hsame : lineOffset u (f ⟨q, hq_lt⟩) = lineOffset u s := h1.trans h2.symm
      unfold lineOffset at hsame
      have hs_lt := s.isLt
      have hf_lt := (f ⟨q, hq_lt⟩).isLt
      have hu_lt := u.isLt
      by_cases hsu : s.val ≤ u.val <;> by_cases hfu : (f ⟨q, hq_lt⟩).val ≤ u.val
      · have ha : (u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val) % 2 ^ G.i₀ =
            u.val - (f ⟨q, hq_lt⟩).val := by
          have : u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val =
              (u.val - (f ⟨q, hq_lt⟩).val) + 2 ^ G.i₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb : (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀ = u.val - s.val := by
          have : u.val + 2 ^ G.i₀ - s.val = (u.val - s.val) + 2 ^ G.i₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have ha : (u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val) % 2 ^ G.i₀ =
            u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val := Nat.mod_eq_of_lt (by omega)
        have hb : (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀ = u.val - s.val := by
          have : u.val + 2 ^ G.i₀ - s.val = (u.val - s.val) + 2 ^ G.i₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have ha : (u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val) % 2 ^ G.i₀ =
            u.val - (f ⟨q, hq_lt⟩).val := by
          have : u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val =
              (u.val - (f ⟨q, hq_lt⟩).val) + 2 ^ G.i₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb : (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀ = u.val + 2 ^ G.i₀ - s.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have ha : (u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val) % 2 ^ G.i₀ =
            u.val + 2 ^ G.i₀ - (f ⟨q, hq_lt⟩).val := Nat.mod_eq_of_lt (by omega)
        have hb : (u.val + 2 ^ G.i₀ - s.val) % 2 ^ G.i₀ = u.val + 2 ^ G.i₀ - s.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact count of coarse horizontal shifts `a` giving `lineLevel a b (.vert u) ≤ j`: `2 ^ j`. -/
theorem card_a_lineLevel_vert_le (G : GridSpec) (b u : Fin (2 ^ G.i₀))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ G.i₀) :
    (Finset.univ.filter fun a : Fin (2 ^ G.i₀) ↦ lineLevel a b ⟨.vert, u⟩ ≤ j).card = 2 ^ j := by
  have h : (Finset.univ.filter fun a : Fin (2 ^ G.i₀) ↦ lineLevel a b ⟨.vert, u⟩ ≤ j) =
      Finset.univ.filter fun a : Fin (2 ^ G.i₀) ↦ 2 ^ (G.i₀ - j) ∣ lineOffset u a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lineLevel_le_iff a b ⟨.vert, u⟩ hj1 hj2
  rw [h]
  exact card_shift_dvd_lineOffset G u hj2

/-- Exact count of coarse vertical shifts `b` giving `lineLevel a b (.horiz u) ≤ j`: `2 ^ j`. -/
theorem card_b_lineLevel_horiz_le (G : GridSpec) (a u : Fin (2 ^ G.i₀))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ G.i₀) :
    (Finset.univ.filter fun b : Fin (2 ^ G.i₀) ↦ lineLevel a b ⟨.horiz, u⟩ ≤ j).card = 2 ^ j := by
  have h : (Finset.univ.filter fun b : Fin (2 ^ G.i₀) ↦ lineLevel a b ⟨.horiz, u⟩ ≤ j) =
      Finset.univ.filter fun b : Fin (2 ^ G.i₀) ↦ 2 ^ (G.i₀ - j) ∣ lineOffset u b := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lineLevel_le_iff a b ⟨.horiz, u⟩ hj1 hj2
  rw [h]
  exact card_shift_dvd_lineOffset G u hj2

/-- Count of shifts `(a, b)` for which `lineLevel a b ℓ = i` is at most `2 ^ i * 2 ^ i₀` (i.e.,
`Pr(level(ℓ) = i) ≤ 2^i / 2^i₀ = 2^i s₀ / L`, `main.tex:438`). -/
theorem card_ab_lineLevel_eq_le (G : GridSpec) (ℓ : GridLine G)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) :
    (Finset.univ.filter fun ab : Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀) ↦
      lineLevel ab.1 ab.2 ℓ = i).card ≤ 2 ^ i * 2 ^ G.i₀ := by
  have hsub : (Finset.univ.filter fun ab : Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀) ↦
      lineLevel ab.1 ab.2 ℓ = i) ⊆
      Finset.univ.filter fun ab : Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀) ↦
      lineLevel ab.1 ab.2 ℓ ≤ i := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact le_of_eq hab
  refine (Finset.card_le_card hsub).trans ?_
  rcases ℓ with ⟨o, u⟩
  cases o with
  | vert =>
    have hprod : (Finset.univ.filter fun ab : Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀) ↦
        lineLevel ab.1 ab.2 ⟨.vert, u⟩ ≤ i) =
        (Finset.univ.filter fun a : Fin (2 ^ G.i₀) ↦
          lineLevel a ⟨0, Nat.two_pow_pos G.i₀⟩ ⟨.vert, u⟩ ≤ i) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ G.i₀))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [lineLevel_vert_indep_b a b ⟨0, Nat.two_pow_pos G.i₀⟩ u]
    rw [hprod, Finset.card_product, card_a_lineLevel_vert_le G _ u hi1 hi2, Finset.card_univ,
      Fintype.card_fin]
  | horiz =>
    have hprod : (Finset.univ.filter fun ab : Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀) ↦
        lineLevel ab.1 ab.2 ⟨.horiz, u⟩ ≤ i) =
        (Finset.univ : Finset (Fin (2 ^ G.i₀))) ×ˢ
        (Finset.univ.filter fun b : Fin (2 ^ G.i₀) ↦
          lineLevel ⟨0, Nat.two_pow_pos G.i₀⟩ b ⟨.horiz, u⟩ ≤ i) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      rw [lineLevel_horiz_indep_a a ⟨0, Nat.two_pow_pos G.i₀⟩ b u]
    rw [hprod, Finset.card_product, card_b_lineLevel_horiz_le G _ u hi1 hi2, Finset.card_univ,
      Fintype.card_fin, mul_comm]

/-! ### 3. Level-`i` squares and line segments -/

/-- A level-`i` square in the recursive dissection (`0 ≤ i ≤ i₀`), indexed by `(ux, uy) ∈
Fin (2^i) × Fin (2^i)`. -/
@[ext]
structure Square (G : GridSpec) (i : ℕ) where
  /-- Horizontal square index in `[0, 2^i)`. -/
  ux : Fin (2 ^ i)
  /-- Vertical square index in `[0, 2^i)`. -/
  uy : Fin (2 ^ i)
  deriving DecidableEq

/-- Equivalence identifying `Square G i` with `Fin (2 ^ i) × Fin (2 ^ i)`. -/
def Square.equivProd (G : GridSpec) (i : ℕ) : Square G i ≃ Fin (2 ^ i) × Fin (2 ^ i) where
  toFun S := (S.ux, S.uy)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSquare (G : GridSpec) (i : ℕ) : Fintype (Square G i) :=
  Fintype.ofEquiv _ (Square.equivProd G i).symm

/-- There are exactly `4 ^ i` squares of level `i`. -/
theorem card_square (G : GridSpec) (i : ℕ) : Fintype.card (Square G i) = 4 ^ i := by
  rw [Fintype.card_congr (Square.equivProd G i), Fintype.card_prod, Fintype.card_fin]
  calc 2 ^ i * 2 ^ i = (2 * 2) ^ i := (mul_pow 2 2 i).symm
    _ = 4 ^ i := by norm_num

/-- Total number of squares across all levels `0..i₀` is bounded by `2 * L ^ 2`. -/
theorem sum_card_square_le (G : GridSpec) :
    ∑ i ∈ Finset.range (G.i₀ + 1), Fintype.card (Square G i) ≤ 2 * G.L ^ 2 := by
  simp_rw [card_square]
  have hgeom : ∀ n : ℕ, 3 * (∑ i ∈ Finset.range (n + 1), 4 ^ i) = 4 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 4 ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by rw [pow_succ, mul_comm]
      omega
  have h3 := hgeom G.i₀
  have hpow : 4 ^ G.i₀ ≤ G.L ^ 2 := by
    unfold GridSpec.L
    have h1 : 4 ^ G.i₀ = (2 ^ G.i₀) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h1, mul_pow]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos G.s₀_pos)
  have h4 : 4 ^ (G.i₀ + 1) = 4 * 4 ^ G.i₀ := by rw [pow_succ, mul_comm]
  omega

/-- Bottom-left corner `(x₀, y₀)` of square `S` in `ZMod L × ZMod L`. -/
@[expose] def squareOrigin {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) : Site G.L :=
  (((sh.xOriginNat + S.ux.val * G.sideLen i : ℕ) : ZMod G.L),
   ((sh.yOriginNat + S.uy.val * G.sideLen i : ℕ) : ZMod G.L))

/-- First coordinate of `squareOrigin`. -/
theorem squareOrigin_fst {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    (squareOrigin sh S).1 = ((sh.xOriginNat + S.ux.val * G.sideLen i : ℕ) : ZMod G.L) := rfl

/-- Second coordinate of `squareOrigin`. -/
theorem squareOrigin_snd {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    (squareOrigin sh S).2 = ((sh.yOriginNat + S.uy.val * G.sideLen i : ℕ) : ZMod G.L) := rfl

/-- Coordinate pair formula for `squareOrigin`. -/
theorem squareOrigin_eq {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    squareOrigin sh S =
      (((sh.xOriginNat + S.ux.val * G.sideLen i : ℕ) : ZMod G.L),
       ((sh.yOriginNat + S.uy.val * G.sideLen i : ℕ) : ZMod G.L)) := rfl

/-- The set of plaquettes inside square `S`. -/
@[expose] def squarePlaquettes {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    Finset (Plaquette G.L) :=
  let o := squareOrigin sh S
  ((Finset.range (G.sideLen i)) ×ˢ (Finset.range (G.sideLen i))).image
    fun d ↦ (o.1 + (d.1 : ZMod G.L), o.2 + (d.2 : ZMod G.L))

/-- Membership in `squarePlaquettes`. -/
theorem mem_squarePlaquettes {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i)
    {p : Plaquette G.L} :
    p ∈ squarePlaquettes sh S ↔
      ∃ dx < G.sideLen i, ∃ dy < G.sideLen i,
        p = ((squareOrigin sh S).1 + (dx : ZMod G.L), (squareOrigin sh S).2 + (dy : ZMod G.L)) := by
  unfold squarePlaquettes
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨h1, h2⟩, rfl⟩; exact ⟨dx, h1, dy, h2, rfl⟩
  · rintro ⟨dx, h1, dy, h2, rfl⟩; exact ⟨dx, dy, ⟨h1, h2⟩, rfl⟩

/-- The interior vertices of square `S`: all vertices when `i = 0`, and strictly interior vertices
`0 < dx, dy < sideLen i` when `i ≥ 1`. -/
@[expose] def squareInterior {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    Finset (Site G.L) :=
  if i = 0 then Finset.univ
  else
    let o := squareOrigin sh S
    ((Finset.Ioo 0 (G.sideLen i)) ×ˢ (Finset.Ioo 0 (G.sideLen i))).image
      fun d ↦ (o.1 + (d.1 : ZMod G.L), o.2 + (d.2 : ZMod G.L))

/-- At level `0`, `squareInterior` is `Finset.univ`. -/
@[simp]
theorem squareInterior_zero {G : GridSpec} (sh : Shift G) (S : Square G 0) :
    squareInterior sh S = Finset.univ := by simp [squareInterior]

/-- Membership in `squareInterior` for `i ≥ 1`. -/
theorem mem_squareInterior_of_ne_zero {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i ≠ 0)
    (S : Square G i) {v : Site G.L} :
    v ∈ squareInterior sh S ↔
      ∃ dx, 0 < dx ∧ dx < G.sideLen i ∧ ∃ dy, 0 < dy ∧ dy < G.sideLen i ∧
        v = ((squareOrigin sh S).1 + (dx : ZMod G.L), (squareOrigin sh S).2 + (dy : ZMod G.L)) := by
  unfold squareInterior
  simp only [hi, ↓reduceIte, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨dx, h1, h2, dy, h3, h4, rfl⟩
  · rintro ⟨dx, h1, h2, dy, h3, h4, rfl⟩; exact ⟨dx, dy, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩

/-- The corner vertices of square `S` (`∅` at level `0`, and the `4` corners at level `i ≥ 1`). -/
@[expose] def squareCorners {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    Finset (Site G.L) :=
  if i = 0 then ∅
  else
    let o := squareOrigin sh S
    let s : ZMod G.L := (G.sideLen i : ZMod G.L)
    {o, (o.1 + s, o.2), (o.1, o.2 + s), (o.1 + s, o.2 + s)}

/-- At level `0`, `squareCorners` is empty. -/
@[simp]
theorem squareCorners_zero {G : GridSpec} (sh : Shift G) (S : Square G 0) :
    squareCorners sh S = ∅ := by simp [squareCorners]

/-- Explicit corner set for `i ≠ 0`. -/
theorem squareCorners_of_ne_zero {G : GridSpec} (sh : Shift G) {i : ℕ} (hi : i ≠ 0)
    (S : Square G i) :
    squareCorners sh S =
      let o := squareOrigin sh S
      let s : ZMod G.L := (G.sideLen i : ZMod G.L)
      {o, (o.1 + s, o.2), (o.1, o.2 + s), (o.1 + s, o.2 + s)} := by simp [squareCorners, hi]

/-- Every square has at most `4` corner vertices (hence at most `4q` corner qubits). -/
theorem card_squareCorners_le {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    (squareCorners sh S).card ≤ 4 := by
  unfold squareCorners
  split_ifs
  · simp
  · dsimp only
    calc ({squareOrigin sh S, _, _, _} : Finset (Site G.L)).card
        ≤ ({_, _, _} : Finset (Site G.L)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({_, _} : Finset (Site G.L)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({_} : Finset (Site G.L)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp

/-- The four level-`(i + 1)` subsquares of a level-`i` square `S`. -/
@[expose] def subsquares {G : GridSpec} {i : ℕ} (S : Square G i) : Fin 4 → Square G (i + 1)
  | ⟨0, _⟩ => ⟨⟨2 * S.ux.val, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
               ⟨2 * S.uy.val, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩
  | ⟨1, _⟩ => ⟨⟨2 * S.ux.val + 1, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
               ⟨2 * S.uy.val, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩
  | ⟨2, _⟩ => ⟨⟨2 * S.ux.val, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
               ⟨2 * S.uy.val + 1, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩
  | ⟨3, _⟩ => ⟨⟨2 * S.ux.val + 1, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
               ⟨2 * S.uy.val + 1, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩

/-- Bottom-left subsquare (`j = 0`). -/
@[simp]
theorem subsquares_zero {G : GridSpec} {i : ℕ} (S : Square G i) :
    subsquares S 0 = ⟨⟨2 * S.ux.val, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
      ⟨2 * S.uy.val, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩ := rfl

/-- Bottom-right subsquare (`j = 1`). -/
@[simp]
theorem subsquares_one {G : GridSpec} {i : ℕ} (S : Square G i) :
    subsquares S 1 = ⟨⟨2 * S.ux.val + 1, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
      ⟨2 * S.uy.val, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩ := rfl

/-- Top-left subsquare (`j = 2`). -/
@[simp]
theorem subsquares_two {G : GridSpec} {i : ℕ} (S : Square G i) :
    subsquares S 2 = ⟨⟨2 * S.ux.val, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
      ⟨2 * S.uy.val + 1, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩ := rfl

/-- Top-right subsquare (`j = 3`). -/
@[simp]
theorem subsquares_three {G : GridSpec} {i : ℕ} (S : Square G i) :
    subsquares S 3 = ⟨⟨2 * S.ux.val + 1, by have := S.ux.isLt; rw [pow_succ]; omega⟩,
      ⟨2 * S.uy.val + 1, by have := S.uy.isLt; rw [pow_succ]; omega⟩⟩ := rfl

/-- A level-`i` line segment (`1 ≤ i ≤ i₀`): orientation, line position in `Fin (2^i)`, and
segment position along the line in `Fin (2^i)`. -/
@[ext]
structure Segment (G : GridSpec) (i : ℕ) where
  /-- Horizontal or vertical orientation. -/
  orient : Orientation
  /-- Which of the `2^i` lines of level `≤ i` contains this segment. -/
  linePos : Fin (2 ^ i)
  /-- Which of the `2^i` level-`i` segments along that line this is. -/
  segPos : Fin (2 ^ i)
  deriving DecidableEq

/-- Equivalence identifying `Segment G i` with `Orientation × Fin (2^i) × Fin (2^i)`. -/
def Segment.equivProd (G : GridSpec) (i : ℕ) :
    Segment G i ≃ Orientation × Fin (2 ^ i) × Fin (2 ^ i) where
  toFun T := (T.orient, T.linePos, T.segPos)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSegment (G : GridSpec) (i : ℕ) : Fintype (Segment G i) :=
  Fintype.ofEquiv _ (Segment.equivProd G i).symm

/-- The four boundary segments of a level-`i` square `S` (`i ≥ 1`): bottom, top, left, right. -/
@[expose] def squareSides {G : GridSpec} {i : ℕ} (S : Square G i) : Fin 4 → Segment G i
  | ⟨0, _⟩ => ⟨.horiz, S.uy, S.ux⟩
  | ⟨1, _⟩ => ⟨.horiz, ⟨(S.uy.val + 1) % 2 ^ i, Nat.mod_lt _ (Nat.two_pow_pos i)⟩, S.ux⟩
  | ⟨2, _⟩ => ⟨.vert, S.ux, S.uy⟩
  | ⟨3, _⟩ => ⟨.vert, ⟨(S.ux.val + 1) % 2 ^ i, Nat.mod_lt _ (Nat.two_pow_pos i)⟩, S.uy⟩

/-- Bottom side of square `S` (`k = 0`). -/
@[simp]
theorem squareSides_zero {G : GridSpec} {i : ℕ} (S : Square G i) :
    squareSides S 0 = ⟨.horiz, S.uy, S.ux⟩ := rfl

/-- Top side of square `S` (`k = 1`). -/
@[simp]
theorem squareSides_one {G : GridSpec} {i : ℕ} (S : Square G i) :
    squareSides S 1 =
      ⟨.horiz, ⟨(S.uy.val + 1) % 2 ^ i, Nat.mod_lt _ (Nat.two_pow_pos i)⟩, S.ux⟩ := rfl

/-- Left side of square `S` (`k = 2`). -/
@[simp]
theorem squareSides_two {G : GridSpec} {i : ℕ} (S : Square G i) :
    squareSides S 2 = ⟨.vert, S.ux, S.uy⟩ := rfl

/-- Right side of square `S` (`k = 3`). -/
@[simp]
theorem squareSides_three {G : GridSpec} {i : ℕ} (S : Square G i) :
    squareSides S 3 =
      ⟨.vert, ⟨(S.ux.val + 1) % 2 ^ i, Nat.mod_lt _ (Nat.two_pow_pos i)⟩, S.uy⟩ := rfl

/-- Point at offset `t` along segment `T` (with perpendicular offset `d : ℤ`). -/
@[expose] def segOffsetPoint {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i)
    (t : ℕ) (d : ℤ) : Site G.L :=
  let s := G.sideLen i
  match T.orient with
  | .horiz =>
    ((((sh.xOriginNat + T.segPos.val * s + t : ℕ) : ZMod G.L)),
     (((sh.yOriginNat + T.linePos.val * s : ℕ) : ZMod G.L) + (d : ZMod G.L)))
  | .vert =>
    ((((sh.xOriginNat + T.linePos.val * s : ℕ) : ZMod G.L) + (d : ZMod G.L)),
     (((sh.yOriginNat + T.segPos.val * s + t : ℕ) : ZMod G.L)))

/-- `segOffsetPoint` on a horizontal segment. -/
@[simp]
theorem segOffsetPoint_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i))
    (t : ℕ) (d : ℤ) :
    segOffsetPoint sh ⟨.horiz, lp, sp⟩ t d =
      ((((sh.xOriginNat + sp.val * G.sideLen i + t : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + lp.val * G.sideLen i : ℕ) : ZMod G.L) + (d : ZMod G.L))) := rfl

/-- `segOffsetPoint` on a vertical segment. -/
@[simp]
theorem segOffsetPoint_vert {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i))
    (t : ℕ) (d : ℤ) :
    segOffsetPoint sh ⟨.vert, lp, sp⟩ t d =
      ((((sh.xOriginNat + lp.val * G.sideLen i : ℕ) : ZMod G.L) + (d : ZMod G.L)),
       (((sh.yOriginNat + sp.val * G.sideLen i + t : ℕ) : ZMod G.L))) := rfl

/-- `segOffsetPoint` given `T.orient = .horiz`. -/
theorem segOffsetPoint_of_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .horiz) (t : ℕ) (d : ℤ) :
    segOffsetPoint sh T t d =
      ((((sh.xOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) + (d : ZMod G.L))) := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

/-- `segOffsetPoint` given `T.orient = .vert`. -/
theorem segOffsetPoint_of_vert {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .vert) (t : ℕ) (d : ℤ) :
    segOffsetPoint sh T t d =
      ((((sh.xOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L) + (d : ZMod G.L)),
       (((sh.yOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L))) := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

/-- Point at offset `t` along segment `T` (on the segment itself, `d = 0`). -/
@[expose] def segPoint {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) (t : ℕ) :
    Site G.L :=
  segOffsetPoint sh T t 0

/-- Relation `segPoint sh T t = segOffsetPoint sh T t 0`. -/
theorem segPoint_eq_segOffsetPoint {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i)
    (t : ℕ) : segPoint sh T t = segOffsetPoint sh T t 0 := rfl

/-- `segPoint` on a horizontal segment. -/
@[simp]
theorem segPoint_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i)) (t : ℕ) :
    segPoint sh ⟨.horiz, lp, sp⟩ t =
      ((((sh.xOriginNat + sp.val * G.sideLen i + t : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + lp.val * G.sideLen i : ℕ) : ZMod G.L))) := by
  simp [segPoint]

/-- `segPoint` on a vertical segment. -/
@[simp]
theorem segPoint_vert {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i)) (t : ℕ) :
    segPoint sh ⟨.vert, lp, sp⟩ t =
      ((((sh.xOriginNat + lp.val * G.sideLen i : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + sp.val * G.sideLen i + t : ℕ) : ZMod G.L))) := by
  simp [segPoint]

/-- `segPoint` given `T.orient = .horiz`. -/
theorem segPoint_of_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .horiz) (t : ℕ) :
    segPoint sh T t =
      ((((sh.xOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L))) := by
  rcases T with ⟨o, lp, sp⟩; cases h; exact segPoint_horiz sh lp sp t

/-- `segPoint` given `T.orient = .vert`. -/
theorem segPoint_of_vert {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .vert) (t : ℕ) :
    segPoint sh T t =
      ((((sh.xOriginNat + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L)),
       (((sh.yOriginNat + T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L))) := by
  rcases T with ⟨o, lp, sp⟩; cases h; exact segPoint_vert sh lp sp t

/-- Injectivity of `segOffsetPoint` in `(t, d)` when `t₁, t₂ < L` and `|d₁|, |d₂| ≤ 2`
(since `L ≥ 6`). -/
theorem segOffsetPoint_inj {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i)
    {t₁ t₂ : ℕ} {d₁ d₂ : ℤ} (ht₁ : t₁ < G.L) (ht₂ : t₂ < G.L)
    (hd₁ : -2 ≤ d₁ ∧ d₁ ≤ 2) (hd₂ : -2 ≤ d₂ ∧ d₂ ≤ 2)
    (heq : segOffsetPoint sh T t₁ d₁ = segOffsetPoint sh T t₂ d₂) :
    t₁ = t₂ ∧ d₁ = d₂ := by
  have hL6 := G.six_le_L
  have ht_eq : ∀ (base : ℕ),
      (((base + t₁ : ℕ) : ZMod G.L) = ((base + t₂ : ℕ) : ZMod G.L)) → t₁ = t₂ := by
    intro base h
    have hsub : ((t₁ : ℕ) : ZMod G.L) = ((t₂ : ℕ) : ZMod G.L) := by
      push_cast at h; exact add_left_cancel h
    have hmod := (ZMod.natCast_eq_natCast_iff' t₁ t₂ G.L).mp hsub
    rwa [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmod
  have hd_eq : ∀ (base : ZMod G.L),
      base + (d₁ : ZMod G.L) = base + (d₂ : ZMod G.L) → d₁ = d₂ := by
    intro base h
    have hsub : ((d₁ - d₂ : ℤ) : ZMod G.L) = 0 := by
      push_cast; exact sub_eq_zero.mpr (add_left_cancel h)
    have hdvd : (G.L : ℤ) ∣ d₁ - d₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  cases ho : T.orient with
  | horiz =>
    simp only [segOffsetPoint, ho, Prod.mk.injEq] at heq
    exact ⟨ht_eq _ heq.1, hd_eq _ heq.2⟩
  | vert =>
    simp only [segOffsetPoint, ho, Prod.mk.injEq] at heq
    exact ⟨ht_eq _ heq.2, hd_eq _ heq.1⟩

/-- All lattice vertices on segment `T` (including both endpoints `t = 0` and `t = sideLen i`). -/
def segSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) : Finset (Site G.L) :=
  (Finset.range (G.sideLen i + 1)).image (segPoint sh T)

/-- Membership characterization for `segSites`. -/
theorem mem_segSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) {v : Site G.L} :
    v ∈ segSites sh T ↔ ∃ t ≤ G.sideLen i, segPoint sh T t = v := by
  simp [segSites]

/-- Interior vertices of segment `T` (`0 < t < sideLen i`). -/
def segInterior {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) : Finset (Site G.L) :=
  (Finset.Ioo 0 (G.sideLen i)).image (segPoint sh T)

/-- Membership characterization for `segInterior`. -/
theorem mem_segInterior {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) {v : Site G.L} :
    v ∈ segInterior sh T ↔ ∃ t, 0 < t ∧ t < G.sideLen i ∧ segPoint sh T t = v := by
  simp only [segInterior, Finset.mem_image, Finset.mem_Ioo, and_assoc]

/-- `segInterior sh T ⊆ segSites sh T`. -/
theorem segInterior_subset_segSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    segInterior sh T ⊆ segSites sh T := by
  refine Finset.image_subset_image fun t ht ↦ ?_
  simp only [Finset.mem_Ioo, Finset.mem_range] at ht ⊢
  omega

/-- The boundary vertices `∂S` of a square `S` (`∅` at level `0`, union of its 4 sides at
`i ≥ 1`). -/
def squareBoundary {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) :
    Finset (Site G.L) :=
  if i = 0 then ∅
  else Finset.univ.biUnion fun k : Fin 4 ↦ segSites sh (squareSides S k)

/-- Membership characterization for `squareBoundary`. -/
theorem mem_squareBoundary {G : GridSpec} (sh : Shift G) {i : ℕ} (S : Square G i) {v : Site G.L} :
    v ∈ squareBoundary sh S ↔ i ≠ 0 ∧ ∃ k : Fin 4, v ∈ segSites sh (squareSides S k) := by
  unfold squareBoundary
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The grid line `ℓ` containing segment `T` (for `1 ≤ i ≤ i₀`). -/
@[expose] def segGridLine {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) : GridLine G :=
  let shiftIdx := match T.orient with | .vert => sh.a.val | .horiz => sh.b.val
  ⟨T.orient, ⟨(shiftIdx + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
    Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩⟩

/-- Orientation of `segGridLine sh T` matches `T.orient`. -/
@[simp]
theorem segGridLine_orient {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    (segGridLine sh T).orient = T.orient := rfl

/-- `segGridLine` on a horizontal segment. -/
@[simp]
theorem segGridLine_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i)) :
    segGridLine sh ⟨.horiz, lp, sp⟩ =
      ⟨.horiz, ⟨(sh.b.val + lp.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
        Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩⟩ := rfl

/-- `segGridLine` on a vertical segment. -/
@[simp]
theorem segGridLine_vert {G : GridSpec} (sh : Shift G) {i : ℕ} (lp sp : Fin (2 ^ i)) :
    segGridLine sh ⟨.vert, lp, sp⟩ =
      ⟨.vert, ⟨(sh.a.val + lp.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
        Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩⟩ := rfl

/-- `segGridLine` given `T.orient = .horiz`. -/
theorem segGridLine_of_horiz {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .horiz) :
    segGridLine sh T =
      ⟨.horiz, ⟨(sh.b.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
        Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩⟩ := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

/-- `segGridLine` given `T.orient = .vert`. -/
theorem segGridLine_of_vert {G : GridSpec} (sh : Shift G) {i : ℕ} {T : Segment G i}
    (h : T.orient = .vert) :
    segGridLine sh T =
      ⟨.vert, ⟨(sh.a.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
        Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩⟩ := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

/-- Every vertex of `T` lies on `segGridLine sh T` (for `i ≤ i₀`). -/
theorem segSites_subset_lineSites {G : GridSpec} (sh : Shift G) {i : ℕ} (_hi : i ≤ G.i₀)
    (T : Segment G i) :
    segSites sh T ⊆ lineSites sh.c sh.d (segGridLine sh T) := by
  intro v hv
  simp only [segSites, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨t, _, rfl⟩ := hv
  rw [mem_lineSites]
  have hmod : ∀ (base fine : ℕ),
      (((base * G.s₀ + fine + T.linePos.val * G.sideLen i : ℕ) : ZMod G.L)) =
      ((((base + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀ * G.s₀ + fine : ℕ) : ZMod G.L)) := by
    intro base fine
    rw [ZMod.natCast_eq_natCast_iff]
    have hmul : (base + T.linePos.val * 2 ^ (G.i₀ - i)) * G.s₀ =
        base * G.s₀ + T.linePos.val * G.sideLen i := by
      unfold GridSpec.sideLen; ring
    have hdiv : G.s₀ * ((base + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀) ≡
        G.s₀ * (base + T.linePos.val * 2 ^ (G.i₀ - i)) [MOD G.L] := by
      unfold GridSpec.L
      exact (Nat.mod_modEq (base + T.linePos.val * 2 ^ (G.i₀ - i)) (2 ^ G.i₀)).mul_left' G.s₀
    have hdiv' : ((base + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀) * G.s₀ ≡
        (base + T.linePos.val * 2 ^ (G.i₀ - i)) * G.s₀ [MOD G.L] := by
      simpa [mul_comm] using hdiv
    have h1 : base * G.s₀ + fine + T.linePos.val * G.sideLen i =
        (base + T.linePos.val * 2 ^ (G.i₀ - i)) * G.s₀ + fine := by omega
    rw [h1]
    exact hdiv'.symm.add_right fine
  cases ho : T.orient with
  | horiz =>
    simp only [segGridLine, segPoint, segOffsetPoint, ho, lineCoord, Shift.yOriginNat,
      Int.cast_zero, add_zero]
    exact hmod sh.b.val sh.d.val
  | vert =>
    simp only [segGridLine, segPoint, segOffsetPoint, ho, lineCoord, Shift.xOriginNat,
      Int.cast_zero, add_zero]
    exact hmod sh.a.val sh.c.val

/-- The level of the grid line containing a level-`i` segment `T` is at most `i`. -/
theorem lineLevel_segGridLine_le {G : GridSpec} (sh : Shift G) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) (T : Segment G i) :
    lineLevel sh.a sh.b (segGridLine sh T) ≤ i := by
  rw [lineLevel_le_iff sh.a sh.b (segGridLine sh T) hi1 hi2]
  have hdiv : ∀ s : Fin (2 ^ G.i₀),
      2 ^ (G.i₀ - i) ∣ lineOffset
        ⟨(s.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀,
          Nat.mod_lt _ (Nat.two_pow_pos G.i₀)⟩ s := by
    intro s
    unfold lineOffset
    have hmod_dvd : 2 ^ (G.i₀ - i) ∣ 2 ^ G.i₀ := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.dvd_mod_iff hmod_dvd]
    have h1 : (s.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀ + 2 ^ G.i₀ - s.val ≡
        (s.val + T.linePos.val * 2 ^ (G.i₀ - i)) + 2 ^ G.i₀ - s.val [MOD 2 ^ (G.i₀ - i)] := by
      have hcon : (s.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀ ≡
          s.val + T.linePos.val * 2 ^ (G.i₀ - i) [MOD 2 ^ (G.i₀ - i)] :=
        (Nat.mod_modEq _ _).of_dvd hmod_dvd
      have hge1 : s.val ≤ (s.val + T.linePos.val * 2 ^ (G.i₀ - i)) % 2 ^ G.i₀ + 2 ^ G.i₀ := by
        have := s.isLt; omega
      have hge2 : s.val ≤ (s.val + T.linePos.val * 2 ^ (G.i₀ - i)) + 2 ^ G.i₀ := by omega
      have hadd := hcon.add_right (2 ^ G.i₀)
      exact Nat.ModEq.add_right_cancel' s.val
        (by rwa [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2])
    rw [Nat.dvd_iff_mod_eq_zero, h1]
    have hsimp : s.val + T.linePos.val * 2 ^ (G.i₀ - i) + 2 ^ G.i₀ - s.val =
        T.linePos.val * 2 ^ (G.i₀ - i) + 2 ^ G.i₀ := by omega
    rw [hsimp, ← Nat.dvd_iff_mod_eq_zero]
    exact dvd_add (dvd_mul_left _ _) hmod_dvd
  cases ho : T.orient with
  | vert => simpa [segGridLine, ho] using hdiv sh.a
  | horiz => simpa [segGridLine, ho] using hdiv sh.b

/-! ### 4. Buffers and Lemma `lem:bufferproperties` -/

/-- Radius-`rad` buffer around the interior of segment `T`: vertices `(t, d)` with `0 < t < s`
and `-rad ≤ d ≤ rad`. -/
def segBufferWith {G : GridSpec} (rad : ℕ) (sh : Shift G) {i : ℕ} (T : Segment G i) :
    Finset (Site G.L) :=
  ((Finset.Ioo 0 (G.sideLen i)) ×ˢ (Finset.Icc (-(rad : ℤ)) (rad : ℤ))).image
    fun p ↦ segOffsetPoint sh T p.1 p.2

/-- The standard buffer `B_T` (radius `2`) of a segment `T` (`main.tex:337`). -/
def segBuffer {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) : Finset (Site G.L) :=
  segBufferWith 2 sh T

/-- Membership characterization for `segBuffer`. -/
theorem mem_segBuffer {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) {v : Site G.L} :
    v ∈ segBuffer sh T ↔
      ∃ t : ℕ, ∃ d : ℤ, 0 < t ∧ t < G.sideLen i ∧ -2 ≤ d ∧ d ≤ 2 ∧
        segOffsetPoint sh T t d = v := by
  simp only [segBuffer, segBufferWith, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨t, d, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    exact ⟨t, d, h1, h2, by exact_mod_cast h3, by exact_mod_cast h4, rfl⟩
  · rintro ⟨t, d, h1, h2, h3, h4, rfl⟩
    exact ⟨t, d, ⟨⟨h1, h2⟩, ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩, rfl⟩

/-- The narrow buffer (radius `1`) used for the 2D toric code (`main.tex:337`). -/
def segBuffer1 {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) : Finset (Site G.L) :=
  segBufferWith 1 sh T

/-- Membership characterization for `segBuffer1`. -/
theorem mem_segBuffer1 {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) {v : Site G.L} :
    v ∈ segBuffer1 sh T ↔
      ∃ t : ℕ, ∃ d : ℤ, 0 < t ∧ t < G.sideLen i ∧ -1 ≤ d ∧ d ≤ 1 ∧
        segOffsetPoint sh T t d = v := by
  simp only [segBuffer1, segBufferWith, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨t, d, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    exact ⟨t, d, h1, h2, by exact_mod_cast h3, by exact_mod_cast h4, rfl⟩
  · rintro ⟨t, d, h1, h2, h3, h4, rfl⟩
    exact ⟨t, d, ⟨⟨h1, h2⟩, ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩, rfl⟩

/-- `segBuffer1 ⊆ segBuffer`. -/
theorem segBuffer1_subset_segBuffer {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    segBuffer1 sh T ⊆ segBuffer sh T := by
  refine Finset.image_subset_image (Finset.product_subset_product_right ?_)
  intro d hd
  simp only [Finset.mem_Icc] at hd ⊢
  omega

/-- `segInterior sh T ⊆ segBuffer sh T`. -/
theorem segInterior_subset_segBuffer {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    segInterior sh T ⊆ segBuffer sh T := by
  intro v hv
  simp only [segInterior, Finset.mem_image] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact Finset.mem_image.mpr ⟨(t, 0), Finset.mem_product.mpr ⟨ht, by simp⟩, rfl⟩

/-- The four endpoint-adjacent vertices `{1, 2, s - 2, s - 1}` of segment `T`. -/
def segEndPortalSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    Finset (Site G.L) :=
  {segPoint sh T 1, segPoint sh T 2, segPoint sh T (G.sideLen i - 2),
    segPoint sh T (G.sideLen i - 1)}

/-- Membership characterization for `segEndPortalSites`. -/
theorem mem_segEndPortalSites {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i)
    {v : Site G.L} :
    v ∈ segEndPortalSites sh T ↔
      v = segPoint sh T 1 ∨ v = segPoint sh T 2 ∨
      v = segPoint sh T (G.sideLen i - 2) ∨ v = segPoint sh T (G.sideLen i - 1) := by
  simp [segEndPortalSites]

/-- `segEndPortalSites` has cardinality at most `4`. -/
theorem card_segEndPortalSites_le {G : GridSpec} (sh : Shift G) {i : ℕ} (T : Segment G i) :
    (segEndPortalSites sh T).card ≤ 4 := by
  unfold segEndPortalSites
  calc ({_, _, _, _} : Finset (Site G.L)).card
      ≤ ({_, _, _} : Finset (Site G.L)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({_, _} : Finset (Site G.L)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({_} : Finset (Site G.L)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

private theorem mem_segBuffer_sdiff_segSites {G : GridSpec} (sh : Shift G) {j : ℕ}
    (T' : Segment G j) {v : Site G.L} (hv : v ∈ segBuffer sh T' \ segSites sh T') :
    ∃ (t' : ℕ) (d : ℤ), 0 < t' ∧ t' < G.sideLen j ∧
      (d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2) ∧ v = segOffsetPoint sh T' t' d := by
  rw [Finset.mem_sdiff] at hv
  rcases hv with ⟨hbuf, hnot⟩
  simp only [segBuffer, segBufferWith, Finset.mem_image, Finset.mem_product, Finset.mem_Ioo,
    Finset.mem_Icc] at hbuf
  obtain ⟨⟨t', d⟩, ⟨⟨ht1, ht2⟩, ⟨hd1, hd2⟩⟩, rfl⟩ := hbuf
  have hd0 : d ≠ 0 := by
    intro h0; subst h0
    apply hnot
    exact Finset.mem_image.mpr ⟨t', Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨t', d, ht1, ht2, ?_, rfl⟩
  omega

private theorem parallel_buffer_impossible {G : GridSpec} {i j : ℕ} {d : ℤ}
    (hd : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2) (p₁ p₂ : ℕ)
    (heq : (d : ZMod G.L) =
      ((p₁ * G.sideLen i : ℕ) : ZMod G.L) - ((p₂ * G.sideLen j : ℕ) : ZMod G.L)) : False := by
  obtain ⟨a₁, ha₁⟩ := G.s₀_dvd_sideLen i
  obtain ⟨a₂, ha₂⟩ := G.s₀_dvd_sideLen j
  refine G.small_offset_ne_sub_mul G.hs₀ G.s₀_dvd_L hd (a₁ := p₁ * a₁) (a₂ := p₂ * a₂) ?_
  rw [heq, ha₁, ha₂]
  push_cast
  ring

private theorem perp_ge_impossible {G : GridSpec} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.i₀)
    {t' : ℕ} (ht'1 : 0 < t') (ht'2 : t' < G.sideLen j) (orig p₁ p₂ : ℕ)
    (heq : ((orig + p₁ * G.sideLen i : ℕ) : ZMod G.L) =
      ((orig + p₂ * G.sideLen j + t' : ℕ) : ZMod G.L)) : False := by
  obtain ⟨r, hr⟩ := G.sideLen_dvd_sideLen hij hj
  have hZ : (G.L : ℤ) ∣ (((orig + p₁ * G.sideLen i : ℕ) : ℤ) -
      ((orig + p₂ * G.sideLen j + t' : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at heq ⊢
    exact sub_eq_zero.mpr heq
  have hsj : (G.sideLen j : ℤ) ∣ (G.L : ℤ) := Int.ofNat_dvd.mpr (G.sideLen_dvd_L hj)
  have h1 : (G.sideLen j : ℤ) ∣ ((p₁ * G.sideLen i : ℕ) : ℤ) -
      ((p₂ * G.sideLen j : ℕ) : ℤ) - (t' : ℤ) := by
    have h := hsj.trans hZ
    convert h using 1
    push_cast; ring
  have h2 : (G.sideLen j : ℤ) ∣ ((p₁ * G.sideLen i : ℕ) : ℤ) -
      ((p₂ * G.sideLen j : ℕ) : ℤ) := by
    rw [hr]; push_cast
    exact dvd_sub ⟨(p₁ : ℤ) * (r : ℤ), by ring⟩ ⟨(p₂ : ℤ), by ring⟩
  have ht'dvd : G.sideLen j ∣ t' := Int.ofNat_dvd.mp (by simpa using dvd_sub h2 h1)
  have := Nat.le_of_dvd ht'1 ht'dvd
  omega

/-- **Lemma `lem:bufferproperties`, Part 1 (`main.tex:345`)**: if `T'` has level `j ≥ i = level(T)`,
then `(B_{T'} \ T') ∩ T = ∅`. -/
theorem buffer_disjoint_of_level_ge {G : GridSpec} (sh : Shift G)
    {i j : ℕ} (_hi : i ≤ G.i₀) (hij : i ≤ j) (hj : j ≤ G.i₀)
    (T : Segment G i) (T' : Segment G j) :
    Disjoint (segBuffer sh T' \ segSites sh T') (segSites sh T) := by
  rw [Finset.disjoint_left]
  intro v hvBuf hvT
  obtain ⟨t', d, ht'1, ht'2, hd, rfl⟩ := mem_segBuffer_sdiff_segSites sh T' hvBuf
  simp only [segSites, Finset.mem_image, Finset.mem_range] at hvT
  obtain ⟨t, _, htEq⟩ := hvT
  cases ho' : T'.orient with
  | horiz =>
    cases ho : T.orient with
    | horiz =>
      have hy := congrArg Prod.snd htEq
      simp only [segPoint, segOffsetPoint, ho', ho, Int.cast_zero, add_zero] at hy
      refine parallel_buffer_impossible (G := G) (i := i) (j := j) hd
        T.linePos.val T'.linePos.val ?_
      push_cast at hy ⊢; linear_combination -hy
    | vert =>
      have hx := congrArg Prod.fst htEq
      simp only [segPoint, segOffsetPoint, ho', ho, Int.cast_zero, add_zero] at hx
      exact perp_ge_impossible hij hj ht'1 ht'2 sh.xOriginNat T.linePos.val T'.segPos.val hx
  | vert =>
    cases ho : T.orient with
    | vert =>
      have hx := congrArg Prod.fst htEq
      simp only [segPoint, segOffsetPoint, ho', ho, Int.cast_zero, add_zero] at hx
      refine parallel_buffer_impossible (G := G) (i := i) (j := j) hd
        T.linePos.val T'.linePos.val ?_
      push_cast at hx ⊢; linear_combination -hx
    | horiz =>
      have hy := congrArg Prod.snd htEq
      simp only [segPoint, segOffsetPoint, ho', ho, Int.cast_zero, add_zero] at hy
      exact perp_ge_impossible hij hj ht'1 ht'2 sh.yOriginNat T.linePos.val T'.segPos.val hy

/-- **Lemma `lem:bufferproperties`, Part 2 (site containment)**: for any level-`j` segment `T'`
with `j < i ≤ i₀`, `(B_{T'} \ T') ∩ T` is contained in the four endpoint-adjacent vertices
`segEndPortalSites sh T = {1, 2, s - 2, s - 1}`. -/
theorem lowerLevel_buffer_inter_subset_endPortals {G : GridSpec} (sh : Shift G)
    {i j : ℕ} (hi : i ≤ G.i₀) (hji : j < i)
    (T : Segment G i) (T' : Segment G j) :
    (segBuffer sh T' \ segSites sh T') ∩ segSites sh T ⊆ segEndPortalSites sh T := by
  intro v hv
  rw [Finset.mem_inter] at hv
  rcases hv with ⟨hvBuf, hvT⟩
  obtain ⟨t', d, _, _, hd, hvEq⟩ := mem_segBuffer_sdiff_segSites sh T' hvBuf
  simp only [segSites, Finset.mem_image, Finset.mem_range] at hvT
  obtain ⟨t, ht, hvT_eq⟩ := hvT
  have htEq : segPoint sh T t = segOffsetPoint sh T' t' d := hvT_eq.trans hvEq
  obtain ⟨r, hr⟩ := G.sideLen_dvd_sideLen (Nat.le_of_lt hji) hi
  have hcheck_t :
      (((T.segPos.val * G.sideLen i + t : ℕ) : ZMod G.L) =
        ((T'.linePos.val * G.sideLen j : ℕ) : ZMod G.L) + (d : ZMod G.L)) →
      segPoint sh T t ∈ segEndPortalSites sh T := by
    intro hcoord
    rcases (by omega : t < G.sideLen i ∨ t = G.sideLen i) with htlt | hteq
    · have hres := G.small_offset_mod_cases (G.three_le_sideLen i) (G.sideLen_dvd_L hi) htlt hd
        (a₁ := T'.linePos.val * r) (a₂ := T.segPos.val) (by
          rw [hr] at hcoord; push_cast at hcoord ⊢; linear_combination hcoord)
      simp only [segEndPortalSites, Finset.mem_insert, Finset.mem_singleton]
      rcases hres with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · subst hteq
      exfalso
      refine G.small_offset_ne_sub_mul (G.three_le_sideLen i) (G.sideLen_dvd_L hi) hd
        (a₁ := T.segPos.val + 1) (a₂ := T'.linePos.val * r) ?_
      rw [hr] at hcoord; push_cast at hcoord ⊢; linear_combination -hcoord
  rw [← hvT_eq]
  cases ho : T.orient with
  | horiz =>
    cases ho' : T'.orient with
    | horiz =>
      exfalso
      have hy := congrArg Prod.snd htEq
      simp only [segPoint, segOffsetPoint, ho, ho', Int.cast_zero, add_zero] at hy
      refine parallel_buffer_impossible (G := G) (i := i) (j := j) hd
        T.linePos.val T'.linePos.val ?_
      push_cast at hy ⊢; linear_combination -hy
    | vert =>
      have hx := congrArg Prod.fst htEq
      simp only [segPoint, segOffsetPoint, ho, ho', Int.cast_zero, add_zero] at hx
      refine hcheck_t ?_
      push_cast at hx ⊢; linear_combination hx
  | vert =>
    cases ho' : T'.orient with
    | vert =>
      exfalso
      have hx := congrArg Prod.fst htEq
      simp only [segPoint, segOffsetPoint, ho, ho', Int.cast_zero, add_zero] at hx
      refine parallel_buffer_impossible (G := G) (i := i) (j := j) hd
        T.linePos.val T'.linePos.val ?_
      push_cast at hx ⊢; linear_combination -hx
    | horiz =>
      have hy := congrArg Prod.snd htEq
      simp only [segPoint, segOffsetPoint, ho, ho', Int.cast_zero, add_zero] at hy
      refine hcheck_t ?_
      push_cast at hy ⊢; linear_combination hy

/-- **Lemma `lem:bufferproperties`, Part 2 (`main.tex:346`)**: the union of `(B_{T'} \ T')` over
all lower-level segments `T'` (`level(T') < i`) intersects `T` in at most `A = 4 * q` qubits. -/
theorem card_lowerLevel_buffers_inter_le {G : GridSpec} (sh : Shift G)
    {i : ℕ} (hi : i ≤ G.i₀) (T : Segment G i) :
    ((siteQubits G.q
        ((Finset.Ico 1 i).biUnion fun j ↦
          Finset.univ.biUnion fun T' : Segment G j ↦
            segBuffer sh T' \ segSites sh T')) ∩
      siteQubits G.q (segSites sh T)).card ≤ 4 * G.q := by
  have hsub : siteQubits G.q
        ((Finset.Ico 1 i).biUnion fun j ↦
          Finset.univ.biUnion fun T' : Segment G j ↦
            segBuffer sh T' \ segSites sh T') ∩
      siteQubits G.q (segSites sh T) ⊆
      siteQubits G.q (segEndPortalSites sh T) := by
    intro ⟨v, b⟩ hv
    simp only [Finset.mem_inter, mem_siteQubits, Finset.mem_biUnion, Finset.mem_Ico,
      Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨⟨j, ⟨_, hji⟩, T', hvBuf⟩, hvT⟩ := hv
    exact lowerLevel_buffer_inter_subset_endPortals sh hi hji T T'
      (Finset.mem_inter.mpr ⟨hvBuf, hvT⟩)
  calc _ ≤ (siteQubits G.q (segEndPortalSites sh T)).card := Finset.card_le_card hsub
    _ = (segEndPortalSites sh T).card * G.q := card_siteQubits _
    _ ≤ 4 * G.q := Nat.mul_le_mul_right G.q (card_segEndPortalSites_le sh T)

end Papers.arxiv_2606_18145
