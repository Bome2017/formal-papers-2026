module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.Herringbone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chunks, Rectangular Regions, Lemmas 11–12, and Chunked Spines (`§4.3`, Appendix D)

This module formalizes the second half of Section 4.3 (`main.tex:493-564`) and Appendix D
(`main.tex:1033-1097`) of Reed Phillips, *The Quantum Query Complexity of Finding a Tarski Fixed
Point on the 2D Grid* (`arXiv:2604.08223`):

1. **Chunks, region boundaries, and rectangular regions** (`def:chunks-regions`,
   `lem:region-boundary-size-n`, `lem:region-shape-rectangular`, `main.tex:493-509`,
   `main.tex:529-564`):
   - `tarskiGridSize`, `boundarySet`, `gridRegion`, `chunkSum`, `chunkLow`, `chunkHigh`,
     `boundaryPoint`, `region_boundary_size_n` (Lemma 11), and `region_shape_rectangular`
     (Lemma 12).
2. **Chunked spines** (`def:chunked-spine`, `main.tex:512-525`):
   - `chunkedWaypointIdx`, `chunkedWaypoint`, `chunkedSpine`, `isValidSpine_chunkedSpine`,
     `chunkedSpine_at_boundary`, `chunkedSpine_initial_segment`, `chunkedSpine_final_segment`, and
     `chunkedSpine_region_segment`.
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function

/-- Rescaled grid side length `n' = n(n^2 + n - 1)` (`def:chunks-regions`, `main.tex:495`). -/
@[expose] def tarskiGridSize (n : ℕ) : ℕ :=
  n * (n ^ 2 + n - 1)

/-- Explicit polynomial formula `tarskiGridSize n = n * (n ^ 2 + n - 1)`. -/
theorem tarskiGridSize_eq (n : ℕ) : tarskiGridSize n = n * (n ^ 2 + n - 1) :=
  rfl

theorem tarskiGridSize_eq_chunk_top {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * (n * (n + 2)) + n = tarskiGridSize n := by
  dsimp only [tarskiGridSize]
  have h1 : n ^ 2 + n ≥ 1 := by nlinarith
  zify [hn, h1]
  ring

theorem pos_tarskiGridSize {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tarskiGridSize n := by
  have := tarskiGridSize_eq_chunk_top hn
  omega

/-- Region boundary set `B^c = {(x, y) ∈ [n']² | x + y = c ∧ |x - y| ≤ n - 1}`
(`def:chunks-regions`, `main.tex:496-498`, indexed by `0`-based coordinate sum `c`). -/
@[expose] def boundarySet (n c : ℕ) : Set (GridLattice (tarskiGridSize n) 2) :=
  {w | grid2Sum w = c ∧
    |((w 0).val : ℤ) - ((w 1).val : ℤ)| ≤ (n : ℤ) - 1}

/-- Grid region `R(c, d)` spanned by grid lines from `u ∈ B^c` to `v ∈ B^d` (`u ≤ v`)
(`def:chunks-regions`, `main.tex:500-502`). -/
@[expose] def gridRegion (n c d : ℕ) : Set (GridLattice (tarskiGridSize n) 2) :=
  {w | ∃ u ∈ boundarySet n c, ∃ v ∈ boundarySet n d, ∃ huv : u ≤ v,
    ∃ hcw : grid2Sum u ≤ grid2Sum w, ∃ hwd : grid2Sum w ≤ grid2Sum v,
      w = gridLine huv hcw hwd}

/-- Coordinate sum `2(n - 1)p + (n - 1)` of the `p`-th region boundary (`0 ≤ p ≤ n(n + 2)`),
corresponding to `1`-indexed `2(n - 1)p + n + 1` (`main.tex:505-506`, `main.tex:531`). -/
@[expose] def chunkSum (n p : ℕ) : ℕ :=
  2 * (n - 1) * p + (n - 1)

/-- Explicit formula `chunkSum n p = 2 * (n - 1) * p + (n - 1)`. -/
theorem chunkSum_eq (n p : ℕ) : chunkSum n p = 2 * (n - 1) * p + (n - 1) :=
  rfl

/-- Lower coordinate sum `\textsc{Low}(i, j)` of region `j : Fin (n + 2)` in chunk `i : Fin n`
(`def:chunks-regions`, `main.tex:505`). -/
@[expose] def chunkLow (n : ℕ) (i : Fin n) (j : Fin (n + 2)) : ℕ :=
  chunkSum n ((n + 2) * i.val + j.val)

/-- Explicit formula for `chunkLow n i j` via `chunkSum`. -/
theorem chunkLow_eq (n : ℕ) (i : Fin n) (j : Fin (n + 2)) :
    chunkLow n i j = chunkSum n ((n + 2) * i.val + j.val) :=
  rfl

/-- Upper coordinate sum `\textsc{High}(i, j)` of region `j : Fin (n + 2)` in chunk `i : Fin n`
(`def:chunks-regions`, `main.tex:506`). -/
@[expose] def chunkHigh (n : ℕ) (i : Fin n) (j : Fin (n + 2)) : ℕ :=
  chunkSum n ((n + 2) * i.val + j.val + 1)

/-- Explicit formula for `chunkHigh n i j` via `chunkSum`. -/
theorem chunkHigh_eq (n : ℕ) (i : Fin n) (j : Fin (n + 2)) :
    chunkHigh n i j = chunkSum n ((n + 2) * i.val + j.val + 1) :=
  rfl

theorem chunkIdx_le {n : ℕ} (c : Fin n) (d : Fin (n + 2)) :
    (n + 2) * c.val + d.val ≤ n * (n + 2) := by
  have := c.isLt; have := d.isLt; nlinarith

theorem chunkIdx_succ_le {n : ℕ} (c : Fin n) (d : Fin (n + 2)) :
    (n + 2) * c.val + d.val + 1 ≤ n * (n + 2) := by
  have := c.isLt; have := d.isLt; nlinarith

/-- Explicit `j`-th element `B^{2(n-1)p + n + 1}_j` (`j : Fin n`) of the `p`-th region boundary
(`eq:B-elements-characterization`, `main.tex:537`). -/
@[expose] def boundaryPoint {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) (j : Fin n) :
    GridLattice (tarskiGridSize n) 2 :=
  have htop := tarskiGridSize_eq_chunk_top hn
  have hmul : (n - 1) * p ≤ (n - 1) * (n * (n + 2)) := Nat.mul_le_mul_left (n - 1) hp
  mkGrid2 ⟨(n - 1) * p + j.val, by have := j.isLt; omega⟩
    ⟨(n - 1) * p + (n - 1 - j.val), by have := j.isLt; omega⟩

@[simp]
theorem boundaryPoint_zero_val {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) (j : Fin n) :
    (boundaryPoint hn hp j 0).val = (n - 1) * p + j.val := by
  simp [boundaryPoint]

@[simp]
theorem boundaryPoint_one_val {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) (j : Fin n) :
    (boundaryPoint hn hp j 1).val = (n - 1) * p + (n - 1 - j.val) := by
  simp [boundaryPoint]

@[simp]
theorem grid2Sum_boundaryPoint {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) (j : Fin n) :
    grid2Sum (boundaryPoint hn hp j) = chunkSum n p := by
  have hj := j.isLt
  have h2p : 2 * (n - 1) * p = 2 * ((n - 1) * p) := mul_assoc 2 (n - 1) p
  rw [grid2Sum_apply, boundaryPoint_zero_val, boundaryPoint_one_val]
  dsimp only [chunkSum]
  omega

theorem boundaryPoint_injective {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) :
    Function.Injective (boundaryPoint hn hp) := by
  intro j₁ j₂ h
  have h0 := congrArg (fun w ↦ (w 0).val) h
  simp only [boundaryPoint_zero_val] at h0
  exact Fin.ext (by omega)

theorem boundaryPoint_le_of_lt_step {n : ℕ} (hn : 1 ≤ n) {p q : ℕ} (hpq : p < q)
    (hq : q ≤ n * (n + 2)) (a b : Fin n) :
    boundaryPoint hn (hpq.le.trans hq) a ≤ boundaryPoint hn hq b := by
  rw [grid2_le_iff]
  have ha := a.isLt
  have hb := b.isLt
  have hmul : (n - 1) * p + (n - 1) ≤ (n - 1) * q := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left (n - 1) hpq
  simp only [boundaryPoint_zero_val, boundaryPoint_one_val]
  exact ⟨by omega, by omega⟩

theorem boundaryPoint_le_of_eq_idx {n : ℕ} (hn : 1 ≤ n) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ n * (n + 2)) (a : Fin n) :
    boundaryPoint hn (hpq.trans hq) a ≤ boundaryPoint hn hq a := by
  rw [grid2_le_iff]
  have hmul : (n - 1) * p ≤ (n - 1) * q := Nat.mul_le_mul_left (n - 1) hpq
  simp only [boundaryPoint_zero_val, boundaryPoint_one_val]
  exact ⟨by omega, by omega⟩

/-- **Lemma 11** (`lem:region-boundary-size-n`, `main.tex:529-539`, `main.tex:1033-1063`):
for `1 ≤ n` and `0 ≤ p ≤ n(n + 2)`, `boundarySet n (chunkSum n p)` consists precisely of the `n`
points `boundaryPoint hn hp j` (`j : Fin n`), ordered by strictly increasing `x`-coordinate, and has
cardinality `n`. -/
theorem region_boundary_size_n {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) :
    boundarySet n (chunkSum n p) = Set.range (boundaryPoint hn hp) ∧
      Nat.card (boundarySet n (chunkSum n p)) = n ∧
      StrictMono (fun j : Fin n ↦ (boundaryPoint hn hp j 0).val) := by
  have h2p : 2 * (n - 1) * p = 2 * ((n - 1) * p) := mul_assoc 2 (n - 1) p
  have hset : boundarySet n (chunkSum n p) = Set.range (boundaryPoint hn hp) := by
    ext w
    rw [Set.mem_range]
    change (grid2Sum w = chunkSum n p ∧
      |((w 0).val : ℤ) - ((w 1).val : ℤ)| ≤ (n : ℤ) - 1) ↔ _
    constructor
    · rintro ⟨hsum, habs⟩
      rw [abs_le] at habs
      rw [grid2Sum_apply] at hsum
      dsimp only [chunkSum] at hsum
      have hx_lo : (n - 1) * p ≤ (w 0).val := by omega
      have hx_hi : (w 0).val < (n - 1) * p + n := by omega
      let j : Fin n := ⟨(w 0).val - (n - 1) * p, by omega⟩
      refine ⟨j, ?_⟩
      apply grid2_ext <;> simp only [boundaryPoint_zero_val, boundaryPoint_one_val, j] <;> omega
    · rintro ⟨j, rfl⟩
      refine ⟨grid2Sum_boundaryPoint hn hp j, ?_⟩
      rw [abs_le]
      have hj := j.isLt
      simp only [boundaryPoint_zero_val, boundaryPoint_one_val]
      omega
  refine ⟨hset, ?_, fun j₁ j₂ hj ↦ by
    have : j₁.val < j₂.val := hj
    simp only [boundaryPoint_zero_val]; omega⟩
  rw [hset, Nat.card_range_of_injective (boundaryPoint_injective hn hp), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Exact evaluation of `gridLine` between aligned boundary points `B^p_ℓ` and `B^q_ℓ` (`p < q`),
used in Lemma 12 and in splicing chunked spines (`main.tex:1087-1095`). -/
theorem gridLineIntX_boundaryPoint_same {n : ℕ} (hn : 2 ≤ n) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ n * (n + 2)) (ℓ : Fin n) (c : ℤ) :
    gridLineIntX (boundaryPoint (by omega) (hpq.le.trans hq) ℓ)
      (boundaryPoint (by omega) hq ℓ) c =
      (ℓ.val : ℤ) + roundHalfUp (((c : ℝ) - ((n : ℝ) - 1)) / 2) := by
  have hn1 : 1 ≤ n := by omega
  set u := boundaryPoint hn1 (hpq.le.trans hq) ℓ
  set v := boundaryPoint hn1 hq ℓ
  have hub : grid2Sum u = chunkSum n p := grid2Sum_boundaryPoint hn1 (hpq.le.trans hq) ℓ
  have hvd : grid2Sum v = chunkSum n q := grid2Sum_boundaryPoint hn1 hq ℓ
  have hcs_lt : chunkSum n p < chunkSum n q :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hpq (by omega)) (n - 1)
  have hdb_ne : (chunkSum n q : ℤ) ≠ (chunkSum n p : ℤ) := by
    exact_mod_cast hcs_lt.ne'
  have hne_uv : (grid2Sum v : ℤ) ≠ (grid2Sum u : ℤ) := by
    rwa [hub, hvd]
  have hreal : gridLineRealX u v c =
      (((c : ℝ) - ((n : ℝ) - 1)) / 2) + ((ℓ.val : ℤ) : ℝ) := by
    rw [gridLineRealX_of_ne hne_uv c, hub, hvd]
    have hu0 : ((u 0).val : ℝ) = ((n : ℝ) - 1) * (p : ℝ) + (ℓ.val : ℝ) := by
      simp only [u, boundaryPoint_zero_val]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    have hv0 : ((v 0).val : ℝ) = ((n : ℝ) - 1) * (q : ℝ) + (ℓ.val : ℝ) := by
      simp only [v, boundaryPoint_zero_val]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    have hcs_p : ((chunkSum n p : ℤ) : ℝ) = 2 * ((n : ℝ) - 1) * (p : ℝ) + ((n : ℝ) - 1) := by
      dsimp only [chunkSum]
      push_cast
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hcs_q : ((chunkSum n q : ℤ) : ℝ) = 2 * ((n : ℝ) - 1) * (q : ℝ) + ((n : ℝ) - 1) := by
      dsimp only [chunkSum]
      push_cast
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hqp_ne : (q : ℝ) - (p : ℝ) ≠ 0 := by
      have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      linarith
    rw [hu0, hv0]
    push_cast
    rw [show (chunkSum n q : ℝ) = ((chunkSum n q : ℤ) : ℝ) by norm_cast,
      show (chunkSum n p : ℝ) = ((chunkSum n p : ℤ) : ℝ) by norm_cast, hcs_p, hcs_q]
    have hden2 : 2 * ((n : ℝ) - 1) * (q : ℝ) + ((n : ℝ) - 1) -
        (2 * ((n : ℝ) - 1) * (p : ℝ) + ((n : ℝ) - 1)) =
        2 * ((n : ℝ) - 1) * ((q : ℝ) - (p : ℝ)) := by ring
    rw [hden2]
    field_simp [hn1_ne, hqp_ne]
    ring
  rw [gridLineIntX_eq_roundHalfUp, hreal, roundHalfUp_add_intCast]
  ring

/-- **Lemma 12** (`lem:region-shape-rectangular`, `main.tex:553-556`, `main.tex:1065-1097`):
if `w` lies in region `j` of chunk `i`, then there exists `ℓ : Fin n` such that for all
`c₁, d₁, c₂, d₂` with `\textsc{Low}(c₁, d₁) ≤ \textsc{Low}(i, j)` and
`\textsc{High}(i, j) ≤ \textsc{High}(c₂, d₂)`, `w` lies on the grid line from
`B^{\textsc{Low}(c₁, d₁)}_ℓ` to `B^{\textsc{High}(c₂, d₂)}_ℓ`. -/
theorem region_shape_rectangular {n : ℕ} (i : Fin n) (j : Fin (n + 2))
    {w : GridLattice (tarskiGridSize n) 2}
    (hw : w ∈ gridRegion n (chunkLow n i j) (chunkHigh n i j)) :
    ∃ (hn : 1 ≤ n) (ℓ : Fin n),
      ∀ (c₁ : Fin n) (d₁ : Fin (n + 2)) (c₂ : Fin n) (d₂ : Fin (n + 2))
        (_hlo : chunkLow n c₁ d₁ ≤ chunkLow n i j)
        (_hhi : chunkHigh n i j ≤ chunkHigh n c₂ d₂),
        ∃ (huv : boundaryPoint hn (chunkIdx_le c₁ d₁) ℓ ≤
            boundaryPoint hn (chunkIdx_succ_le c₂ d₂) ℓ)
          (hcw : grid2Sum (boundaryPoint hn (chunkIdx_le c₁ d₁) ℓ) ≤ grid2Sum w)
          (hwd : grid2Sum w ≤ grid2Sum (boundaryPoint hn (chunkIdx_succ_le c₂ d₂) ℓ)),
          w = gridLine huv hcw hwd := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  by_cases hn2 : 2 ≤ n
  · obtain ⟨u, huB, v, hvB, huv, hcw, hwd, hw_eq⟩ := hw
    set p := (n + 2) * i.val + j.val
    have hp : p ≤ n * (n + 2) := chunkIdx_le i j
    have hp1 : p + 1 ≤ n * (n + 2) := chunkIdx_succ_le i j
    have hset_p := (region_boundary_size_n hn1 hp).1
    have hset_p1 := (region_boundary_size_n hn1 hp1).1
    dsimp only [chunkLow] at huB
    dsimp only [chunkHigh] at hvB
    rw [hset_p] at huB
    rw [hset_p1] at hvB
    obtain ⟨a, rfl⟩ := huB
    obtain ⟨b, rfl⟩ := hvB
    set c := grid2Sum w
    have hub_sum : grid2Sum (boundaryPoint hn1 hp a) = chunkSum n p :=
      grid2Sum_boundaryPoint hn1 hp a
    have hvb_sum : grid2Sum (boundaryPoint hn1 hp1 b) = chunkSum n (p + 1) :=
      grid2Sum_boundaryPoint hn1 hp1 b
    have hwx : ((w 0).val : ℤ) =
        gridLineIntX (boundaryPoint hn1 hp a) (boundaryPoint hn1 hp1 b) c := by
      have h0 := gridLine_zero_int huv hcw hwd
      simpa only [← hw_eq] using h0
    let j0 : Fin n := ⟨0, hn1⟩
    let jMax : Fin n := ⟨n - 1, by omega⟩
    have hlo_00 : gridLineIntX (boundaryPoint hn1 hp j0) (boundaryPoint hn1 hp1 j0) c ≤
        gridLineIntX (boundaryPoint hn1 hp a) (boundaryPoint hn1 hp1 b) c := by
      have h1 := straight_line_monotone_left (c := (c : ℤ))
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 j0 j0)
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 a j0)
        (grid2Sum_boundaryPoint hn1 hp j0) hub_sum (grid2Sum_boundaryPoint hn1 hp1 j0)
        (Nat.cast_le.mpr (hvb_sum ▸ hwd))
        (by simp [j0])
      have h2 := straight_line_monotone_right (c := (c : ℤ))
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 a j0) huv
        hub_sum (grid2Sum_boundaryPoint hn1 hp1 j0) hvb_sum
        (Nat.cast_le.mpr (hub_sum ▸ hcw))
        (by simp [j0])
      exact h1.trans h2
    have hhi_mm : gridLineIntX (boundaryPoint hn1 hp a) (boundaryPoint hn1 hp1 b) c ≤
        gridLineIntX (boundaryPoint hn1 hp jMax) (boundaryPoint hn1 hp1 jMax) c := by
      have h1 := straight_line_monotone_left (c := (c : ℤ)) huv
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 jMax b)
        hub_sum (grid2Sum_boundaryPoint hn1 hp jMax) hvb_sum
        (Nat.cast_le.mpr (hvb_sum ▸ hwd))
        (by simp only [jMax, boundaryPoint_zero_val]; have := a.isLt; omega)
      have h2 := straight_line_monotone_right (c := (c : ℤ))
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 jMax b)
        (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p) hp1 jMax jMax)
        (grid2Sum_boundaryPoint hn1 hp jMax) hvb_sum (grid2Sum_boundaryPoint hn1 hp1 jMax)
        (Nat.cast_le.mpr (hub_sum ▸ hcw))
        (by simp only [jMax, boundaryPoint_zero_val]; have := b.isLt; omega)
      exact h1.trans h2
    rw [gridLineIntX_boundaryPoint_same hn2 (Nat.lt_succ_self p) hp1 j0 c] at hlo_00
    rw [gridLineIntX_boundaryPoint_same hn2 (Nat.lt_succ_self p) hp1 jMax c] at hhi_mm
    simp only [j0, jMax, Int.cast_natCast] at hlo_00 hhi_mm
    set r := roundHalfUp (((c : ℝ) - ((n : ℝ) - 1)) / 2)
    have hℓ_lo : 0 ≤ ((w 0).val : ℤ) - r := by omega
    have hℓ_hi : ((w 0).val : ℤ) - r < (n : ℤ) := by omega
    let ℓ : Fin n := ⟨(((w 0).val : ℤ) - r).toNat, by omega⟩
    have hℓ_val : (ℓ.val : ℤ) = ((w 0).val : ℤ) - r := Int.toNat_of_nonneg hℓ_lo
    refine ⟨hn1, ℓ, fun c₁ d₁ c₂ d₂ hlo hhi ↦ ?_⟩
    set p₁ := (n + 2) * c₁.val + d₁.val
    set p₂ := (n + 2) * c₂.val + d₂.val + 1
    have hp₁_le : p₁ ≤ p := by
      change chunkSum n p₁ ≤ chunkSum n p at hlo
      dsimp only [chunkSum] at hlo
      have : 1 ≤ n - 1 := by omega
      nlinarith
    have hp₂_ge : p + 1 ≤ p₂ := by
      change chunkSum n (p + 1) ≤ chunkSum n p₂ at hhi
      dsimp only [chunkSum] at hhi
      have : 1 ≤ n - 1 := by omega
      nlinarith
    have hp₁_lt_p₂ : p₁ < p₂ := by omega
    have huv' : boundaryPoint hn1 (chunkIdx_le c₁ d₁) ℓ ≤
        boundaryPoint hn1 (chunkIdx_succ_le c₂ d₂) ℓ :=
      boundaryPoint_le_of_eq_idx hn1 hp₁_lt_p₂.le (chunkIdx_succ_le c₂ d₂) ℓ
    have hcw' : grid2Sum (boundaryPoint hn1 (chunkIdx_le c₁ d₁) ℓ) ≤ grid2Sum w := by
      rw [grid2Sum_boundaryPoint]
      rw [hub_sum] at hcw
      change chunkSum n p₁ ≤ c
      dsimp only [chunkSum] at hcw ⊢
      nlinarith
    have hwd' : grid2Sum w ≤ grid2Sum (boundaryPoint hn1 (chunkIdx_succ_le c₂ d₂) ℓ) := by
      rw [grid2Sum_boundaryPoint]
      rw [hvb_sum] at hwd
      change c ≤ chunkSum n p₂
      dsimp only [chunkSum] at hwd ⊢
      nlinarith
    refine ⟨huv', hcw', hwd', ?_⟩
    have hx' := gridLine_zero_int huv' hcw' hwd'
    have hsame := gridLineIntX_boundaryPoint_same hn2 hp₁_lt_p₂ (chunkIdx_succ_le c₂ d₂) ℓ c
    simp only [Int.cast_natCast] at hsame
    have hx'' : ((gridLine huv' hcw' hwd' 0).val : ℤ) = (ℓ.val : ℤ) + r := hx'.trans hsame
    have hs'' : (gridLine huv' hcw' hwd' 0).val + (gridLine huv' hcw' hwd' 1).val =
        (w 0).val + (w 1).val :=
      (grid2Sum_apply _).symm.trans ((grid2Sum_gridLine huv' hcw' hwd').trans (grid2Sum_apply w))
    exact grid2_ext (by omega) (by omega)
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    refine ⟨le_rfl, ⟨0, Nat.zero_lt_one⟩, fun c₁ d₁ c₂ d₂ _ _ ↦ ?_⟩
    have heq_all : ∀ a b : GridLattice (tarskiGridSize 1) 2, a = b := by
      intro a b
      have ha0 : (a 0).val < 1 := (a 0).isLt
      have hb0 : (b 0).val < 1 := (b 0).isLt
      have ha1 : (a 1).val < 1 := (a 1).isLt
      have hb1 : (b 1).val < 1 := (b 1).isLt
      exact grid2_ext (by omega) (by omega)
    exact ⟨fun k ↦ le_of_eq (congrFun (heq_all _ _) k),
      le_of_eq (congrArg grid2Sum (heq_all _ _)),
      le_of_eq (congrArg grid2Sum (heq_all _ _)),
      heq_all w _⟩

/-- Boundary index `idx(p) : Fin n` visited by the chunked spine at the `p`-th region boundary
(`0 ≤ p ≤ n(n + 2)`): in chunk `i = p / (n + 2)` at local offset `r = p % (n + 2)`, it equals
`C i` for `r ≤ (C i).val + 1` and `C (i + 1)` for `r ≥ (C i).val + 2`, with `C n` at
`p = n(n + 2)` (`def:chunked-spine`, `main.tex:512-525`). -/
@[expose] def chunkedWaypointIdx {n : ℕ} (C : Fin (n + 1) → Fin n) (p : ℕ) : Fin n :=
  if hp : p < n * (n + 2) then
    let i : ℕ := p / (n + 2)
    let r : ℕ := p % (n + 2)
    have hi : i < n := Nat.div_lt_of_lt_mul (by linarith)
    if r ≤ (C ⟨i, by omega⟩).val + 1 then
      C ⟨i, by omega⟩
    else
      C ⟨i + 1, by omega⟩
  else
    C ⟨n, by omega⟩

/-- Evaluation of `chunkedWaypointIdx C p` for `p < n * (n + 2)`. -/
theorem chunkedWaypointIdx_of_lt {n : ℕ} (C : Fin (n + 1) → Fin n) {p : ℕ}
    (hp : p < n * (n + 2)) :
    chunkedWaypointIdx C p =
      if p % (n + 2) ≤ (C ⟨p / (n + 2), by
          have := Nat.div_lt_of_lt_mul (m := p) (n := n + 2) (k := n) (by linarith)
          omega⟩).val + 1 then
        C ⟨p / (n + 2), by
          have := Nat.div_lt_of_lt_mul (m := p) (n := n + 2) (k := n) (by linarith)
          omega⟩
      else
        C ⟨p / (n + 2) + 1, by
          have := Nat.div_lt_of_lt_mul (m := p) (n := n + 2) (k := n) (by linarith)
          omega⟩ := by
  dsimp only [chunkedWaypointIdx]
  exact dite_eq_left hp

/-- Evaluation of `chunkedWaypointIdx C p` for `n * (n + 2) ≤ p`. -/
theorem chunkedWaypointIdx_of_ge {n : ℕ} (C : Fin (n + 1) → Fin n) {p : ℕ}
    (hp : n * (n + 2) ≤ p) :
    chunkedWaypointIdx C p = C ⟨n, Nat.lt_succ_self n⟩ := by
  dsimp only [chunkedWaypointIdx]
  exact dite_eq_right (not_lt.mpr hp)

/-- Waypoint `W_r` (`0 ≤ r ≤ n(n + 2) + 2`) of the chunked spine:
`W_0 = (0, 0)`, `W_{p + 1} = B^{chunkSum n p}_{chunkedWaypointIdx C p}` (`0 ≤ p ≤ n(n + 2)`), and
`W_{n(n + 2) + 2} = (n' - 1, n' - 1)`. -/
def chunkedWaypoint {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (r : Fin (n * (n + 2) + 3)) : GridLattice (tarskiGridSize n) 2 :=
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize (by omega)
  if _hr0 : r.val = 0 then
    mkGrid2 ⟨0, hn'⟩ ⟨0, hn'⟩
  else if _hrMax : r.val ≤ n * (n + 2) + 1 then
    boundaryPoint (by omega) (p := r.val - 1) (by omega) (chunkedWaypointIdx C (r.val - 1))
  else
    mkGrid2 ⟨tarskiGridSize n - 1, by omega⟩ ⟨tarskiGridSize n - 1, by omega⟩

theorem grid2Sum_chunkedWaypoint {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (r : Fin (n * (n + 2) + 3)) :
    grid2Sum (chunkedWaypoint hn C r) =
      if r.val = 0 then 0
      else if r.val ≤ n * (n + 2) + 1 then chunkSum n (r.val - 1)
      else 2 * tarskiGridSize n - 2 := by
  dsimp only [chunkedWaypoint]
  by_cases hr0 : r.val = 0
  · simp [hr0]
  · by_cases hrMax : r.val ≤ n * (n + 2) + 1
    · simp [hr0, hrMax, grid2Sum_boundaryPoint]
    · have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize (by omega)
      simp only [hr0, hrMax, ↓reduceIte, ↓reduceDIte, grid2Sum_mkGrid2]
      omega

theorem chunkedWaypoint_step_le {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    {r : ℕ} (hr : r + 1 < n * (n + 2) + 3) :
    chunkedWaypoint hn C ⟨r, by omega⟩ ≤ chunkedWaypoint hn C ⟨r + 1, hr⟩ ∧
      grid2Sum (chunkedWaypoint hn C ⟨r, by omega⟩) <
        grid2Sum (chunkedWaypoint hn C ⟨r + 1, hr⟩) := by
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize hn1
  have htop := tarskiGridSize_eq_chunk_top hn1
  by_cases hr0 : r = 0
  · subst hr0
    constructor
    · rw [grid2_le_iff]
      dsimp only [chunkedWaypoint]
      simp only [↓reduceDIte, mkGrid2_zero, mkGrid2_one, Nat.zero_le, and_self]
    · rw [grid2Sum_chunkedWaypoint, grid2Sum_chunkedWaypoint]
      simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show 1 ≤ n * (n + 2) + 1 by omega]
      dsimp only [chunkSum]
      omega
  · by_cases hr1 : r + 1 ≤ n * (n + 2) + 1
    · constructor
      · dsimp only [chunkedWaypoint]
        have hr_le : r ≤ n * (n + 2) + 1 := by omega
        have hr1_ne : r + 1 ≠ 0 := by omega
        simp only [hr0, hr_le, hr1_ne, hr1, ↓reduceDIte, Nat.add_sub_cancel]
        exact boundaryPoint_le_of_lt_step hn1 (by omega) (by omega) _ _
      · rw [grid2Sum_chunkedWaypoint, grid2Sum_chunkedWaypoint]
        have hr_le : r ≤ n * (n + 2) + 1 := by omega
        have hr1_ne : r + 1 ≠ 0 := by omega
        simp only [hr0, hr_le, hr1_ne, hr1, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (n - 1)
    · have hr_eq : r = n * (n + 2) + 1 := by omega
      subst hr_eq
      constructor
      · rw [grid2_le_iff]
        dsimp only [chunkedWaypoint]
        simp only [show ¬ n * (n + 2) + 1 = 0 by omega, le_refl, ↓reduceDIte,
          show ¬ n * (n + 2) + 1 + 1 = 0 by omega,
          show ¬ n * (n + 2) + 1 + 1 ≤ n * (n + 2) + 1 by omega]
        let bp := boundaryPoint hn1 (p := n * (n + 2)) le_rfl
          (chunkedWaypointIdx C (n * (n + 2)))
        exact ⟨by have := (bp 0).isLt; simp only [mkGrid2_zero]; omega,
          by have := (bp 1).isLt; simp only [mkGrid2_one]; omega⟩
      · rw [grid2Sum_chunkedWaypoint, grid2Sum_chunkedWaypoint]
        simp only [show ¬ n * (n + 2) + 1 = 0 by omega, le_refl, ↓reduceIte,
          show ¬ n * (n + 2) + 1 + 1 = 0 by omega,
          show ¬ n * (n + 2) + 1 + 1 ≤ n * (n + 2) + 1 by omega, Nat.add_sub_cancel]
        dsimp only [chunkSum]
        rw [mul_assoc]
        omega

private theorem chunkedWaypoint_castSucc_le_succ {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (r : Fin (n * (n + 2) + 2)) :
    chunkedWaypoint hn C r.castSucc ≤ chunkedWaypoint hn C r.succ ∧
      grid2Sum (chunkedWaypoint hn C r.castSucc) <
        grid2Sum (chunkedWaypoint hn C r.succ) :=
  chunkedWaypoint_step_le hn C (r := r.val) (Nat.succ_lt_succ r.isLt)

private def chunkedSpineSet {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : ℕ) : Finset (Fin (n * (n + 2) + 2)) :=
  univ.filter fun r ↦ grid2Sum (chunkedWaypoint hn C r.castSucc) ≤ c

private theorem zero_mem_chunkedSpineSet {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : ℕ) : (0 : Fin (n * (n + 2) + 2)) ∈ chunkedSpineSet hn C c := by
  simp [chunkedSpineSet, grid2Sum_chunkedWaypoint]

private def chunkedSpineSeg {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : ℕ) : Fin (n * (n + 2) + 2) :=
  (chunkedSpineSet hn C c).max' ⟨0, zero_mem_chunkedSpineSet hn C c⟩

private theorem chunkedSpineSeg_lo {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n) (c : ℕ) :
    grid2Sum (chunkedWaypoint hn C (chunkedSpineSeg hn C c).castSucc) ≤ c :=
  (mem_filter.mp (max'_mem (chunkedSpineSet hn C c) ⟨0, zero_mem_chunkedSpineSet hn C c⟩)).2

private theorem chunkedSpineSeg_hi_of_lt {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    {c : ℕ} (hc : c ≤ 2 * tarskiGridSize n - 2) :
    c ≤ grid2Sum (chunkedWaypoint hn C (chunkedSpineSeg hn C c).succ) := by
  set r := chunkedSpineSeg hn C c
  by_cases hlt : r.val + 1 < n * (n + 2) + 2
  · by_contra hgt
    push Not at hgt
    let r1 : Fin (n * (n + 2) + 2) := ⟨r.val + 1, hlt⟩
    have heq1 : r1.castSucc = r.succ := Fin.ext rfl
    have hmem1 : r1 ∈ chunkedSpineSet hn C c :=
      mem_filter.mpr ⟨mem_univ _, by rw [heq1]; exact hgt.le⟩
    have hle_max : r1 ≤ r := le_max' (chunkedSpineSet hn C c) r1 hmem1
    have : r.val + 1 ≤ r.val := hle_max
    omega
  · have hr_eq : (r.succ).val = n * (n + 2) + 2 := by
      have := r.isLt; change r.val + 1 = _; omega
    rw [grid2Sum_chunkedWaypoint]
    simp only [hr_eq, show ¬ n * (n + 2) + 2 = 0 by omega,
      show ¬ n * (n + 2) + 2 ≤ n * (n + 2) + 1 by omega, ↓reduceIte]
    exact hc

/-- **Chunked spine** `\vec{s}_C : Fin (2n' - 1) → \mathcal{L}_{n'}^2` following
`C : Fin (n + 1) → Fin n` (`def:chunked-spine`, `main.tex:512-525`). By collinearity of aligned
boundary grid lines (`gridLineIntX_boundaryPoint_same`), splicing the `n(n + 2) + 2` consecutive
boundary segments agrees identically with the `3n + 2` segments of Definition 11. -/
noncomputable def chunkedSpine {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : Fin (2 * tarskiGridSize n - 1)) : GridLattice (tarskiGridSize n) 2 :=
  gridLine (chunkedWaypoint_castSucc_le_succ hn C (chunkedSpineSeg hn C c.val)).1
    (chunkedSpineSeg_lo hn C c.val)
    (chunkedSpineSeg_hi_of_lt hn C (by have := c.isLt; omega))

/-- Evaluation of `chunkedSpine` on any consecutive waypoint interval
`[grid2Sum W_r, grid2Sum W_{r + 1}]`. -/
theorem chunkedSpine_eq_gridLine_waypoint {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    {r : ℕ} (hr : r < n * (n + 2) + 2) (c : Fin (2 * tarskiGridSize n - 1))
    (hlo : grid2Sum (chunkedWaypoint hn C ⟨r, by omega⟩) ≤ c.val)
    (hhi : c.val ≤ grid2Sum (chunkedWaypoint hn C ⟨r + 1, by omega⟩)) :
    chunkedSpine hn C c =
      gridLine (chunkedWaypoint_step_le hn C (r := r) (by omega)).1 hlo hhi := by
  have hw_mono : StrictMono (fun k : Fin (n * (n + 2) + 3) ↦
      grid2Sum (chunkedWaypoint hn C k)) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦
      (chunkedWaypoint_step_le hn C (r := k.val) (Nat.succ_lt_succ k.isLt)).2
  let rFin : Fin (n * (n + 2) + 2) := ⟨r, hr⟩
  set rMax := chunkedSpineSeg hn C c.val
  have hr_in_S : rFin ∈ chunkedSpineSet hn C c.val :=
    mem_filter.mpr ⟨mem_univ _, hlo⟩
  have hr_le_rMax : r ≤ rMax.val := le_max' (chunkedSpineSet hn C c.val) rFin hr_in_S
  have hrMax_lo : grid2Sum (chunkedWaypoint hn C rMax.castSucc) ≤ c.val :=
    chunkedSpineSeg_lo hn C c.val
  by_cases h_eq : rMax.val = r
  · exact gridLine_congr (congrArg (chunkedWaypoint hn C) (Fin.ext h_eq))
      (congrArg (chunkedWaypoint hn C) (Fin.ext (by change rMax.val + 1 = r + 1; omega)))
      rfl _ _ _ _ _ _
  · have hr1_le : r + 1 ≤ rMax.val := by omega
    have hsum_le : grid2Sum (chunkedWaypoint hn C ⟨r + 1, by omega⟩) ≤
        grid2Sum (chunkedWaypoint hn C rMax.castSucc) :=
      hw_mono.monotone (Fin.le_iff_val_le_val.mpr hr1_le)
    have hc_eq_mid : c.val = grid2Sum (chunkedWaypoint hn C ⟨r + 1, by omega⟩) := by omega
    have hr1_eq_rMax : r + 1 = rMax.val := by
      by_contra hne
      have hlt : (⟨r + 1, by omega⟩ : Fin (n * (n + 2) + 3)) < rMax.castSucc :=
        Fin.lt_def.mpr (by change r + 1 < rMax.val; omega)
      have hlt_sum := hw_mono hlt
      dsimp only at hlt_sum
      omega
    have hfin_mid : rMax.castSucc = (⟨r + 1, by omega⟩ : Fin (n * (n + 2) + 3)) :=
      Fin.ext hr1_eq_rMax.symm
    have hc_eq_max : c.val = grid2Sum (chunkedWaypoint hn C rMax.castSucc) := by
      rw [hfin_mid]; exact hc_eq_mid
    have hL_left := (straight_line_valid_spine
      (chunkedWaypoint_castSucc_le_succ hn C rMax).1).1
    have hR_right := (straight_line_valid_spine
      (chunkedWaypoint_step_le hn C (r := r) (by omega)).1).2.1
    calc
      chunkedSpine hn C c = chunkedWaypoint hn C rMax.castSucc :=
        (gridLine_congr rfl rfl hc_eq_max _ _ _ _ _ _).trans hL_left
      _ = chunkedWaypoint hn C ⟨r + 1, by omega⟩ :=
        congrArg (chunkedWaypoint hn C) hfin_mid
      _ = gridLine (chunkedWaypoint_step_le hn C (r := r) (by omega)).1 hlo hhi :=
        hR_right.symm.trans (gridLine_congr rfl rfl hc_eq_mid.symm _ _ _ _ _ _)

/-- Every `chunkedSpine hn C` (`2 ≤ n`) is a valid spine in `\mathcal{L}_{n'}^2`. -/
theorem isValidSpine_chunkedSpine {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n) :
    IsValidSpine (pos_tarskiGridSize (by omega)) (chunkedSpine hn C) := by
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize (by omega)
  have hsum_all : ∀ c : Fin (2 * tarskiGridSize n - 1),
      grid2Sum (chunkedSpine hn C c) = c.val := fun c ↦ by
    dsimp only [chunkedSpine]
    exact grid2Sum_gridLine _ _ _
  refine
    { start_eq := ?_
      end_eq := ?_
      monotone := ?_
      sum_eq := hsum_all }
  · have h0 := chunkedSpine_eq_gridLine_waypoint hn C (r := 0) (by omega) ⟨0, by omega⟩
      (by simp [grid2Sum_chunkedWaypoint])
      (by simp [grid2Sum_chunkedWaypoint])
    rw [h0]
    have hleft := (straight_line_valid_spine
      (chunkedWaypoint_step_le hn C (r := 0) (by omega)).1).1
    have hw0 : chunkedWaypoint hn C ⟨0, by omega⟩ = mkGrid2 ⟨0, hn'⟩ ⟨0, hn'⟩ := by
      simp [chunkedWaypoint]
    have hc0 : (0 : ℕ) = grid2Sum (chunkedWaypoint hn C ⟨0, by omega⟩) := by
      simp [grid2Sum_chunkedWaypoint]
    exact (gridLine_congr rfl rfl hc0 _ _ _ _ _ _).trans (hleft.trans hw0)
  · have hend_sum : grid2Sum (chunkedWaypoint hn C ⟨n * (n + 2) + 2, by omega⟩) =
        2 * tarskiGridSize n - 2 := by
      rw [grid2Sum_chunkedWaypoint]
      simp only [show ¬ n * (n + 2) + 2 = 0 by omega,
        show ¬ n * (n + 2) + 2 ≤ n * (n + 2) + 1 by omega, ↓reduceIte]
    have hlo_last : grid2Sum (chunkedWaypoint hn C ⟨n * (n + 2) + 1, by omega⟩) ≤
        2 * tarskiGridSize n - 2 := by
      rw [← hend_sum]
      exact (chunkedWaypoint_step_le hn C (r := n * (n + 2) + 1) (by omega)).2.le
    have h1 := chunkedSpine_eq_gridLine_waypoint hn C (r := n * (n + 2) + 1) (by omega)
      ⟨2 * tarskiGridSize n - 2, by omega⟩ hlo_last (by rw [hend_sum])
    rw [h1]
    have hright := (straight_line_valid_spine
      (chunkedWaypoint_step_le hn C (r := n * (n + 2) + 1) (by omega)).1).2.1
    have hw_last : chunkedWaypoint hn C ⟨n * (n + 2) + 2, by omega⟩ =
        mkGrid2 ⟨tarskiGridSize n - 1, by omega⟩ ⟨tarskiGridSize n - 1, by omega⟩ := by
      dsimp only [chunkedWaypoint]
      simp only [show ¬ n * (n + 2) + 2 = 0 by omega,
        show ¬ n * (n + 2) + 2 ≤ n * (n + 2) + 1 by omega, ↓reduceDIte]
    exact (gridLine_congr rfl rfl hend_sum.symm _ _ _ _ _ _).trans (hright.trans hw_last)
  · have hstep_le : ∀ (c : ℕ) (hc : c + 1 < 2 * tarskiGridSize n - 1),
        chunkedSpine hn C ⟨c, by omega⟩ ≤ chunkedSpine hn C ⟨c + 1, hc⟩ := fun c hc ↦ by
      let r := chunkedSpineSeg hn C c
      have hr_lo : grid2Sum (chunkedWaypoint hn C ⟨r.val, by omega⟩) ≤ c :=
        chunkedSpineSeg_lo hn C c
      have hr_hi1 : c + 1 ≤ grid2Sum (chunkedWaypoint hn C ⟨r.val + 1, by omega⟩) := by
        by_cases hlt : r.val + 1 < n * (n + 2) + 2
        · by_contra hgt
          push Not at hgt
          let r1 : Fin (n * (n + 2) + 2) := ⟨r.val + 1, hlt⟩
          have hle_c : grid2Sum (chunkedWaypoint hn C r1.castSucc) ≤ c := by
            change grid2Sum (chunkedWaypoint hn C ⟨r.val + 1, _⟩) ≤ c
            omega
          have hmem1 : r1 ∈ chunkedSpineSet hn C c :=
            mem_filter.mpr ⟨mem_univ _, hle_c⟩
          have hle_max : r1 ≤ r := le_max' (chunkedSpineSet hn C c) r1 hmem1
          have : r.val + 1 ≤ r.val := hle_max
          omega
        · have hr_eq : r.val + 1 = n * (n + 2) + 2 := by have := r.isLt; omega
          rw [grid2Sum_chunkedWaypoint]
          simp only [hr_eq, show ¬ n * (n + 2) + 2 = 0 by omega,
            show ¬ n * (n + 2) + 2 ≤ n * (n + 2) + 1 by omega, ↓reduceIte]
          omega
      have hc_eq := chunkedSpine_eq_gridLine_waypoint hn C r.isLt ⟨c, by omega⟩ hr_lo
        (by dsimp only; omega)
      have hc1_eq := chunkedSpine_eq_gridLine_waypoint hn C r.isLt ⟨c + 1, hc⟩
        (by dsimp only; omega) hr_hi1
      rw [hc_eq, hc1_eq, grid2_le_iff]
      have hstep := (straight_line_valid_spine
        (chunkedWaypoint_step_le hn C (r := r.val) (by omega)).1).2.2 c hr_lo hr_hi1
      rcases hstep with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> exact ⟨by omega, by omega⟩
    have hd : ∀ (d c : ℕ) (hc : c + d < 2 * tarskiGridSize n - 1),
        chunkedSpine hn C ⟨c, by omega⟩ ≤ chunkedSpine hn C ⟨c + d, hc⟩ := by
      intro d
      induction d with
      | zero => intro c _; exact le_rfl
      | succ d ih =>
        intro c hc
        exact (ih c (by omega)).trans (by
          simpa only [Nat.add_assoc] using hstep_le (c + d) (by omega))
    intro a b hab
    have hab_val : a.val ≤ b.val := hab
    have heq_b : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ :
        Fin (2 * tarskiGridSize n - 1)) = b := Fin.ext (by dsimp only; omega)
    simpa only [Fin.eta, heq_b] using hd (b.val - a.val) a.val (by have := b.isLt; omega)

theorem chunkSum_lt_max {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n * (n + 2)) :
    chunkSum n p < 2 * tarskiGridSize n - 1 := by
  have htop := tarskiGridSize_eq_chunk_top hn
  have hmul : (n - 1) * p ≤ (n - 1) * (n * (n + 2)) := Nat.mul_le_mul_left (n - 1) hp
  dsimp only [chunkSum]
  rw [mul_assoc]
  omega

/-- Evaluation of `chunkedSpine` at the `p`-th region boundary (`0 ≤ p ≤ n(n + 2)`). -/
theorem chunkedSpine_at_boundary {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    {p : ℕ} (hp : p ≤ n * (n + 2)) :
    chunkedSpine hn C ⟨chunkSum n p, chunkSum_lt_max (by omega) hp⟩ =
      boundaryPoint (by omega) hp (chunkedWaypointIdx C p) := by
  have hw_eq : chunkedWaypoint hn C ⟨p + 1, by omega⟩ =
      boundaryPoint (by omega) hp (chunkedWaypointIdx C p) := by
    dsimp only [chunkedWaypoint]
    have hne : p + 1 ≠ 0 := by omega
    have hle : p + 1 ≤ n * (n + 2) + 1 := by omega
    simp only [hne, hle, ↓reduceDIte, Nat.add_sub_cancel]
  have hsum_w : grid2Sum (chunkedWaypoint hn C ⟨p + 1, by omega⟩) = chunkSum n p := by
    rw [hw_eq, grid2Sum_boundaryPoint]
  have hseg := chunkedSpine_eq_gridLine_waypoint hn C (r := p) (by omega)
    ⟨chunkSum n p, chunkSum_lt_max (by omega) hp⟩
    (by
      have hlt := (chunkedWaypoint_step_le hn C (r := p) (by omega)).2.le
      rw [hsum_w] at hlt
      exact hlt)
    (by rw [hsum_w])
  rw [hseg]
  have hright := (straight_line_valid_spine
    (chunkedWaypoint_step_le hn C (r := p) (by omega)).1).2.1
  exact (gridLine_congr rfl rfl hsum_w.symm _ _ _ _ _ _).trans (hright.trans hw_eq)

theorem initial_le_boundaryPoint {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    mkGrid2 ⟨0, pos_tarskiGridSize (by omega)⟩ ⟨0, pos_tarskiGridSize (by omega)⟩ ≤
      boundaryPoint (by omega) (Nat.zero_le _) j := by
  rw [grid2_le_iff]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Evaluation of `chunkedSpine` on the initial segment `(0, 0) → B^{Low(0, 0)}_{C 0}`
(`main.tex:516`). -/
theorem chunkedSpine_initial_segment {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : Fin (2 * tarskiGridSize n - 1)) (hc : c.val ≤ chunkSum n 0) :
    chunkedSpine hn C c = gridLine (c := c.val) (initial_le_boundaryPoint hn (C ⟨0, by omega⟩))
      (Nat.zero_le c.val) (by rw [grid2Sum_boundaryPoint]; exact hc) := by
  have hidx0 : chunkedWaypointIdx C 0 = C ⟨0, by omega⟩ := by
    dsimp only [chunkedWaypointIdx]
    have h0lt : 0 < n * (n + 2) := by nlinarith
    simp [h0lt]
  have hseg := chunkedSpine_eq_gridLine_waypoint hn C (r := 0) (by omega) c
    (by simp [grid2Sum_chunkedWaypoint])
    (by simp [grid2Sum_chunkedWaypoint, hc])
  rw [hseg]
  have hw0 : chunkedWaypoint hn C ⟨0, by omega⟩ =
      mkGrid2 ⟨0, pos_tarskiGridSize (by omega)⟩ ⟨0, pos_tarskiGridSize (by omega)⟩ := by
    simp [chunkedWaypoint]
  have hw1 : chunkedWaypoint hn C ⟨1, by omega⟩ =
      boundaryPoint (by omega) (Nat.zero_le _) (C ⟨0, by omega⟩) := by
    dsimp only [chunkedWaypoint]
    simp [show ¬ (1 : ℕ) = 0 by decide, show 1 ≤ n * (n + 2) + 1 by omega, hidx0]
  exact gridLine_congr hw0 hw1 rfl _ _ _ _ _ _

theorem boundaryPoint_top_le {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    boundaryPoint (by omega) le_rfl j ≤
      mkGrid2 ⟨tarskiGridSize n - 1, by have := pos_tarskiGridSize (by omega : 1 ≤ n); omega⟩
        ⟨tarskiGridSize n - 1, by have := pos_tarskiGridSize (by omega : 1 ≤ n); omega⟩ := by
  rw [grid2_le_iff]
  exact ⟨by
    have := (boundaryPoint (by omega : 1 ≤ n) le_rfl j 0).isLt
    simp only [mkGrid2_zero]; omega,
    by
    have := (boundaryPoint (by omega : 1 ≤ n) le_rfl j 1).isLt
    simp only [mkGrid2_one]; omega⟩

/-- Evaluation of `chunkedSpine` on the final segment `B^{High(n-1, n+1)}_{C n} → (n'-1, n'-1)`
(`main.tex:523`). -/
theorem chunkedSpine_final_segment {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (c : Fin (2 * tarskiGridSize n - 1)) (hc : chunkSum n (n * (n + 2)) ≤ c.val) :
    chunkedSpine hn C c = gridLine (c := c.val) (boundaryPoint_top_le hn (C ⟨n, by omega⟩))
      (by rw [grid2Sum_boundaryPoint]; exact hc)
      (by
        have := pos_tarskiGridSize (by omega : 1 ≤ n)
        have := c.isLt
        simp only [grid2Sum, mkGrid2_zero, mkGrid2_one]; omega) := by
  have hidx_top : chunkedWaypointIdx C (n * (n + 2)) = C ⟨n, by omega⟩ := by
    dsimp only [chunkedWaypointIdx]
    simp
  have hseg := chunkedSpine_eq_gridLine_waypoint hn C (r := n * (n + 2) + 1) (by omega) c
    (by
      rw [grid2Sum_chunkedWaypoint]
      simp only [show ¬ n * (n + 2) + 1 = 0 by omega, le_refl, ↓reduceIte, Nat.add_sub_cancel]
      exact hc)
    (by
      have := pos_tarskiGridSize (by omega : 1 ≤ n)
      rw [grid2Sum_chunkedWaypoint]
      simp only [show ¬ n * (n + 2) + 1 + 1 = 0 by omega,
        show ¬ n * (n + 2) + 1 + 1 ≤ n * (n + 2) + 1 by omega, ↓reduceIte]
      have := c.isLt; omega)
  rw [hseg]
  have hwL : chunkedWaypoint hn C ⟨n * (n + 2) + 1, by omega⟩ =
      boundaryPoint (by omega) le_rfl (C ⟨n, by omega⟩) := by
    dsimp only [chunkedWaypoint]
    simp [hidx_top]
  have hwR : chunkedWaypoint hn C ⟨n * (n + 2) + 1 + 1, by omega⟩ =
      mkGrid2 ⟨tarskiGridSize n - 1, by have := pos_tarskiGridSize (by omega : 1 ≤ n); omega⟩
        ⟨tarskiGridSize n - 1, by have := pos_tarskiGridSize (by omega : 1 ≤ n); omega⟩ := by
    dsimp only [chunkedWaypoint]
    simp [show ¬ n * (n + 2) + 1 + 1 ≤ n * (n + 2) + 1 by omega]
  exact gridLine_congr hwL hwR rfl _ _ _ _ _ _

theorem chunkRegion_boundaryPoint_le {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (i : Fin n) (j : Fin (n + 2)) :
    boundaryPoint (by omega) (chunkIdx_le i j)
      (chunkedWaypointIdx C ((n + 2) * i.val + j.val)) ≤
      boundaryPoint (by omega) (chunkIdx_succ_le i j)
        (chunkedWaypointIdx C ((n + 2) * i.val + j.val + 1)) :=
  boundaryPoint_le_of_lt_step (by omega) (Nat.lt_succ_self _) (chunkIdx_succ_le i j) _ _

/-- Evaluation of `chunkedSpine` inside region `j` of chunk `i` (`main.tex:518-522`). -/
theorem chunkedSpine_region_segment {n : ℕ} (hn : 2 ≤ n) (C : Fin (n + 1) → Fin n)
    (i : Fin n) (j : Fin (n + 2)) (c : Fin (2 * tarskiGridSize n - 1))
    (hlo : chunkLow n i j ≤ c.val) (hhi : c.val ≤ chunkHigh n i j) :
    chunkedSpine hn C c = gridLine (c := c.val) (chunkRegion_boundaryPoint_le hn C i j)
      (by rw [grid2Sum_boundaryPoint]; exact hlo)
      (by rw [grid2Sum_boundaryPoint]; exact hhi) := by
  set p := (n + 2) * i.val + j.val
  have hp1 : p + 1 ≤ n * (n + 2) := chunkIdx_succ_le i j
  have hseg := chunkedSpine_eq_gridLine_waypoint hn C (r := p + 1) (by omega) c
    (by
      rw [grid2Sum_chunkedWaypoint]
      simp only [show ¬ p + 1 = 0 by omega, show p + 1 ≤ n * (n + 2) + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      exact hlo)
    (by
      rw [grid2Sum_chunkedWaypoint]
      simp only [show ¬ p + 1 + 1 = 0 by omega, show p + 1 + 1 ≤ n * (n + 2) + 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel]
      exact hhi)
  rw [hseg]
  have hwL : chunkedWaypoint hn C ⟨p + 1, by omega⟩ =
      boundaryPoint (by omega) (chunkIdx_le i j) (chunkedWaypointIdx C p) := by
    dsimp only [chunkedWaypoint]
    simp [show p + 1 ≤ n * (n + 2) + 1 by omega]
  have hwR : chunkedWaypoint hn C ⟨p + 1 + 1, by omega⟩ =
      boundaryPoint (by omega) hp1 (chunkedWaypointIdx C (p + 1)) := by
    dsimp only [chunkedWaypoint]
    simp [show p + 1 + 1 ≤ n * (n + 2) + 1 by omega]
  exact gridLine_congr hwL hwR rfl _ _ _ _ _ _

end Papers.arxiv_2604_08223
