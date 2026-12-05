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

public import Papers.arxiv_2604_08223.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Herringbone Functions, Grid Lines, Chunks, and Rectangular Regions (`§4.3`, Appendix D)

This module formalizes Section 4.3 (`main.tex:392-565`) and the deferred proofs in Appendix D
(`main.tex:984-1098`) of Reed Phillips, *The Quantum Query Complexity of Finding a Tarski Fixed
Point on the 2D Grid* (`arXiv:2604.08223`):

1. **Herringbone functions** (`def:herringbone`, `main.tex:407-420`):
   - `IsValidSpine`, `AboveSpine`, `BelowSpine`, `herringbone`, `herringbone_monotone`,
     `isTarskiFixedPoint_herringbone_iff`, and `herringbone_mem_uniqueTarskiDomain`.
2. **Grid line segments and endpoint monotonicity** (`def:straight-line-segment`,
   `lem:straight-line-valid-spine`, `lem:straight-line-monotone`,
   `lem:point-sliding-contiguous-regions`, `main.tex:423-473`, `main.tex:986-1031`):
   - `roundHalfUp`, `gridLine`, `straight_line_valid_spine` (Lemma 8),
     `straight_line_monotone_left` / `straight_line_monotone_right` (Lemma 9),
     `point_sliding_contiguous_regions_right` / `point_sliding_contiguous_regions_left` (Lemma 10),
     plus `not_point_sliding_unextended_thresholds` and `not_point_sliding_at_upper_endpoint`
     (public `0`-axiom counterexamples documenting the two boundary guards in Lemma 10).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function

/-! ### 1. 2D Grid Vertices, Valid Spines, and Herringbone Functions (`main.tex:407-420`) -/

/-- Constructor for a 2D grid vertex `(x, y) ∈ \mathcal{L}_n^2`. -/
@[expose] def mkGrid2 {n : ℕ} (x y : Fin n) : GridLattice n 2 :=
  fun k ↦ if k = 0 then x else y

@[simp]
theorem mkGrid2_zero {n : ℕ} (x y : Fin n) : mkGrid2 x y 0 = x := rfl

@[simp]
theorem mkGrid2_one {n : ℕ} (x y : Fin n) : mkGrid2 x y 1 = y := rfl

theorem grid2_eq_mkGrid2 {n : ℕ} (v : GridLattice n 2) :
    v = mkGrid2 (v 0) (v 1) := by
  ext1 k
  fin_cases k <;> rfl

theorem grid2_ext {n : ℕ} {u v : GridLattice n 2}
    (h0 : (u 0).val = (v 0).val) (h1 : (u 1).val = (v 1).val) : u = v := by
  ext1 k
  fin_cases k
  · exact Fin.ext h0
  · exact Fin.ext h1

theorem grid2_le_iff {n : ℕ} {u v : GridLattice n 2} :
    u ≤ v ↔ (u 0).val ≤ (v 0).val ∧ (u 1).val ≤ (v 1).val := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ k
    fin_cases k
    · exact h0
    · exact h1

/-- Coordinate sum `(v 0).val + (v 1).val` of a 2D grid vertex `v ∈ \mathcal{L}_n^2`
(`0 ≤ grid2Sum v ≤ 2 * n - 2` when `1 ≤ n`). -/
@[expose] def grid2Sum {n : ℕ} (v : GridLattice n 2) : ℕ :=
  (v 0).val + (v 1).val

/-- Coordinate-sum formula `grid2Sum v = (v 0).val + (v 1).val`. -/
theorem grid2Sum_apply {n : ℕ} (v : GridLattice n 2) :
    grid2Sum v = (v 0).val + (v 1).val :=
  rfl

/-- Coordinate sum of `mkGrid2 x y`. -/
@[simp]
theorem grid2Sum_mkGrid2 {n : ℕ} (x y : Fin n) :
    grid2Sum (mkGrid2 x y) = x.val + y.val :=
  rfl

theorem grid2Sum_lt {n : ℕ} (hn : 1 ≤ n) (v : GridLattice n 2) :
    grid2Sum v < 2 * n - 1 := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  dsimp only [grid2Sum]
  omega

/-- A **valid spine** in `\mathcal{L}_n^2` (`1 ≤ n`, `main.tex:409`) is a monotone connected path
`s : Fin (2 * n - 1) → GridLattice n 2` from `(1, 1)` (`mkGrid2 0 0`) to `(n, n)`
(`mkGrid2 (n - 1) (n - 1)`). -/
structure IsValidSpine {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n - 1) → GridLattice n 2) : Prop where
  /-- The spine starts at the lower-left corner `(0, 0)`. -/
  start_eq : s ⟨0, by omega⟩ = mkGrid2 ⟨0, hn⟩ ⟨0, hn⟩
  /-- The spine ends at the upper-right corner `(n - 1, n - 1)`. -/
  end_eq : s ⟨2 * n - 2, by omega⟩ = mkGrid2 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
  /-- The spine is coordinatewise nondecreasing. -/
  monotone : Monotone s
  /-- At index `i`, the coordinates of `s i` sum to `i`. -/
  sum_eq : ∀ i : Fin (2 * n - 1), grid2Sum (s i) = i.val

theorem IsValidSpine.step_cases {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) {i : ℕ} (hi : i + 1 < 2 * n - 1) :
    ((s ⟨i + 1, hi⟩ 0).val = (s ⟨i, by omega⟩ 0).val + 1 ∧
      (s ⟨i + 1, hi⟩ 1).val = (s ⟨i, by omega⟩ 1).val) ∨
    ((s ⟨i + 1, hi⟩ 0).val = (s ⟨i, by omega⟩ 0).val ∧
      (s ⟨i + 1, hi⟩ 1).val = (s ⟨i, by omega⟩ 1).val + 1) := by
  have hle : s ⟨i, by omega⟩ ≤ s ⟨i + 1, hi⟩ := hs.monotone (Fin.mk_le_mk.mpr (by omega))
  have h0 : (s ⟨i, by omega⟩ 0).val ≤ (s ⟨i + 1, hi⟩ 0).val := hle 0
  have h1 : (s ⟨i, by omega⟩ 1).val ≤ (s ⟨i + 1, hi⟩ 1).val := hle 1
  have hs0 := hs.sum_eq ⟨i, by omega⟩
  have hs1 := hs.sum_eq ⟨i + 1, hi⟩
  dsimp only [grid2Sum] at hs0 hs1
  omega

/-- Literal predicate from `main.tex:419`: `v` is strictly *above* (up-left of) the spine `s` if
`v` is not on `s` and `v ≥ s i` for some `s i` with `(s i)_1 = v_1`. -/
def AboveSpine {n : ℕ} (s : Fin (2 * n - 1) → GridLattice n 2) (v : GridLattice n 2) : Prop :=
  (∀ i, v ≠ s i) ∧ ∃ i, s i 0 = v 0 ∧ s i ≤ v

/-- Literal predicate from `main.tex:419`: `v` is strictly *below* (down-right of) the spine `s` if
`v` is not on `s` and `v ≤ s i` for some `s i` with `(s i)_1 = v_1`. -/
def BelowSpine {n : ℕ} (s : Fin (2 * n - 1) → GridLattice n 2) (v : GridLattice n 2) : Prop :=
  (∀ i, v ≠ s i) ∧ ∃ i, s i 0 = v 0 ∧ v ≤ s i

theorem IsValidSpine.mem_iff_eq_at_sum {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s) (v : GridLattice n 2) :
    (∃ i, v = s i) ↔ (v 0).val = (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by
  constructor
  · rintro ⟨i, rfl⟩
    have hsum : grid2Sum (s i) = i.val := hs.sum_eq i
    have hi : (⟨grid2Sum (s i), grid2Sum_lt hn (s i)⟩ : Fin (2 * n - 1)) = i := Fin.ext hsum
    rw [hi]
  · intro hx
    refine ⟨⟨grid2Sum v, grid2Sum_lt hn v⟩, grid2_ext hx ?_⟩
    have hs_sum := hs.sum_eq ⟨grid2Sum v, grid2Sum_lt hn v⟩
    dsimp only [grid2Sum] at hs_sum hx ⊢
    omega

private theorem exists_spine_x_eq_le {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s)
    {c : ℕ} (hc : c < 2 * n - 1) {x : ℕ} (hx : x ≤ (s ⟨c, hc⟩ 0).val) :
    ∃ (i : ℕ) (hi : i < 2 * n - 1), i ≤ c ∧ (s ⟨i, hi⟩ 0).val = x := by
  induction c with
  | zero =>
    have h0 : (s ⟨0, hc⟩ 0).val = 0 := by
      have := congrFun hs.start_eq 0
      simpa using congrArg Fin.val this
    exact ⟨0, hc, le_rfl, by omega⟩
  | succ c ih =>
    have hstep := hs.step_cases hc
    by_cases hle : x ≤ (s ⟨c, by omega⟩ 0).val
    · obtain ⟨i, hi, hic, hix⟩ := ih (by omega) hle
      exact ⟨i, hi, by omega, hix⟩
    · refine ⟨c + 1, hc, le_rfl, ?_⟩
      rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private theorem exists_spine_x_eq_ge {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s)
    {c : ℕ} (hc : c < 2 * n - 1) {x : ℕ} (hx_lo : (s ⟨c, hc⟩ 0).val ≤ x) (hx_hi : x < n) :
    ∃ (i : ℕ) (hi : i < 2 * n - 1), c ≤ i ∧ (s ⟨i, hi⟩ 0).val = x := by
  have h_end : (s ⟨2 * n - 2, by omega⟩ 0).val = n - 1 := by
    have := congrFun hs.end_eq 0
    simpa using congrArg Fin.val this
  have hmain : ∀ (d c : ℕ) (hc : c < 2 * n - 1) (hd : c + d = 2 * n - 2),
      (s ⟨c, hc⟩ 0).val ≤ x → x ≤ (s ⟨c + d, by omega⟩ 0).val →
      ∃ (i : ℕ) (hi : i < 2 * n - 1), c ≤ i ∧ (s ⟨i, hi⟩ 0).val = x := by
    intro d
    induction d with
    | zero =>
      intro c hc _ h1 h2
      have h12 : (s ⟨c + 0, by omega⟩ 0).val = (s ⟨c, hc⟩ 0).val :=
        congrArg (fun k ↦ (s k 0).val) (Fin.ext (Nat.add_zero c))
      exact ⟨c, hc, le_rfl, by omega⟩
    | succ d ih =>
      intro c hc hd h1 h2
      have hstep := hs.step_cases (i := c) (by omega)
      by_cases hnext : (s ⟨c + 1, by omega⟩ 0).val ≤ x
      · obtain ⟨i, hi, hic, hix⟩ := ih (c + 1) (by omega) (by omega) hnext
          (by simpa [Nat.add_right_comm, Nat.add_assoc] using h2)
        exact ⟨i, hi, by omega, hix⟩
      · refine ⟨c, hc, le_rfl, ?_⟩
        rcases hstep with ⟨hs1, _⟩ | ⟨hs1, _⟩ <;> omega
  exact hmain (2 * n - 2 - c) c hc (by omega) hx_lo (by
    have hcd : c + (2 * n - 2 - c) = 2 * n - 2 := by omega
    have heq : (⟨c + (2 * n - 2 - c), by omega⟩ : Fin (2 * n - 1)) = ⟨2 * n - 2, by omega⟩ :=
      Fin.ext hcd
    rw [heq, h_end]; omega)

theorem IsValidSpine.aboveSpine_iff {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s) (v : GridLattice n 2) :
    AboveSpine s v ↔ (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by
  let cv : Fin (2 * n - 1) := ⟨grid2Sum v, grid2Sum_lt hn v⟩
  change AboveSpine s v ↔ (v 0).val < (s cv 0).val
  constructor
  · rintro ⟨hnot, i, hix, hle⟩
    have hne_x : (v 0).val ≠ (s cv 0).val := by
      intro heq
      obtain ⟨j, hj⟩ := (hs.mem_iff_eq_at_sum v).mpr heq
      exact hnot j hj
    have hi_le_c : i.val ≤ grid2Sum v := by
      have hsi := hs.sum_eq i
      have h0 : (s i 0).val ≤ (v 0).val := hle 0
      have h1 : (s i 1).val ≤ (v 1).val := hle 1
      dsimp only [grid2Sum] at hsi ⊢
      omega
    have hmono : (s i 0).val ≤ (s cv 0).val :=
      hs.monotone (Fin.mk_le_mk.mpr hi_le_c) 0
    have hix_val : (s i 0).val = (v 0).val := congrArg Fin.val hix
    omega
  · intro hlt
    have hnot : ∀ i, v ≠ s i := by
      intro i hi
      have heq : (v 0).val = (s cv 0).val := (hs.mem_iff_eq_at_sum v).mp ⟨i, hi⟩
      omega
    obtain ⟨i, hi, hic, hix⟩ := exists_spine_x_eq_le hs (grid2Sum_lt hn v) hlt.le
    refine ⟨hnot, ⟨i, hi⟩, Fin.ext hix, ?_⟩
    rw [grid2_le_iff]
    have hsi := hs.sum_eq ⟨i, hi⟩
    dsimp only [grid2Sum] at hsi hic
    exact ⟨by omega, by omega⟩

theorem IsValidSpine.belowSpine_iff {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s) (v : GridLattice n 2) :
    BelowSpine s v ↔ (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val < (v 0).val := by
  let cv : Fin (2 * n - 1) := ⟨grid2Sum v, grid2Sum_lt hn v⟩
  change BelowSpine s v ↔ (s cv 0).val < (v 0).val
  constructor
  · rintro ⟨hnot, i, hix, hle⟩
    have hne_x : (v 0).val ≠ (s cv 0).val := by
      intro heq
      obtain ⟨j, hj⟩ := (hs.mem_iff_eq_at_sum v).mpr heq
      exact hnot j hj
    have hc_le_i : grid2Sum v ≤ i.val := by
      have hsi := hs.sum_eq i
      have h0 : (v 0).val ≤ (s i 0).val := hle 0
      have h1 : (v 1).val ≤ (s i 1).val := hle 1
      dsimp only [grid2Sum] at hsi ⊢
      omega
    have hmono : (s cv 0).val ≤ (s i 0).val :=
      hs.monotone (Fin.mk_le_mk.mpr hc_le_i) 0
    have hix_val : (s i 0).val = (v 0).val := congrArg Fin.val hix
    omega
  · intro hgt
    have hnot : ∀ i, v ≠ s i := by
      intro i hi
      have heq : (v 0).val = (s cv 0).val := (hs.mem_iff_eq_at_sum v).mp ⟨i, hi⟩
      omega
    obtain ⟨i, hi, hci, hix⟩ := exists_spine_x_eq_ge hs (grid2Sum_lt hn v) hgt.le (v 0).isLt
    refine ⟨hnot, ⟨i, hi⟩, Fin.ext hix, ?_⟩
    rw [grid2_le_iff]
    have hsi := hs.sum_eq ⟨i, hi⟩
    dsimp only [grid2Sum] at hsi hci
    exact ⟨by omega, by omega⟩

/-- **Herringbone function** `h^{\vec{s}, j} : \mathcal{L}_n^2 → \mathcal{L}_n^2` with valid spine
`s` and fixed-point index `j : Fin (2 * n - 1)` (`def:herringbone`, `main.tex:407-420`). -/
@[expose] def herringbone {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) (v : GridLattice n 2) : GridLattice n 2 :=
  let c : Fin (2 * n - 1) := ⟨grid2Sum v, grid2Sum_lt hn v⟩
  if hlt : (v 0).val < (s c 0).val then
    mkGrid2 ⟨(v 0).val + 1, by have := (s c 0).isLt; omega⟩
      ⟨(v 1).val - 1, by
        have hsc := hs.sum_eq c
        have hv1 := (v 1).isLt
        dsimp only [c, grid2Sum] at hsc hlt
        omega⟩
  else if hgt : (s c 0).val < (v 0).val then
    mkGrid2 ⟨(v 0).val - 1, by have := (v 0).isLt; omega⟩
      ⟨(v 1).val + 1, by
        have hsc := hs.sum_eq c
        have hsc1 := (s c 1).isLt
        dsimp only [c, grid2Sum] at hsc hgt
        omega⟩
  else if hcj : c.val < j.val then
    s ⟨c.val + 1, by have := j.isLt; omega⟩
  else if hjc : j.val < c.val then
    s ⟨c.val - 1, by have := c.isLt; omega⟩
  else
    v

/-- Evaluation of `herringbone hs j v` when `(v 0).val < (s c 0).val`. -/
theorem herringbone_eq_of_lt {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hlt : (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val) :
    herringbone hs j v =
      mkGrid2 ⟨(v 0).val + 1, by
        have := (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).isLt; omega⟩
        ⟨(v 1).val - 1, by
          have hsc := hs.sum_eq ⟨grid2Sum v, grid2Sum_lt hn v⟩
          have := (v 1).isLt
          dsimp only [grid2Sum] at hsc hlt; omega⟩ := by
  unfold herringbone
  dsimp only
  exact dite_eq_left hlt

/-- Evaluation of `herringbone hs j v` when `(s c 0).val < (v 0).val`. -/
theorem herringbone_eq_of_gt {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hgt : (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val < (v 0).val) :
    herringbone hs j v =
      mkGrid2 ⟨(v 0).val - 1, by have := (v 0).isLt; omega⟩
        ⟨(v 1).val + 1, by
          have hsc := hs.sum_eq ⟨grid2Sum v, grid2Sum_lt hn v⟩
          have := (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 1).isLt
          dsimp only [grid2Sum] at hsc hgt; omega⟩ := by
  have hnl : ¬ (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by omega
  unfold herringbone
  dsimp only
  rw [dite_eq_right hnl, dite_eq_left hgt]

/-- Evaluation of `herringbone hs j v` on the spine below `j` (`grid2Sum v < j.val`). -/
theorem herringbone_eq_of_eq_lt {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hx : (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val = (v 0).val)
    (hup : grid2Sum v < j.val) :
    herringbone hs j v = s ⟨grid2Sum v + 1, by have := j.isLt; omega⟩ := by
  have hnl : ¬ (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by rw [hx]; exact lt_irrefl _
  have hng : ¬ (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val < (v 0).val := by rw [hx]; exact lt_irrefl _
  unfold herringbone
  dsimp only
  rw [dite_eq_right hnl, dite_eq_right hng, dite_eq_left hup]

/-- Evaluation of `herringbone hs j v` on the spine above `j` (`j.val < grid2Sum v`). -/
theorem herringbone_eq_of_eq_gt {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hx : (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val = (v 0).val)
    (hdn : j.val < grid2Sum v) :
    herringbone hs j v = s ⟨grid2Sum v - 1, by have := grid2Sum_lt hn v; omega⟩ := by
  have hnl : ¬ (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by rw [hx]; exact lt_irrefl _
  have hng : ¬ (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val < (v 0).val := by rw [hx]; exact lt_irrefl _
  have hnu : ¬ grid2Sum v < j.val := not_lt.mpr hdn.le
  unfold herringbone
  dsimp only
  rw [dite_eq_right hnl, dite_eq_right hng, dite_eq_right hnu, dite_eq_left hdn]

/-- Evaluation of `herringbone` on spine vertices `s i` (`main.tex:411-414`). -/
theorem herringbone_spine {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j i : Fin (2 * n - 1)) :
    herringbone hs j (s i) =
      if h1 : i.val < j.val then s ⟨i.val + 1, by have := j.isLt; omega⟩
      else if _h2 : j.val < i.val then s ⟨i.val - 1, by have := i.isLt; omega⟩
      else s i := by
  have hsum_val : grid2Sum (s i) = i.val := hs.sum_eq i
  have hsum : (⟨grid2Sum (s i), grid2Sum_lt hn (s i)⟩ : Fin (2 * n - 1)) = i := Fin.ext hsum_val
  have hnl : ¬ (s i 0).val < (s ⟨grid2Sum (s i), grid2Sum_lt hn (s i)⟩ 0).val := by
    rw [hsum]; exact lt_irrefl _
  have hng : ¬ (s ⟨grid2Sum (s i), grid2Sum_lt hn (s i)⟩ 0).val < (s i 0).val := by
    rw [hsum]; exact lt_irrefl _
  unfold herringbone
  dsimp only
  rw [dite_eq_right hnl, dite_eq_right hng]
  by_cases h1 : i.val < j.val <;> by_cases h2 : j.val < i.val <;> simp [h1, h2, hsum_val]

/-- Evaluation of `herringbone` strictly above the spine (`main.tex:415`). -/
theorem herringbone_of_aboveSpine {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hv : AboveSpine s v) :
    (herringbone hs j v 0).val = (v 0).val + 1 ∧
      (herringbone hs j v 1).val + 1 = (v 1).val := by
  have hlt := (hs.aboveSpine_iff v).mp hv
  have hsc := hs.sum_eq ⟨grid2Sum v, grid2Sum_lt hn v⟩
  rw [herringbone_eq_of_lt hs j hlt, mkGrid2_zero, mkGrid2_one]
  dsimp only [grid2Sum] at hsc hlt ⊢
  exact ⟨rfl, by omega⟩

/-- Evaluation of `herringbone` strictly below the spine (`main.tex:416`). -/
theorem herringbone_of_belowSpine {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) {v : GridLattice n 2}
    (hv : BelowSpine s v) :
    (herringbone hs j v 0).val + 1 = (v 0).val ∧
      (herringbone hs j v 1).val = (v 1).val + 1 := by
  have hgt := (hs.belowSpine_iff v).mp hv
  rw [herringbone_eq_of_gt hs j hgt, mkGrid2_zero, mkGrid2_one]
  dsimp only
  exact ⟨by omega, rfl⟩

private theorem herringbone_step_x {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) (x y : ℕ) (hx : x + 1 < n) (hy : y < n) :
    herringbone hs j (mkGrid2 ⟨x, by omega⟩ ⟨y, hy⟩) ≤
      herringbone hs j (mkGrid2 ⟨x + 1, hx⟩ ⟨y, hy⟩) := by
  set v := mkGrid2 (n := n) ⟨x, by omega⟩ ⟨y, hy⟩
  set v' := mkGrid2 (n := n) ⟨x + 1, hx⟩ ⟨y, hy⟩
  have hv_sum : grid2Sum v = x + y := by simp [v, grid2Sum]
  have hv'_sum : grid2Sum v' = x + y + 1 := by simp [v', grid2Sum]; omega
  have hc : x + y < 2 * n - 1 := by omega
  have hc' : x + y + 1 < 2 * n - 1 := by omega
  have hcv : (⟨grid2Sum v, grid2Sum_lt hn v⟩ : Fin (2 * n - 1)) = ⟨x + y, hc⟩ := Fin.ext hv_sum
  have hcv' : (⟨grid2Sum v', grid2Sum_lt hn v'⟩ : Fin (2 * n - 1)) = ⟨x + y + 1, hc'⟩ :=
    Fin.ext hv'_sum
  have hstep := hs.step_cases hc'
  have hsc := hs.sum_eq ⟨x + y, hc⟩
  have hsc' := hs.sum_eq ⟨x + y + 1, hc'⟩
  dsimp only [grid2Sum] at hsc hsc'
  set sx := (s ⟨x + y, hc⟩ 0).val
  set sy := (s ⟨x + y, hc⟩ 1).val
  set sx' := (s ⟨x + y + 1, hc'⟩ 0).val
  set sy' := (s ⟨x + y + 1, hc'⟩ 1).val
  have hspine_mono : ∀ a b : Fin (2 * n - 1), a ≤ b →
      herringbone hs j (s a) ≤ herringbone hs j (s b) := by
    intro a b hab
    have hab_val : a.val ≤ b.val := hab
    rw [herringbone_spine, herringbone_spine]
    by_cases ha1 : a.val < j.val <;> by_cases ha2 : j.val < a.val <;>
      by_cases hb1 : b.val < j.val <;> by_cases hb2 : j.val < b.val <;>
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] <;>
      exact hs.monotone (Fin.le_iff_val_le_val.mpr (by (try dsimp only); omega))
  by_cases h1 : x < sx
  · have hv_eq : herringbone hs j v =
        mkGrid2 ⟨x + 1, by omega⟩ ⟨y - 1, by omega⟩ := by
      have hlt : (v 0).val < (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by
        rw [hcv]; simpa [v] using h1
      rw [herringbone_eq_of_lt hs j hlt]
      exact grid2_ext (by simp [v]) (by simp [v])
    rw [hv_eq]
    by_cases h2 : x + 1 < sx'
    · have hv'_eq : herringbone hs j v' =
          mkGrid2 ⟨x + 2, by omega⟩ ⟨y - 1, by omega⟩ := by
        have hlt' : (v' 0).val < (s ⟨grid2Sum v', grid2Sum_lt hn v'⟩ 0).val := by
          rw [hcv']; simpa [v'] using h2
        rw [herringbone_eq_of_lt hs j hlt']
        exact grid2_ext (by simp [v']) (by simp [v'])
      rw [hv'_eq, grid2_le_iff]
      simp only [mkGrid2_zero, mkGrid2_one]
      exact ⟨by omega, le_rfl⟩
    · have hxs : x + 1 = sx' ∧ sx = x + 1 := by
        rcases hstep with ⟨hA, _⟩ | ⟨hA, _⟩ <;> omega
      have hv'_spine : v' = s ⟨x + y + 1, hc'⟩ :=
        grid2_ext (by simp only [v', mkGrid2_zero]; exact hxs.1)
          (by simp only [v', mkGrid2_one]; omega)
      have hsc_eq : mkGrid2 ⟨x + 1, by omega⟩ ⟨y - 1, by omega⟩ = s ⟨x + y, hc⟩ :=
        grid2_ext (by simp only [mkGrid2_zero]; omega) (by simp only [mkGrid2_one]; omega)
      rw [hsc_eq, hv'_spine, herringbone_spine]
      dsimp only
      split_ifs with hlt_j hgt_j
      · exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
      · exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
      · exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
  · by_cases h2 : sx < x
    · have hv_eq : herringbone hs j v =
          mkGrid2 ⟨x - 1, by omega⟩ ⟨y + 1, by omega⟩ := by
        have hgt : (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val < (v 0).val := by
          rw [hcv]; simpa [v] using h2
        rw [herringbone_eq_of_gt hs j hgt]
        exact grid2_ext (by simp [v]) (by simp [v])
      have h2' : sx' < x + 1 := by rcases hstep with ⟨hA, _⟩ | ⟨hA, _⟩ <;> omega
      have hv'_eq : herringbone hs j v' =
          mkGrid2 ⟨x, by omega⟩ ⟨y + 1, by omega⟩ := by
        have hgt' : (s ⟨grid2Sum v', grid2Sum_lt hn v'⟩ 0).val < (v' 0).val := by
          rw [hcv']; simpa [v'] using h2'
        rw [herringbone_eq_of_gt hs j hgt']
        exact grid2_ext (by simp [v']) (by simp [v'])
      rw [hv_eq, hv'_eq, grid2_le_iff]
      simp only [mkGrid2_zero, mkGrid2_one]
      exact ⟨by omega, le_rfl⟩
    · have hx_eq : x = sx := by omega
      have hv_spine : v = s ⟨x + y, hc⟩ :=
        grid2_ext (by simp only [v, mkGrid2_zero]; exact hx_eq)
          (by simp only [v, mkGrid2_one]; omega)
      rw [hv_spine]
      rcases hstep with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hv'_spine : v' = s ⟨x + y + 1, hc'⟩ :=
          grid2_ext (by simp only [v', mkGrid2_zero]; omega)
            (by simp only [v', mkGrid2_one]; omega)
        rw [hv'_spine]
        exact hspine_mono ⟨x + y, hc⟩ ⟨x + y + 1, hc'⟩ (Fin.mk_le_mk.mpr (by omega))
      · have hgt' : sx' < x + 1 := by omega
        have hv'_eq : herringbone hs j v' = s ⟨x + y + 1, hc'⟩ := by
          have hgt'' : (s ⟨grid2Sum v', grid2Sum_lt hn v'⟩ 0).val < (v' 0).val := by
            rw [hcv']; simpa [v'] using hgt'
          rw [herringbone_eq_of_gt hs j hgt'']
          exact grid2_ext (by simp only [v', mkGrid2_zero]; omega)
            (by simp only [v', mkGrid2_one]; omega)
        rw [hv'_eq, herringbone_spine]
        dsimp only
        split_ifs
        · exact le_rfl
        · exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
        · exact hs.monotone (Fin.mk_le_mk.mpr (by omega))

private theorem herringbone_step_y {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) (x y : ℕ) (hx : x < n) (hy : y + 1 < n) :
    herringbone hs j (mkGrid2 ⟨x, hx⟩ ⟨y, by omega⟩) ≤
      herringbone hs j (mkGrid2 ⟨x, hx⟩ ⟨y + 1, hy⟩) := by
  let sFlip : Fin (2 * n - 1) → GridLattice n 2 := fun i ↦ mkGrid2 (s i 1) (s i 0)
  have hsFlip : IsValidSpine hn sFlip :=
    { start_eq := by
        dsimp only [sFlip]
        rw [hs.start_eq]
        rfl
      end_eq := by
        dsimp only [sFlip]
        rw [hs.end_eq]
        rfl
      monotone := fun a b hab k ↦ by
        fin_cases k
        · exact hs.monotone hab 1
        · exact hs.monotone hab 0
      sum_eq := fun i ↦ by
        have hsi := hs.sum_eq i
        simp only [sFlip, grid2Sum, mkGrid2_zero, mkGrid2_one] at hsi ⊢
        omega }
  have hflip_eq : ∀ w : GridLattice n 2,
      herringbone hs j w =
        mkGrid2 (herringbone hsFlip j (mkGrid2 (w 1) (w 0)) 1)
          (herringbone hsFlip j (mkGrid2 (w 1) (w 0)) 0) := by
    intro w
    let wF := mkGrid2 (w 1) (w 0)
    have hsum_eq : grid2Sum wF = grid2Sum w := by
      simp only [wF, grid2Sum, mkGrid2_zero, mkGrid2_one]
      omega
    let c : Fin (2 * n - 1) := ⟨grid2Sum w, grid2Sum_lt hn w⟩
    have hcF : (⟨grid2Sum wF, grid2Sum_lt hn wF⟩ : Fin (2 * n - 1)) = c := Fin.ext hsum_eq
    have hsc := hs.sum_eq c
    dsimp only [grid2Sum] at hsc
    have hlt_iff : (wF 0).val < (sFlip c 0).val ↔ (s c 0).val < (w 0).val := by
      have : grid2Sum w = (w 0).val + (w 1).val := rfl
      have : c.val = grid2Sum w := rfl
      simp only [wF, sFlip, mkGrid2_zero]
      omega
    have hgt_iff : (sFlip c 0).val < (wF 0).val ↔ (w 0).val < (s c 0).val := by
      have : grid2Sum w = (w 0).val + (w 1).val := rfl
      have : c.val = grid2Sum w := rfl
      simp only [wF, sFlip, mkGrid2_zero]
      omega
    by_cases h1 : (w 0).val < (s c 0).val
    · have h3 : (sFlip ⟨grid2Sum wF, grid2Sum_lt hn wF⟩ 0).val < (wF 0).val := by
        rw [hcF]; exact hgt_iff.mpr h1
      rw [herringbone_eq_of_lt hs j h1, herringbone_eq_of_gt hsFlip j h3]
      exact grid2_ext (by simp [wF]) (by simp [wF])
    · by_cases h2 : (s c 0).val < (w 0).val
      · have h3 : (wF 0).val < (sFlip ⟨grid2Sum wF, grid2Sum_lt hn wF⟩ 0).val := by
          rw [hcF]; exact hlt_iff.mpr h2
        rw [herringbone_eq_of_gt hs j h2, herringbone_eq_of_lt hsFlip j h3]
        exact grid2_ext (by simp [wF]) (by simp [wF])
      · have hw_sp : w = s c := by
          obtain ⟨i, hi⟩ := (hs.mem_iff_eq_at_sum w).mpr (by dsimp only [c] at h1 h2; omega)
          have hci : c = i := Fin.ext (by change grid2Sum w = i.val; rw [hi, hs.sum_eq i])
          rw [hci, hi]
        have hwF_sp : wF = sFlip c := by
          dsimp only [wF, sFlip]; rw [hw_sp]
        change herringbone hs j w = mkGrid2 (herringbone hsFlip j wF 1) (herringbone hsFlip j wF 0)
        rw [hw_sp, hwF_sp, herringbone_spine, herringbone_spine]
        split_ifs <;> apply grid2_ext <;> rfl
  have hstep := herringbone_step_x hsFlip j y x hy hx
  rw [hflip_eq, hflip_eq, grid2_le_iff]
  rw [grid2_le_iff] at hstep
  exact ⟨hstep.2, hstep.1⟩

/-- Every herringbone function `herringbone hs j` is monotone on `\mathcal{L}_n^2`. -/
theorem herringbone_monotone {n : ℕ} {hn : 1 ≤ n} {s : Fin (2 * n - 1) → GridLattice n 2}
    (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) :
    Monotone (herringbone hs j) := by
  intro u v huv
  rw [grid2_le_iff] at huv
  obtain ⟨h0, h1⟩ := huv
  have hx_chain : ∀ d : ℕ, (hd : (u 0).val + d < n) →
      herringbone hs j (mkGrid2 (u 0) (u 1)) ≤
        herringbone hs j (mkGrid2 ⟨(u 0).val + d, hd⟩ (u 1)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (herringbone_step_x hs j ((u 0).val + d) (u 1).val hd (u 1).isLt)
  have hy_chain : ∀ d : ℕ, (hd : (u 1).val + d < n) →
      herringbone hs j (mkGrid2 (v 0) (u 1)) ≤
        herringbone hs j (mkGrid2 (v 0) ⟨(u 1).val + d, hd⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (herringbone_step_y hs j (v 0).val ((u 1).val + d) (v 0).isLt hd)
  have h_u : u = mkGrid2 (u 0) (u 1) := grid2_eq_mkGrid2 u
  have h_v : v = mkGrid2 (v 0) (v 1) := grid2_eq_mkGrid2 v
  have h_mid1 : mkGrid2 ⟨(u 0).val + ((v 0).val - (u 0).val), by omega⟩ (u 1) =
      mkGrid2 (v 0) (u 1) := grid2_ext (by simp only [mkGrid2_zero]; omega) rfl
  have h_mid2 : mkGrid2 (v 0) ⟨(u 1).val + ((v 1).val - (u 1).val), by omega⟩ =
      mkGrid2 (v 0) (v 1) := grid2_ext rfl (by simp only [mkGrid2_one]; omega)
  rw [h_u, h_v]
  have hA := hx_chain ((v 0).val - (u 0).val) (by omega)
  rw [h_mid1] at hA
  have hB := hy_chain ((v 1).val - (u 1).val) (by omega)
  rw [h_mid2] at hB
  exact hA.trans hB

/-- `s j` is the **unique** Tarski fixed point of `herringbone hs j` (`main.tex:410-417`). -/
theorem isTarskiFixedPoint_herringbone_iff {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s)
    (j : Fin (2 * n - 1)) (v : GridLattice n 2) :
    IsTarskiFixedPoint (herringbone hs j) v ↔ v = s j := by
  rw [isTarskiFixedPoint_iff]
  constructor
  · intro hfix
    unfold herringbone at hfix
    dsimp only at hfix
    split_ifs at hfix with h1 h2 hcj hjc
    · have h0 := congrArg (fun w ↦ (w 0).val) hfix
      simp only [mkGrid2_zero] at h0
      omega
    · have h1' := congrArg (fun w ↦ (w 1).val) hfix
      simp only [mkGrid2_one] at h1'
      omega
    · have hs1 := hs.sum_eq ⟨grid2Sum v + 1, by have := j.isLt; omega⟩
      rw [hfix] at hs1
      dsimp only at hs1
      omega
    · have hs1 := hs.sum_eq ⟨grid2Sum v - 1, by have := grid2Sum_lt hn v; omega⟩
      rw [hfix] at hs1
      dsimp only at hs1
      omega
    · have hx_eq : (v 0).val = (s ⟨grid2Sum v, grid2Sum_lt hn v⟩ 0).val := by omega
      have hsum_j : grid2Sum v = j.val := by omega
      have hfin_j : (⟨grid2Sum v, grid2Sum_lt hn v⟩ : Fin (2 * n - 1)) = j := Fin.ext hsum_j
      rw [hfin_j] at hx_eq
      have hsj := hs.sum_eq j
      unfold grid2Sum at hsum_j hsj
      exact grid2_ext hx_eq (by omega)
  · rintro rfl
    rw [herringbone_spine]
    simp

/-- Every herringbone function belongs to `UniqueTarskiDomain n 2` with unique fixed point `s j`. -/
theorem herringbone_mem_uniqueTarskiDomain {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) :
    herringbone hs j ∈ UniqueTarskiDomain n 2 :=
  ⟨herringbone_monotone hs j, s j, (isTarskiFixedPoint_herringbone_iff hs j (s j)).mpr rfl,
    fun _ hv ↦ (isTarskiFixedPoint_herringbone_iff hs j _).mp hv⟩

@[simp]
theorem uniqueTarskiFn_herringbone {n : ℕ} {hn : 1 ≤ n}
    {s : Fin (2 * n - 1) → GridLattice n 2} (hs : IsValidSpine hn s) (j : Fin (2 * n - 1)) :
    uniqueTarskiFn n 2 ⟨herringbone hs j, herringbone_mem_uniqueTarskiDomain hs j⟩ = s j :=
  (eq_uniqueTarskiFn_of_isTarskiFixedPoint
    ⟨herringbone hs j, herringbone_mem_uniqueTarskiDomain hs j⟩
    ((isTarskiFixedPoint_herringbone_iff hs j (s j)).mpr rfl)).symm

/-! ### 2. Straight Grid Lines and Lemmas 8–10 (`main.tex:423-473`, `main.tex:986-1031`) -/

/-- Rounding `α ∈ ℝ` to the nearest integer, breaking half-integer ties towards `+\infty`:
`⌊α⌉ = ⌊α + 1 / 2⌋` (`def:straight-line-segment`, `main.tex:425`). -/
noncomputable def roundHalfUp (α : ℝ) : ℤ :=
  ⌊α + 1 / 2⌋

@[simp]
theorem roundHalfUp_intCast (m : ℤ) : roundHalfUp (m : ℝ) = m := by
  dsimp only [roundHalfUp]
  rw [Int.floor_intCast_add]
  norm_num

@[simp]
theorem roundHalfUp_natCast (m : ℕ) : roundHalfUp (m : ℝ) = (m : ℤ) := by
  rw [← Int.cast_natCast m, roundHalfUp_intCast]

theorem roundHalfUp_add_intCast (α : ℝ) (m : ℤ) :
    roundHalfUp (α + (m : ℝ)) = roundHalfUp α + m := by
  dsimp only [roundHalfUp]
  rw [show α + (m : ℝ) + 1 / 2 = (α + 1 / 2) + (m : ℝ) by ring, Int.floor_add_intCast]

theorem roundHalfUp_mono {α β : ℝ} (h : α ≤ β) : roundHalfUp α ≤ roundHalfUp β :=
  Int.floor_mono (by linarith)

theorem roundHalfUp_le_add_one {α β : ℝ} (h : β ≤ α + 1) :
    roundHalfUp β ≤ roundHalfUp α + 1 := by
  have h1 : roundHalfUp β ≤ roundHalfUp (α + ((1 : ℤ) : ℝ)) :=
    roundHalfUp_mono (by simpa using h)
  rw [roundHalfUp_add_intCast] at h1
  exact h1

/-- Exact unrounded real `x`-coordinate interpolation `x(u, v, c)` between `u` and `v` at
coordinate sum `c` (`main.tex:427`, `main.tex:991`, guarded at `u = v`). -/
@[expose] noncomputable def gridLineRealX {n : ℕ} (u v : GridLattice n 2) (c : ℤ) : ℝ :=
  let b : ℤ := grid2Sum u
  let d : ℤ := grid2Sum v
  if d = b then ((u 0).val : ℝ)
  else
    ((u 0).val : ℝ) * (((d - c : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
      ((v 0).val : ℝ) * (((c - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))

/-- Raw integer `x`-coordinate `⌊x(u, v, c)⌉` of `L(u, v, c)` (`main.tex:427`). -/
@[expose] noncomputable def gridLineIntX {n : ℕ} (u v : GridLattice n 2) (c : ℤ) : ℤ :=
  roundHalfUp (gridLineRealX u v c)

/-- Interpolation formula for `gridLineRealX u v c` when `grid2Sum v ≠ grid2Sum u`. -/
theorem gridLineRealX_of_ne {n : ℕ} {u v : GridLattice n 2}
    (hne : (grid2Sum v : ℤ) ≠ (grid2Sum u : ℤ)) (c : ℤ) :
    gridLineRealX u v c =
      ((u 0).val : ℝ) * ((((grid2Sum v : ℤ) - c : ℤ) : ℝ) /
        (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ)) +
      ((v 0).val : ℝ) * (((c - (grid2Sum u : ℤ) : ℤ) : ℝ) /
        (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ)) := by
  dsimp only [gridLineRealX]
  exact ite_eq_right hne

/-- Expression of `gridLineIntX u v c` as `roundHalfUp (gridLineRealX u v c)`. -/
theorem gridLineIntX_eq_roundHalfUp {n : ℕ} (u v : GridLattice n 2) (c : ℤ) :
    gridLineIntX u v c = roundHalfUp (gridLineRealX u v c) :=
  rfl

theorem gridLineIntX_bounds {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) {c : ℕ}
    (hbc : grid2Sum u ≤ c) (hcd : c ≤ grid2Sum v) :
    ((u 0).val : ℤ) ≤ gridLineIntX u v c ∧ gridLineIntX u v c ≤ ((v 0).val : ℤ) ∧
      ((u 1).val : ℤ) ≤ (c : ℤ) - gridLineIntX u v c ∧
      (c : ℤ) - gridLineIntX u v c ≤ ((v 1).val : ℤ) := by
  rw [grid2_le_iff] at huv
  obtain ⟨hu0, hu1⟩ := huv
  dsimp only [gridLineIntX, gridLineRealX]
  by_cases hdb : (grid2Sum v : ℤ) = (grid2Sum u : ℤ)
  · have hc_eq : c = grid2Sum u := by omega
    have huv_eq : u = v := by
      dsimp only [grid2Sum] at hdb
      exact grid2_ext (by omega) (by omega)
    subst huv_eq hc_eq
    simp only [↓reduceIte, roundHalfUp_natCast, le_refl, true_and]
    dsimp only [grid2Sum]
    omega
  · simp only [hdb, ↓reduceIte]
    set b : ℤ := (grid2Sum u : ℤ)
    set d : ℤ := (grid2Sum v : ℤ)
    have hden_pos : (0 : ℝ) < ((d - b : ℤ) : ℝ) := by
      have : b < d := by omega
      exact_mod_cast sub_pos.mpr this
    have ht1 : (0 : ℝ) ≤ ((d - (c : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ d - c)
    have ht2 : (0 : ℝ) ≤ (((c : ℤ) - b : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ c - b)
    have hsum1 : (((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
        ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) = 1 := by
      rw [← add_div]
      have hnum : ((d - (c : ℤ) : ℤ) : ℝ) + (((c : ℤ) - b : ℤ) : ℝ) = ((d - b : ℤ) : ℝ) := by
        push_cast; ring
      rw [hnum, div_self hden_pos.ne']
    set α : ℝ := ((u 0).val : ℝ) * (((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
      ((v 0).val : ℝ) * ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))
    set β : ℝ := ((u 1).val : ℝ) * (((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
      ((v 1).val : ℝ) * ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))
    have hα_lo : (((u 0).val : ℤ) : ℝ) ≤ α := by
      have h0 : ((u 0).val : ℝ) ≤ ((v 0).val : ℝ) := by exact_mod_cast hu0
      calc
        (((u 0).val : ℤ) : ℝ) = ((u 0).val : ℝ) *
            ((((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
              ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))) := by
              rw [hsum1, mul_one]; norm_cast
        _ ≤ α := by
              dsimp only [α]
              linarith [mul_le_mul_of_nonneg_right h0 (div_nonneg ht2 hden_pos.le)]
    have hα_hi : α ≤ (((v 0).val : ℤ) : ℝ) := by
      have h0 : ((u 0).val : ℝ) ≤ ((v 0).val : ℝ) := by exact_mod_cast hu0
      calc
        α ≤ ((v 0).val : ℝ) *
            ((((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
              ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))) := by
              dsimp only [α]
              linarith [mul_le_mul_of_nonneg_right h0 (div_nonneg ht1 hden_pos.le)]
        _ = (((v 0).val : ℤ) : ℝ) := by rw [hsum1, mul_one]; norm_cast
    have hβ_lo : (((u 1).val : ℤ) : ℝ) ≤ β := by
      have h1 : ((u 1).val : ℝ) ≤ ((v 1).val : ℝ) := by exact_mod_cast hu1
      calc
        (((u 1).val : ℤ) : ℝ) = ((u 1).val : ℝ) *
            ((((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
              ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))) := by
              rw [hsum1, mul_one]; norm_cast
        _ ≤ β := by
              dsimp only [β]
              linarith [mul_le_mul_of_nonneg_right h1 (div_nonneg ht2 hden_pos.le)]
    have hβ_hi : β ≤ (((v 1).val : ℤ) : ℝ) := by
      have h1 : ((u 1).val : ℝ) ≤ ((v 1).val : ℝ) := by exact_mod_cast hu1
      calc
        β ≤ ((v 1).val : ℝ) *
            ((((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
              ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ))) := by
              dsimp only [β]
              linarith [mul_le_mul_of_nonneg_right h1 (div_nonneg ht1 hden_pos.le)]
        _ = (((v 1).val : ℤ) : ℝ) := by rw [hsum1, mul_one]; norm_cast
    have hαβ : α + β = (c : ℝ) := by
      dsimp only [α, β]
      have hb_eq : ((u 0).val : ℝ) + ((u 1).val : ℝ) = (b : ℝ) := by
        dsimp only [b, grid2Sum]; push_cast; ring
      have hd_eq : ((v 0).val : ℝ) + ((v 1).val : ℝ) = (d : ℝ) := by
        dsimp only [d, grid2Sum]; push_cast; ring
      calc
        α + β = (((u 0).val : ℝ) + ((u 1).val : ℝ)) *
              (((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
            (((v 0).val : ℝ) + ((v 1).val : ℝ)) *
              ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) := by ring
        _ = (b : ℝ) * (((d - (c : ℤ) : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) +
              (d : ℝ) * ((((c : ℤ) - b : ℤ) : ℝ) / ((d - b : ℤ) : ℝ)) := by rw [hb_eq, hd_eq]
        _ = (c : ℝ) := by
              field_simp [hden_pos.ne']
              push_cast
              ring
    have hx_lo : ((u 0).val : ℤ) ≤ roundHalfUp α := by
      simpa using roundHalfUp_mono hα_lo
    have hx_hi : roundHalfUp α ≤ ((v 0).val : ℤ) := by
      simpa using roundHalfUp_mono hα_hi
    have hy_lo : roundHalfUp α ≤ (c : ℤ) - ((u 1).val : ℤ) := by
      dsimp only [roundHalfUp]
      refine Int.floor_le_iff.mpr ?_
      push_cast at hβ_lo ⊢
      linarith
    have hy_hi : (c : ℤ) - ((v 1).val : ℤ) ≤ roundHalfUp α := by
      have hge : (((c : ℤ) - ((v 1).val : ℤ) : ℤ) : ℝ) ≤ α := by
        push_cast at hβ_hi ⊢
        linarith
      have h1 := roundHalfUp_mono hge
      rwa [roundHalfUp_intCast] at h1
    exact ⟨hx_lo, hx_hi, by omega, by omega⟩

/-- **Grid line vertex** `L(u, v, c) ∈ \mathcal{L}_n^2` (`def:straight-line-segment`,
`main.tex:423-431`) for `u ≤ v` and `grid2Sum u ≤ c ≤ grid2Sum v`. -/
noncomputable def gridLine {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) {c : ℕ}
    (hbc : grid2Sum u ≤ c) (hcd : c ≤ grid2Sum v) : GridLattice n 2 :=
  let h := gridLineIntX_bounds huv hbc hcd
  let x : ℕ := (gridLineIntX u v c).toNat
  have hx_eq : (x : ℤ) = gridLineIntX u v c := Int.toNat_of_nonneg (by have := h.1; omega)
  mkGrid2 ⟨x, by have := (v 0).isLt; have := h.2.1; omega⟩
    ⟨c - x, by have := (v 1).isLt; have := h.2.2.1; have := h.2.2.2; omega⟩

theorem gridLine_congr {n : ℕ} {u₁ u₂ v₁ v₂ : GridLattice n 2}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {c₁ c₂ : ℕ} (hc : c₁ = c₂)
    (huv₁ : u₁ ≤ v₁) (hbc₁ : grid2Sum u₁ ≤ c₁) (hcd₁ : c₁ ≤ grid2Sum v₁)
    (huv₂ : u₂ ≤ v₂) (hbc₂ : grid2Sum u₂ ≤ c₂) (hcd₂ : c₂ ≤ grid2Sum v₂) :
    gridLine huv₁ hbc₁ hcd₁ = gridLine huv₂ hbc₂ hcd₂ := by
  subst hu hv hc
  rfl

@[simp]
theorem gridLine_zero_int {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) {c : ℕ}
    (hbc : grid2Sum u ≤ c) (hcd : c ≤ grid2Sum v) :
    ((gridLine huv hbc hcd 0).val : ℤ) = gridLineIntX u v c := by
  have h := gridLineIntX_bounds huv hbc hcd
  dsimp only [gridLine, mkGrid2_zero]
  exact Int.toNat_of_nonneg (by have := h.1; omega)

@[simp]
theorem grid2Sum_gridLine {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) {c : ℕ}
    (hbc : grid2Sum u ≤ c) (hcd : c ≤ grid2Sum v) :
    grid2Sum (gridLine huv hbc hcd) = c := by
  have h := gridLineIntX_bounds huv hbc hcd
  dsimp only [grid2Sum, gridLine]
  simp only [mkGrid2_zero, mkGrid2_one]
  have hx : ((gridLineIntX u v c).toNat : ℤ) = gridLineIntX u v c :=
    Int.toNat_of_nonneg (by have := h.1; omega)
  omega

theorem le_gridLine_and_gridLine_le {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) {c : ℕ}
    (hbc : grid2Sum u ≤ c) (hcd : c ≤ grid2Sum v) :
    u ≤ gridLine huv hbc hcd ∧ gridLine huv hbc hcd ≤ v := by
  have h := gridLineIntX_bounds huv hbc hcd
  have hx := gridLine_zero_int huv hbc hcd
  have hs := grid2Sum_gridLine huv hbc hcd
  dsimp only [grid2Sum] at hs
  rw [grid2_le_iff, grid2_le_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Lemma 8** (`lem:straight-line-valid-spine`, `main.tex:433-436`, `main.tex:986-1008`):
the grid line from `u` to `v` (`u ≤ v`) starts at `u`, ends at `v`, and advances by `(0, 1)` or
`(1, 0)` at each step `c ↦ c + 1`. -/
theorem straight_line_valid_spine {n : ℕ} {u v : GridLattice n 2} (huv : u ≤ v) :
    gridLine huv le_rfl (by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum]; omega) = u ∧
    gridLine huv (by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum]; omega) le_rfl = v ∧
    ∀ (c : ℕ) (hbc : grid2Sum u ≤ c) (hcd1 : c + 1 ≤ grid2Sum v),
      let w := gridLine huv hbc (by omega)
      let w' := gridLine huv (by omega) hcd1
      ((w' 0).val = (w 0).val ∧ (w' 1).val = (w 1).val + 1) ∨
        ((w' 0).val = (w 0).val + 1 ∧ (w' 1).val = (w 1).val) := by
  refine ⟨?_, ?_, ?_⟩
  · set L₀ := gridLine huv le_rfl (by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum]; omega)
    have hx : ((L₀ 0).val : ℤ) = gridLineIntX u v (grid2Sum u) := gridLine_zero_int _ _ _
    have hs : grid2Sum L₀ = grid2Sum u := grid2Sum_gridLine _ _ _
    have hreal : gridLineIntX u v (grid2Sum u) = (u 0).val := by
      dsimp only [gridLineIntX, gridLineRealX]
      by_cases hdb : (grid2Sum v : ℤ) = (grid2Sum u : ℤ)
      · simp [hdb]
      · have hne : (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hdb
        simp only [hdb, ↓reduceIte, sub_self, Int.cast_zero, zero_div, mul_zero, add_zero,
          div_self hne, mul_one, roundHalfUp_natCast]
    dsimp only [grid2Sum] at hs
    exact grid2_ext (by omega) (by omega)
  · set L₁ := gridLine huv (by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum]; omega) le_rfl
    have hx : ((L₁ 0).val : ℤ) = gridLineIntX u v (grid2Sum v) := gridLine_zero_int _ _ _
    have hs : grid2Sum L₁ = grid2Sum v := grid2Sum_gridLine _ _ _
    have hreal : gridLineIntX u v (grid2Sum v) = (v 0).val := by
      dsimp only [gridLineIntX, gridLineRealX]
      by_cases hdb : (grid2Sum v : ℤ) = (grid2Sum u : ℤ)
      · have huv_eq : u = v := by
          have h0 : (u 0).val ≤ (v 0).val := huv 0
          have h1 : (u 1).val ≤ (v 1).val := huv 1
          dsimp only [grid2Sum] at hdb
          exact grid2_ext (by omega) (by omega)
        subst huv_eq
        simp
      · have hne : (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hdb
        simp only [hdb, ↓reduceIte, sub_self, Int.cast_zero, zero_div, mul_zero, zero_add,
          div_self hne, mul_one, roundHalfUp_natCast]
    dsimp only [grid2Sum] at hs
    exact grid2_ext (by omega) (by omega)
  · intro c hbc hcd1
    dsimp only
    set w := gridLine huv hbc (by omega)
    set w' := gridLine huv (by omega) hcd1
    have hdb : (grid2Sum v : ℤ) ≠ (grid2Sum u : ℤ) := by omega
    have hden_pos : (0 : ℝ) < (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < (grid2Sum v : ℤ) - (grid2Sum u : ℤ))
    have hdiff : gridLineRealX u v (c + 1 : ℕ) - gridLineRealX u v c =
        (((v 0).val : ℝ) - ((u 0).val : ℝ)) /
          (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) := by
      dsimp only [gridLineRealX]
      simp only [hdb, ↓reduceIte]
      field_simp [hden_pos.ne']
      push_cast
      ring
    have h0_le : ((u 0).val : ℝ) ≤ ((v 0).val : ℝ) := by exact_mod_cast (huv 0)
    have h0_diff_le : ((v 0).val : ℝ) - ((u 0).val : ℝ) ≤
        (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) := by
      have h1_le : (u 1).val ≤ (v 1).val := huv 1
      have hnat : (v 0).val - (u 0).val ≤ grid2Sum v - grid2Sum u := by
        dsimp only [grid2Sum]; omega
      have : (((v 0).val : ℤ) - ((u 0).val : ℤ)) ≤ (grid2Sum v : ℤ) - (grid2Sum u : ℤ) := by
        dsimp only [grid2Sum]; omega
      exact_mod_cast this
    have hreal_lo : gridLineRealX u v c ≤ gridLineRealX u v (c + 1 : ℕ) := by
      have : 0 ≤ (((v 0).val : ℝ) - ((u 0).val : ℝ)) /
          (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr h0_le) hden_pos.le
      linarith
    have hreal_hi : gridLineRealX u v (c + 1 : ℕ) ≤ gridLineRealX u v c + 1 := by
      have : (((v 0).val : ℝ) - ((u 0).val : ℝ)) /
          (((grid2Sum v : ℤ) - (grid2Sum u : ℤ) : ℤ) : ℝ) ≤ 1 :=
        (div_le_one hden_pos).mpr h0_diff_le
      linarith
    have hint_lo : gridLineIntX u v c ≤ gridLineIntX u v (c + 1 : ℕ) := roundHalfUp_mono hreal_lo
    have hint_hi : gridLineIntX u v (c + 1 : ℕ) ≤ gridLineIntX u v c + 1 :=
      roundHalfUp_le_add_one hreal_hi
    have hwx := gridLine_zero_int huv hbc (by omega)
    have hw'x := gridLine_zero_int huv (c := c + 1) (by omega) hcd1
    have hws := grid2Sum_gridLine huv hbc (by omega)
    have hw's := grid2Sum_gridLine huv (c := c + 1) (by omega) hcd1
    dsimp only [w, w', grid2Sum] at hwx hw'x hws hw's ⊢
    omega

/-- **Lemma 9, part 1** (`lem:straight-line-monotone`, `main.tex:441-446`, `main.tex:1010-1018`):
for `u, u' ≤ v` with `grid2Sum u = b = grid2Sum u'`, `grid2Sum v = d`, and `c ≤ d`, `(L(u, v, c))_1`
is monotone nondecreasing in `u_1`. -/
theorem straight_line_monotone_left {n : ℕ} {u u' v : GridLattice n 2}
    (huv : u ≤ v) (_hu'v : u' ≤ v) {b d : ℕ} {c : ℤ}
    (hub : grid2Sum u = b) (hu'b : grid2Sum u' = b) (hvd : grid2Sum v = d)
    (hcd : c ≤ (d : ℤ)) (huu' : (u 0).val ≤ (u' 0).val) :
    gridLineIntX u v c ≤ gridLineIntX u' v c := by
  apply roundHalfUp_mono
  dsimp only [gridLineRealX]
  rw [hub, hu'b, hvd]
  by_cases hdb : (d : ℤ) = (b : ℤ)
  · simp only [hdb, ↓reduceIte]
    exact_mod_cast huu'
  · simp only [hdb, ↓reduceIte]
    have hbd : b ≤ d := by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum] at hub hvd; omega
    have hden_pos : (0 : ℝ) < (((d : ℤ) - (b : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < (d : ℤ) - (b : ℤ))
    have hnum_nn : (0 : ℝ) ≤ (((d : ℤ) - c : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ (d : ℤ) - c)
    have hcoeff : 0 ≤ (((d : ℤ) - c : ℤ) : ℝ) / (((d : ℤ) - (b : ℤ) : ℤ) : ℝ) :=
      div_nonneg hnum_nn hden_pos.le
    have hx : ((u 0).val : ℝ) ≤ ((u' 0).val : ℝ) := by exact_mod_cast huu'
    linarith [mul_le_mul_of_nonneg_right hx hcoeff]

/-- **Lemma 9, part 2** (`lem:straight-line-monotone`, `main.tex:441-448`, `main.tex:1010-1018`):
for `u ≤ v, v'` with `grid2Sum u = b`, `grid2Sum v = d = grid2Sum v'`, and `b ≤ c`, `(L(u, v, c))_1`
is monotone nondecreasing in `v_1`. -/
theorem straight_line_monotone_right {n : ℕ} {u v v' : GridLattice n 2}
    (huv : u ≤ v) (huv' : u ≤ v') {b d : ℕ} {c : ℤ}
    (hub : grid2Sum u = b) (hvd : grid2Sum v = d) (hv'd : grid2Sum v' = d)
    (hbc : (b : ℤ) ≤ c) (hvv' : (v 0).val ≤ (v' 0).val) :
    gridLineIntX u v c ≤ gridLineIntX u v' c := by
  have _ := huv'
  apply roundHalfUp_mono
  dsimp only [gridLineRealX]
  rw [hub, hvd, hv'd]
  by_cases hdb : (d : ℤ) = (b : ℤ)
  · simp [hdb]
  · simp only [hdb, ↓reduceIte]
    have hbd : b ≤ d := by
      have h0 : (u 0).val ≤ (v 0).val := huv 0
      have h1 : (u 1).val ≤ (v 1).val := huv 1
      dsimp only [grid2Sum] at hub hvd; omega
    have hden_pos : (0 : ℝ) < (((d : ℤ) - (b : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < (d : ℤ) - (b : ℤ))
    have hnum_nn : (0 : ℝ) ≤ ((c - (b : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ c - (b : ℤ))
    have hcoeff : 0 ≤ ((c - (b : ℤ) : ℤ) : ℝ) / (((d : ℤ) - (b : ℤ) : ℤ) : ℝ) :=
      div_nonneg hnum_nn hden_pos.le
    have hx : ((v 0).val : ℝ) ≤ ((v' 0).val : ℝ) := by exact_mod_cast hvv'
    linarith [mul_le_mul_of_nonneg_right hx hcoeff]

private theorem exists_monotone_threshold {n : ℕ} (P : ℕ → Prop)
    (hmono : ∀ a b, a ≤ b → b < n → P b → P a) :
    ∃ δ : Fin (n + 1), ∀ k : Fin n, (k.val < δ.val ↔ P k.val) := by
  classical
  let S := (range n).filter P
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    have hm_mem : m ∈ S := max'_mem S hne
    have hm_lt : m < n := mem_range.mp (mem_filter.mp hm_mem).1
    have hm_P : P m := (mem_filter.mp hm_mem).2
    refine ⟨⟨m + 1, by omega⟩, fun k ↦ ?_⟩
    dsimp only
    constructor
    · intro hk
      exact hmono k.val m (by omega) hm_lt hm_P
    · intro hPk
      have hk_le : k.val ≤ m := le_max' S k.val (mem_filter.mpr ⟨mem_range.mpr k.isLt, hPk⟩)
      omega
  · refine ⟨⟨0, by omega⟩, fun k ↦ ?_⟩
    dsimp only
    exact ⟨fun hk ↦ by omega, fun hPk ↦ (hne ⟨k.val, mem_filter.mpr ⟨mem_range.mpr k.isLt,
      hPk⟩⟩).elim⟩

/-- **Lemma 10, right-endpoint sliding** (`lem:point-sliding-contiguous-regions`,
`main.tex:451-471`, `main.tex:1020-1028`), with thresholds `δ₁, δ₂, δ₃, δ₄ : Fin (n + 1)`
(representing `1`-indexed thresholds in `{0, 1, …, n}` so `(v 0).val < δ` corresponds to
`v₁ ≤ δ`) and strict endpoint guards `grid2Sum w < d` / `b < grid2Sum w` for the `c + 1` / `c - 1`
steps. -/
theorem point_sliding_contiguous_regions_right {n b d : ℕ}
    {S₁ S₂ : Set (GridLattice n 2)}
    (hS₁ : ∀ u ∈ S₁, grid2Sum u = b)
    (hS₂ : ∀ v ∈ S₂, grid2Sum v = d)
    (huv : ∀ u ∈ S₁, ∀ v ∈ S₂, u ≤ v)
    (w : GridLattice n 2) (hbw : b ≤ grid2Sum w) (hwd : grid2Sum w ≤ d)
    {u : GridLattice n 2} (hu : u ∈ S₁) :
    ∃ δ₁ δ₂ δ₃ δ₄ : Fin (n + 1),
      (∀ v (hv : v ∈ S₂), (v 0).val < δ₁.val →
        (gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) 0).val < (w 0).val) ∧
      (∀ v (hv : v ∈ S₂), δ₁.val ≤ (v 0).val → (v 0).val < δ₄.val →
        gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) = w) ∧
      (∀ v (hv : v ∈ S₂), δ₄.val ≤ (v 0).val →
        (w 0).val < (gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) 0).val) ∧
      (∀ (hw_lt : grid2Sum w < d) v (hv : v ∈ S₂), δ₁.val ≤ (v 0).val → (v 0).val < δ₂.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lc1 := gridLine (huv u hu v hv) (c := grid2Sum w + 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lc1 0).val = (Lc 0).val ∧ (Lc1 1).val = (Lc 1).val + 1) ∧
      (∀ (hw_lt : grid2Sum w < d) v (hv : v ∈ S₂), δ₂.val ≤ (v 0).val → (v 0).val < δ₄.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lc1 := gridLine (huv u hu v hv) (c := grid2Sum w + 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lc1 0).val = (Lc 0).val + 1 ∧ (Lc1 1).val = (Lc 1).val) ∧
      (∀ (h_gt : b < grid2Sum w) v (hv : v ∈ S₂), δ₁.val ≤ (v 0).val → (v 0).val < δ₃.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lcm1 := gridLine (huv u hu v hv) (c := grid2Sum w - 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lcm1 0).val + 1 = (Lc 0).val ∧ (Lcm1 1).val = (Lc 1).val) ∧
      (∀ (h_gt : b < grid2Sum w) v (hv : v ∈ S₂), δ₃.val ≤ (v 0).val → (v 0).val < δ₄.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lcm1 := gridLine (huv u hu v hv) (c := grid2Sum w - 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lcm1 0).val = (Lc 0).val ∧ (Lcm1 1).val + 1 = (Lc 1).val) := by
  classical
  set c := grid2Sum w
  have hmono_base (c' : ℤ) (hbc' : (b : ℤ) ≤ c') {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
      {v₁ v₂ : GridLattice n 2} (hv₁ : v₁ ∈ S₂) (hv₂ : v₂ ∈ S₂)
      (_hx₁ : (v₁ 0).val = k₁) (_hx₂ : (v₂ 0).val = k₂) :
      gridLineIntX u v₁ c' ≤ gridLineIntX u v₂ c' :=
    straight_line_monotone_right (huv u hu v₁ hv₁) (huv u hu v₂ hv₂)
      (hS₁ u hu) (hS₂ v₁ hv₁) (hS₂ v₂ hv₂) hbc' (by omega)
  let R₁ (k : ℕ) : Prop := ∃ v ∈ S₂, k ≤ (v 0).val ∧ gridLineIntX u v c < (w 0).val
  let R₄ (k : ℕ) : Prop := ∃ v ∈ S₂, k ≤ (v 0).val ∧ gridLineIntX u v c ≤ (w 0).val
  let R₂ (k : ℕ) : Prop := ∃ v ∈ S₂, k ≤ (v 0).val ∧ gridLineIntX u v (c + 1 : ℕ) ≤ (w 0).val
  let R₃ (k : ℕ) : Prop := ∃ v ∈ S₂, k ≤ (v 0).val ∧ gridLineIntX u v (c - 1 : ℕ) < (w 0).val
  obtain ⟨δ₁, hδ₁⟩ := exists_monotone_threshold (n := n) R₁
    (fun a b hab _ ⟨v, hv, hbv, hlt⟩ ↦ ⟨v, hv, hab.trans hbv, hlt⟩)
  obtain ⟨δ₄, hδ₄⟩ := exists_monotone_threshold (n := n) R₄
    (fun a b hab _ ⟨v, hv, hbv, hle⟩ ↦ ⟨v, hv, hab.trans hbv, hle⟩)
  obtain ⟨δ₂, hδ₂⟩ := exists_monotone_threshold (n := n) R₂
    (fun a b hab _ ⟨v, hv, hbv, hle⟩ ↦ ⟨v, hv, hab.trans hbv, hle⟩)
  obtain ⟨δ₃, hδ₃⟩ := exists_monotone_threshold (n := n) R₃
    (fun a b hab _ ⟨v, hv, hbv, hlt⟩ ↦ ⟨v, hv, hab.trans hbv, hlt⟩)
  refine ⟨δ₁, δ₂, δ₃, δ₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hlt
    obtain ⟨v', hv', hle_v', hlt_w⟩ := (hδ₁ (v 0)).mp hlt
    have hmon := hmono_base c (by exact_mod_cast hbw) hle_v' hv hv' rfl rfl
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    omega
  · intro v hv hge₁ hlt₄
    have hnot₁ : ¬ R₁ (v 0).val := fun hR ↦ by have := (hδ₁ (v 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra hlt_w
      push Not at hlt_w
      exact hnot₁ ⟨v, hv, le_rfl, hlt_w⟩
    obtain ⟨v', hv', hle_v', hle_w⟩ := (hδ₄ (v 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hbw) hle_v' hv hv' rfl rfl
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hs := grid2Sum_gridLine (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hc_def : c = (w 0).val + (w 1).val := rfl
    dsimp only [grid2Sum] at hs
    exact grid2_ext (by omega) (by omega)
  · intro v hv hge₄
    have hnot₄ : ¬ R₄ (v 0).val := fun hR ↦ by have := (hδ₄ (v 0)).mpr hR; omega
    have hgt_w : ((w 0).val : ℤ) < gridLineIntX u v c := by
      by_contra hle_w
      push Not at hle_w
      exact hnot₄ ⟨v, hv, le_rfl, hle_w⟩
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    omega
  · intro hw_lt v hv hge₁ hlt₂
    dsimp only
    have hnot₁ : ¬ R₁ (v 0).val := fun hR ↦ by have := (hδ₁ (v 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra h; push Not at h; exact hnot₁ ⟨v, hv, le_rfl, h⟩
    obtain ⟨v', hv', hle_v', hle_w1⟩ := (hδ₂ (v 0)).mp hlt₂
    have hmon1 := hmono_base (c + 1 : ℕ) (by omega) hle_v' hv hv' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 c
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; omega)
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hx1 := gridLine_zero_int (huv u hu v hv) (c := c + 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exact hA
    · exfalso; omega
  · intro hw_lt v hv hge₂ hlt₄
    dsimp only
    have hnot₂ : ¬ R₂ (v 0).val := fun hR ↦ by have := (hδ₂ (v 0)).mpr hR; omega
    have hgt_w1 : ((w 0).val : ℤ) < gridLineIntX u v (c + 1 : ℕ) := by
      by_contra h; push Not at h; exact hnot₂ ⟨v, hv, le_rfl, h⟩
    obtain ⟨v', hv', hle_v', hle_w⟩ := (hδ₄ (v 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hbw) hle_v' hv hv' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 c
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; omega)
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hx1 := gridLine_zero_int (huv u hu v hv) (c := c + 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exfalso; omega
    · exact hB
  · intro h_gt v hv hge₁ hlt₃
    dsimp only
    have hnot₁ : ¬ R₁ (v 0).val := fun hR ↦ by have := (hδ₁ (v 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra h; push Not at h; exact hnot₁ ⟨v, hv, le_rfl, h⟩
    obtain ⟨v', hv', hle_v', hlt_wm1⟩ := (hδ₃ (v 0)).mp hlt₃
    have hmonm1 := hmono_base (c - 1 : ℕ) (by omega) hle_v' hv hv' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 (c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    have hcm1_add : c - 1 + 1 = c := by omega
    simp only [hcm1_add] at hstep
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hxm1 := gridLine_zero_int (huv u hu v hv) (c := c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exfalso; omega
    · exact ⟨hB.1.symm, hB.2.symm⟩
  · intro h_gt v hv hge₃ hlt₄
    dsimp only
    have hnot₃ : ¬ R₃ (v 0).val := fun hR ↦ by have := (hδ₃ (v 0)).mpr hR; omega
    have hge_wm1 : ((w 0).val : ℤ) ≤ gridLineIntX u v (c - 1 : ℕ) := by
      by_contra h; push Not at h; exact hnot₃ ⟨v, hv, le_rfl, h⟩
    obtain ⟨v', hv', hle_v', hle_w⟩ := (hδ₄ (v 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hbw) hle_v' hv hv' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 (c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    have hcm1_add : c - 1 + 1 = c := by omega
    simp only [hcm1_add] at hstep
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hxm1 := gridLine_zero_int (huv u hu v hv) (c := c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exact ⟨hA.1.symm, hA.2.symm⟩
    · exfalso; omega

/-- **Lemma 10, left-endpoint sliding** (`lem:point-sliding-contiguous-regions`,
`main.tex:472-473`, `main.tex:1030-1031`): symmetric contiguous-threshold decomposition when
`v ∈ S₂` is fixed and `u ∈ S₁` varies. -/
theorem point_sliding_contiguous_regions_left {n b d : ℕ}
    {S₁ S₂ : Set (GridLattice n 2)}
    (hS₁ : ∀ u ∈ S₁, grid2Sum u = b)
    (hS₂ : ∀ v ∈ S₂, grid2Sum v = d)
    (huv : ∀ u ∈ S₁, ∀ v ∈ S₂, u ≤ v)
    (w : GridLattice n 2) (hbw : b ≤ grid2Sum w) (hwd : grid2Sum w ≤ d)
    {v : GridLattice n 2} (hv : v ∈ S₂) :
    ∃ δ₁ δ₂ δ₃ δ₄ : Fin (n + 1),
      (∀ u (hu : u ∈ S₁), (u 0).val < δ₁.val →
        (gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) 0).val < (w 0).val) ∧
      (∀ u (hu : u ∈ S₁), δ₁.val ≤ (u 0).val → (u 0).val < δ₄.val →
        gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) = w) ∧
      (∀ u (hu : u ∈ S₁), δ₄.val ≤ (u 0).val →
        (w 0).val < (gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd) 0).val) ∧
      (∀ (hw_lt : grid2Sum w < d) u (hu : u ∈ S₁), δ₁.val ≤ (u 0).val → (u 0).val < δ₂.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lc1 := gridLine (huv u hu v hv) (c := grid2Sum w + 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lc1 0).val = (Lc 0).val ∧ (Lc1 1).val = (Lc 1).val + 1) ∧
      (∀ (hw_lt : grid2Sum w < d) u (hu : u ∈ S₁), δ₂.val ≤ (u 0).val → (u 0).val < δ₄.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lc1 := gridLine (huv u hu v hv) (c := grid2Sum w + 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lc1 0).val = (Lc 0).val + 1 ∧ (Lc1 1).val = (Lc 1).val) ∧
      (∀ (h_gt : b < grid2Sum w) u (hu : u ∈ S₁), δ₁.val ≤ (u 0).val → (u 0).val < δ₃.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lcm1 := gridLine (huv u hu v hv) (c := grid2Sum w - 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lcm1 0).val + 1 = (Lc 0).val ∧ (Lcm1 1).val = (Lc 1).val) ∧
      (∀ (h_gt : b < grid2Sum w) u (hu : u ∈ S₁), δ₃.val ≤ (u 0).val → (u 0).val < δ₄.val →
        let Lc := gridLine (huv u hu v hv) (c := grid2Sum w) (by rw [hS₁ u hu]; exact hbw)
          (by rw [hS₂ v hv]; exact hwd)
        let Lcm1 := gridLine (huv u hu v hv) (c := grid2Sum w - 1)
          (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
        (Lcm1 0).val = (Lc 0).val ∧ (Lcm1 1).val + 1 = (Lc 1).val) := by
  classical
  set c := grid2Sum w
  have hmono_base (c' : ℤ) (hc'd : c' ≤ (d : ℤ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
      {u₁ u₂ : GridLattice n 2} (hu₁ : u₁ ∈ S₁) (hu₂ : u₂ ∈ S₁)
      (hx₁ : (u₁ 0).val = k₁) (hx₂ : (u₂ 0).val = k₂) :
      gridLineIntX u₁ v c' ≤ gridLineIntX u₂ v c' :=
    straight_line_monotone_left (huv u₁ hu₁ v hv) (huv u₂ hu₂ v hv)
      (hS₁ u₁ hu₁) (hS₁ u₂ hu₂) (hS₂ v hv) hc'd (by omega)
  let R₁ (k : ℕ) : Prop := ∃ u ∈ S₁, k ≤ (u 0).val ∧ gridLineIntX u v c < (w 0).val
  let R₄ (k : ℕ) : Prop := ∃ u ∈ S₁, k ≤ (u 0).val ∧ gridLineIntX u v c ≤ (w 0).val
  let R₂ (k : ℕ) : Prop :=
    c < d ∧ ∃ u ∈ S₁, k ≤ (u 0).val ∧ gridLineIntX u v (c + 1 : ℕ) ≤ (w 0).val
  let R₃ (k : ℕ) : Prop := ∃ u ∈ S₁, k ≤ (u 0).val ∧ gridLineIntX u v (c - 1 : ℕ) < (w 0).val
  obtain ⟨δ₁, hδ₁⟩ := exists_monotone_threshold (n := n) R₁
    (fun a b hab _ ⟨u, hu, hbu, hlt⟩ ↦ ⟨u, hu, hab.trans hbu, hlt⟩)
  obtain ⟨δ₄, hδ₄⟩ := exists_monotone_threshold (n := n) R₄
    (fun a b hab _ ⟨u, hu, hbu, hle⟩ ↦ ⟨u, hu, hab.trans hbu, hle⟩)
  obtain ⟨δ₂, hδ₂⟩ := exists_monotone_threshold (n := n) R₂
    (fun a b hab _ ⟨hcd, u, hu, hbu, hle⟩ ↦ ⟨hcd, u, hu, hab.trans hbu, hle⟩)
  obtain ⟨δ₃, hδ₃⟩ := exists_monotone_threshold (n := n) R₃
    (fun a b hab _ ⟨u, hu, hbu, hlt⟩ ↦ ⟨u, hu, hab.trans hbu, hlt⟩)
  refine ⟨δ₁, δ₂, δ₃, δ₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hlt
    obtain ⟨u', hu', hle_u', hlt_w⟩ := (hδ₁ (u 0)).mp hlt
    have hmon := hmono_base c (by exact_mod_cast hwd) hle_u' hu hu' rfl rfl
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    omega
  · intro u hu hge₁ hlt₄
    have hnot₁ : ¬ R₁ (u 0).val := fun hR ↦ by have := (hδ₁ (u 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra hlt_w; push Not at hlt_w; exact hnot₁ ⟨u, hu, le_rfl, hlt_w⟩
    obtain ⟨u', hu', hle_u', hle_w⟩ := (hδ₄ (u 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hwd) hle_u' hu hu' rfl rfl
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hs := grid2Sum_gridLine (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hc_def : c = (w 0).val + (w 1).val := rfl
    dsimp only [grid2Sum] at hs
    exact grid2_ext (by omega) (by omega)
  · intro u hu hge₄
    have hnot₄ : ¬ R₄ (u 0).val := fun hR ↦ by have := (hδ₄ (u 0)).mpr hR; omega
    have hgt_w : ((w 0).val : ℤ) < gridLineIntX u v c := by
      by_contra hle_w; push Not at hle_w; exact hnot₄ ⟨u, hu, le_rfl, hle_w⟩
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    omega
  · intro hw_lt u hu hge₁ hlt₂
    dsimp only
    have hnot₁ : ¬ R₁ (u 0).val := fun hR ↦ by have := (hδ₁ (u 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra h; push Not at h; exact hnot₁ ⟨u, hu, le_rfl, h⟩
    obtain ⟨_, u', hu', hle_u', hle_w1⟩ := (hδ₂ (u 0)).mp hlt₂
    have hmon1 := hmono_base (c + 1 : ℕ) (by omega) hle_u' hu hu' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 c
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; omega)
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hx1 := gridLine_zero_int (huv u hu v hv) (c := c + 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exact hA
    · exfalso; omega
  · intro hw_lt u hu hge₂ hlt₄
    dsimp only
    have hnot₂ : ¬ R₂ (u 0).val := fun hR ↦ by have := (hδ₂ (u 0)).mpr hR; omega
    have hgt_w1 : ((w 0).val : ℤ) < gridLineIntX u v (c + 1 : ℕ) := by
      by_contra h; push Not at h; exact hnot₂ ⟨hw_lt, u, hu, le_rfl, h⟩
    obtain ⟨u', hu', hle_u', hle_w⟩ := (hδ₄ (u 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hwd) hle_u' hu hu' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 c
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; omega)
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hx1 := gridLine_zero_int (huv u hu v hv) (c := c + 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exfalso; omega
    · exact hB
  · intro h_gt u hu hge₁ hlt₃
    dsimp only
    have hnot₁ : ¬ R₁ (u 0).val := fun hR ↦ by have := (hδ₁ (u 0)).mpr hR; omega
    have hge_w : ((w 0).val : ℤ) ≤ gridLineIntX u v c := by
      by_contra h; push Not at h; exact hnot₁ ⟨u, hu, le_rfl, h⟩
    obtain ⟨u', hu', hle_u', hlt_wm1⟩ := (hδ₃ (u 0)).mp hlt₃
    have hmonm1 := hmono_base (c - 1 : ℕ) (by omega) hle_u' hu hu' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 (c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    have hcm1_add : c - 1 + 1 = c := by omega
    simp only [hcm1_add] at hstep
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hxm1 := gridLine_zero_int (huv u hu v hv) (c := c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exfalso; omega
    · exact ⟨hB.1.symm, hB.2.symm⟩
  · intro h_gt u hu hge₃ hlt₄
    dsimp only
    have hnot₃ : ¬ R₃ (u 0).val := fun hR ↦ by have := (hδ₃ (u 0)).mpr hR; omega
    have hge_wm1 : ((w 0).val : ℤ) ≤ gridLineIntX u v (c - 1 : ℕ) := by
      by_contra h; push Not at h; exact hnot₃ ⟨u, hu, le_rfl, h⟩
    obtain ⟨u', hu', hle_u', hle_w⟩ := (hδ₄ (u 0)).mp hlt₄
    have hmon := hmono_base c (by exact_mod_cast hwd) hle_u' hu hu' rfl rfl
    have hstep := (straight_line_valid_spine (huv u hu v hv)).2.2 (c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    have hcm1_add : c - 1 + 1 = c := by omega
    simp only [hcm1_add] at hstep
    have hx := gridLine_zero_int (huv u hu v hv) (c := c)
      (by rw [hS₁ u hu]; exact hbw) (by rw [hS₂ v hv]; exact hwd)
    have hxm1 := gridLine_zero_int (huv u hu v hv) (c := c - 1)
      (by rw [hS₁ u hu]; omega) (by rw [hS₂ v hv]; omega)
    rcases hstep with hA | hB
    · exact ⟨hA.1.symm, hA.2.symm⟩
    · exfalso; omega

/-- **Source-note counterexample for Lemma 10** (`lem:point-sliding-contiguous-regions`,
`main.tex:459-461`): if `1`-indexed threshold `δ₁` is restricted to `[n] = {1, …, n}` (so in
`0`-indexed coordinates `1 ≤ δ₁.val ≤ n` with `v₁ ≤ δ₁` meaning `(v 0).val < δ₁.val`), then on
`\mathcal{L}_2^2` with `S₁ = {(0, 0)}`, `S₂ = {(0, 1)}`, `b = 0`, `d = 1`, and `w = (0, 0)`, no
such `δ₁ ≥ 1` exists because `(L((0,0), (0,1), 0))_0 = 0` is not strictly less than `w_0 = 0`. -/
theorem not_point_sliding_unextended_thresholds :
    let u : GridLattice 2 2 := mkGrid2 0 0
    let v : GridLattice 2 2 := mkGrid2 0 1
    let w : GridLattice 2 2 := mkGrid2 0 0
    u ≤ v ∧ grid2Sum u = 0 ∧ grid2Sum v = 1 ∧ 0 ≤ grid2Sum w ∧ grid2Sum w ≤ 1 ∧
      ¬ ∃ δ₁ : Fin 3, 1 ≤ δ₁.val ∧
        ((v 0).val < δ₁.val →
          (gridLine (show u ≤ v by rw [grid2_le_iff]; exact ⟨le_rfl, by decide⟩)
            (show grid2Sum u ≤ grid2Sum w from le_rfl)
            (show grid2Sum w ≤ grid2Sum v by decide) 0).val < (w 0).val) := by
  dsimp only
  refine ⟨by rw [grid2_le_iff]; exact ⟨le_rfl, by decide⟩, rfl, rfl, le_rfl, by decide, ?_⟩
  rintro ⟨δ₁, hδ₁, himp⟩
  have hv0 : (mkGrid2 (n := 2) 0 1 0).val < δ₁.val := by
    simp only [mkGrid2_zero, Fin.val_zero]; omega
  have hlt := himp hv0
  simp only [mkGrid2_zero, Fin.val_zero] at hlt
  exact Nat.not_lt_zero _ hlt

/-- **Source-note counterexample for Lemma 10 at the upper endpoint `c = d`**
(`lem:point-sliding-contiguous-regions`, `main.tex:467-468`): at `n = 2`, `u = (0, 0)`,
`v = (1, 1)`, `b = 0`, `d = 2`, and `w = (1, 1)` (`c = d = 2`), the raw `c + 1 = 3` point
`(gridLineIntX u v 3, 3 - gridLineIntX u v 3) = (2, 1)` leaves `[0, 1]²` (`2 ≥ n`), demonstrating
that `grid2Sum w < d` is required for the `c + 1` step clauses. -/
theorem not_point_sliding_at_upper_endpoint :
    let u : GridLattice 2 2 := mkGrid2 0 0
    let v : GridLattice 2 2 := mkGrid2 1 1
    u ≤ v ∧ grid2Sum u = 0 ∧ grid2Sum v = 2 ∧ gridLineIntX u v 3 = 2 := by
  dsimp only
  refine ⟨by rw [grid2_le_iff]; exact ⟨by decide, by decide⟩, rfl, rfl, ?_⟩
  dsimp only [gridLineIntX, gridLineRealX, grid2Sum, mkGrid2]
  norm_num [roundHalfUp]

end Papers.arxiv_2604_08223
