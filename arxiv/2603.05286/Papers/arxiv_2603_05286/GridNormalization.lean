module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Disk Normalization on Spaced Bipartite Integer Grids

This module establishes the geometric normalization lemma used in the unconditional NP-hardness
proof for Stationary Disk Cover (DC) and Kinetic Disk Cover (KDC) (Section 4, Theorem 1 of
`arXiv:2603.05286`).

Specifically, whenever all points `P ⊆ ℤ²` have even coordinate sum (`x + y ≡ 0 mod 2`), all
centers `Y ⊆ ℤ²` have odd coordinate sum (`x + y ≡ 1 mod 2`), and every point and center lies
on horizontal or vertical grid lines spaced by at least `15` (residues
`{0, 17, 32, 48, 112, 128, 143} mod 160`), every disk of radius `r ≥ √5` centered at `y ∈ Y`
covers strictly fewer than `r²` distinct points of `P`. Consequently, any continuous real disk
cover of `(P, Y)` normalizes to a `{0, 1}`-radius disk cover of no greater squared-radius sum.

## Main definitions

* `Papers.arxiv_2603_05286.gridToPoint2`: canonical embedding `ℤ × ℤ → Point2`.
* `Papers.arxiv_2603_05286.IsSpacedGridLine`: the 15-spaced grid-line predicate modulo `160`.

## Main results

* `Papers.arxiv_2603_05286.card_gridDisk_lt_sq`: every disk of radius `r ≥ √5` around a center
  on a spaced grid line contains strictly fewer than `r²` even-parity points on spaced grid lines.
* `Papers.arxiv_2603_05286.exists_unitDiskCover_le_of_covers`: every continuous real disk
  cover normalizes to a `{0, 1}`-radius cover of no greater squared-radius sum.
-/

public section

namespace Papers.arxiv_2603_05286

/-- Canonical embedding of an integer grid point `(x, y) ∈ ℤ × ℤ` into `Point2 = ℝ²`. -/
noncomputable def gridToPoint2 (p : ℤ × ℤ) : Point2 :=
  mkPoint2 (p.1 : ℝ) (p.2 : ℝ)

@[simp] theorem gridToPoint2_zero : gridToPoint2 (0, 0) = 0 := by
  have h : ‖gridToPoint2 (0, 0)‖ ^ 2 = 0 := by
    unfold gridToPoint2
    rw [norm_mkPoint2_sq]
    norm_num
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gridToPoint2 (0, 0))])

/-- Exact squared Euclidean distance between two integer grid points. -/
theorem norm_gridToPoint2_sub_sq (a b : ℤ × ℤ) :
    ‖gridToPoint2 a - gridToPoint2 b‖ ^ 2 =
      ((a.1 - b.1 : ℤ) : ℝ) ^ 2 + ((a.2 - b.2 : ℤ) : ℝ) ^ 2 := by
  unfold gridToPoint2
  rw [norm_mkPoint2_sub_sq]
  push_cast
  rfl

/-- Exact integer formula for squared Euclidean distance between grid points. -/
theorem norm_gridToPoint2_sub_sq_int (a b : ℤ × ℤ) :
    ‖gridToPoint2 a - gridToPoint2 b‖ ^ 2 =
      (((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 : ℤ) : ℝ) := by
  rw [norm_gridToPoint2_sub_sq]
  push_cast
  rfl

/-- Unit-distance equivalence on `ℤ × ℤ`: `‖a - b‖ = 1` iff `(a.1 - b.1)² + (a.2 - b.2)² = 1`. -/
theorem norm_gridToPoint2_sub_eq_one_iff (a b : ℤ × ℤ) :
    ‖gridToPoint2 a - gridToPoint2 b‖ = 1 ↔ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1 := by
  constructor
  · intro h
    have hsq : ‖gridToPoint2 a - gridToPoint2 b‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [norm_gridToPoint2_sub_sq_int] at hsq
    exact_mod_cast hsq
  · intro h
    have hsq : ‖gridToPoint2 a - gridToPoint2 b‖ ^ 2 = 1 := by
      rw [norm_gridToPoint2_sub_sq_int, h]
      norm_num
    have hnn := norm_nonneg (gridToPoint2 a - gridToPoint2 b)
    nlinarith

/-- Whenever `a` has odd coordinate sum and `b` has even coordinate sum, their squared Euclidean
distance is congruent to `1 (mod 4)`, hence equals `1` or is at least `5`. -/
theorem grid_parity_sqDist_one_or_ge_five {a b : ℤ × ℤ}
    (ha : (a.1 + a.2) % 2 = 1) (hb : (b.1 + b.2) % 2 = 0) :
    (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 1 ∨ 5 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
  set dx := a.1 - b.1
  set dy := a.2 - b.2
  have hpar : (dx + dy) % 2 = 1 := by omega
  by_cases hdx : dx = 0
  · have hdy_odd : dy % 2 = 1 := by omega
    by_cases h1 : dy = 1 ∨ dy = -1
    · left
      rcases h1 with h | h <;> rw [hdx, h] <;> norm_num
    · have hge3 : 3 ≤ dy ∨ dy ≤ -3 := by omega
      right
      rcases hge3 with h | h <;> nlinarith
  · by_cases hdy : dy = 0
    · have hdx_odd : dx % 2 = 1 := by omega
      by_cases h1 : dx = 1 ∨ dx = -1
      · left
        rcases h1 with h | h <;> rw [hdy, h] <;> norm_num
      · have hge3 : 3 ≤ dx ∨ dx ≤ -3 := by omega
        right
        rcases hge3 with h | h <;> nlinarith
    · right
      have hge1x : 1 ≤ dx ^ 2 := by
        have : 1 ≤ dx ∨ dx ≤ -1 := by omega
        rcases this with h | h <;> nlinarith
      have hge1y : 1 ≤ dy ^ 2 := by
        have : 1 ≤ dy ∨ dy ≤ -1 := by omega
        rcases this with h | h <;> nlinarith
      have hge2 : 2 ≤ dx ∨ dx ≤ -2 ∨ 2 ≤ dy ∨ dy ≤ -2 := by omega
      rcases hge2 with h | h | h | h <;> nlinarith

/-- The 15-spaced grid-line coordinate predicate: residues `{0, 17, 32, 48, 112, 128, 143}` modulo
`160`. Every pair of distinct coordinates satisfying `IsSpacedGridLine` differs by at least `15`.
-/
def IsSpacedGridLine (g : ℤ) : Prop :=
  g % 160 = 0 ∨ g % 160 = 17 ∨ g % 160 = 32 ∨ g % 160 = 48 ∨
    g % 160 = 112 ∨ g % 160 = 128 ∨ g % 160 = 143

theorem isSpacedGridLine_iff (g : ℤ) :
    IsSpacedGridLine g ↔
      g % 160 = 0 ∨ g % 160 = 17 ∨ g % 160 = 32 ∨ g % 160 = 48 ∨
        g % 160 = 112 ∨ g % 160 = 128 ∨ g % 160 = 143 :=
  Iff.rfl

/-- Any two distinct coordinates satisfying `IsSpacedGridLine` are separated by at least `15`. -/
theorem isSpacedGridLine_gap {a b : ℤ}
    (ha : IsSpacedGridLine a) (hb : IsSpacedGridLine b) (hne : a ≠ b) :
    15 ≤ |a - b| := by
  unfold IsSpacedGridLine at ha hb
  rw [le_abs]
  rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb | hb | hb <;>
    omega

/-- Any finite set of integers in `[L, U]` (`L ≤ U`) whose distinct elements are separated by at
least `d > 0` has cardinality bounded by `((U - L) / d) + 1`. -/
private theorem card_spaced_ints_le {S : Finset ℤ} {d : ℤ} (hd : 0 < d) {L U : ℝ} (hLU : L ≤ U)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ |a - b|)
    (hbounds : ∀ a ∈ S, L ≤ (a : ℝ) ∧ (a : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) / (d : ℝ) + 1 := by
  by_cases hne : S.Nonempty
  · let l := S.sort (· ≤ ·)
    have hlen : l.length = S.card := Finset.length_sort (· ≤ ·)
    have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : l.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hstep : ∀ (xs : List ℤ),
        xs.Pairwise (· ≤ ·) → xs.Nodup →
        (∀ x ∈ xs, x ∈ S) →
        (hxs : xs ≠ []) →
        xs[0]'(List.length_pos_of_ne_nil hxs) + ((xs.length - 1 : ℕ) : ℤ) * d ≤
          xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hxs) zero_lt_one) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h; exact (h rfl).elim
      | cons a t ih =>
        intro hp hnod hmem _
        cases t with
        | nil => simp
        | cons b rest =>
          have hab_le : a ≤ b := (List.pairwise_cons.mp hp).1 b (List.mem_cons_self ..)
          have hab_ne : a ≠ b := fun h =>
            (List.nodup_cons.mp hnod).1 (h ▸ List.mem_cons_self ..)
          have hab_gap : d ≤ |a - b| :=
            hgap a (hmem a (List.mem_cons_self ..)) b
              (hmem b (List.mem_cons_of_mem a (List.mem_cons_self ..))) hab_ne
          have hab : a + d ≤ b := by
            have : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
            omega
          have htail := ih (List.pairwise_cons.mp hp).2 (List.nodup_cons.mp hnod).2
            (fun x hx => hmem x (List.mem_cons_of_mem a hx)) (List.cons_ne_nil b rest)
          simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero] at htail ⊢
          have hlast :
              (a :: b :: rest)[rest.length + 1] =
                (b :: rest)[rest.length] := rfl
          rw [hlast]
          have hcast : ((rest.length + 1 : ℕ) : ℤ) * d = d + ((rest.length : ℕ) : ℤ) * d := by
            push_cast; ring
          omega
    have hlne : l ≠ [] := by
      intro hempty
      have := hlen
      rw [hempty] at this
      exact hne.card_pos.ne this
    have hspan := hstep l hsorted hnd (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx) hlne
    have hfirst_mem : l[0]'(List.length_pos_of_ne_nil hlne) ∈ S :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlast_mem : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hlne) zero_lt_one) ∈
        S :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hL : L ≤ (l[0]'(List.length_pos_of_ne_nil hlne) : ℝ) := (hbounds _ hfirst_mem).1
    have hU : (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hlne) zero_lt_one) : ℝ) ≤
        U := (hbounds _ hlast_mem).2
    have hspanR : (l[0]'(List.length_pos_of_ne_nil hlne) : ℝ) +
        ((S.card - 1 : ℕ) : ℝ) * (d : ℝ) ≤
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hlne) zero_lt_one) : ℝ) := by
      rw [← hlen]
      exact_mod_cast hspan
    have hcard_ge1 : 1 ≤ S.card := hne.card_pos
    have hcast_sub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hcard_ge1
    rw [hcast_sub] at hspanR
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hmul : ((S.card : ℝ) - 1) * (d : ℝ) ≤ U - L := by linarith
    have hdiv : (S.card : ℝ) - 1 ≤ (U - L) / (d : ℝ) := (le_div_iff₀ hdR).mpr hmul
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : 0 ≤ (U - L) / (d : ℝ) := div_nonneg (by linarith) hdR.le
    linarith

/-- If a finite set of integers in `[L, U]` has pairwise spacing at least `d > U - L`, it has
cardinality at most `1`. -/
private theorem card_spaced_ints_le_one {S : Finset ℤ} {d : ℤ} {L U : ℝ}
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ |a - b|)
    (hbounds : ∀ a ∈ S, L ≤ (a : ℝ) ∧ (a : ℝ) ≤ U)
    (hlt : U - L < (d : ℝ)) :
    S.card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hgt
  have h1 := hbounds a ha
  have h2 := hbounds b hb
  have hg : (d : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have := hgap a ha b hb hne
    exact_mod_cast this
  have habs : |(a : ℝ) - (b : ℝ)| ≤ U - L := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Small-radius (`r < 3`, `5 ≤ r²`) grid-disk bound: at most `4` even-parity spaced-grid
points lie in a closed disk of radius `r < 3` centered at an odd-parity spaced-grid point `y`. -/
private theorem card_gridDisk_le_four_of_lt_three {P : Finset (ℤ × ℤ)} {y : ℤ × ℤ} {r : ℝ}
    (hPpar : ∀ p ∈ P, (p.1 + p.2) % 2 = 0)
    (hypar : (y.1 + y.2) % 2 = 1)
    (hPgrid : ∀ p ∈ P, IsSpacedGridLine p.1 ∨ IsSpacedGridLine p.2)
    (hygrid : IsSpacedGridLine y.1 ∨ IsSpacedGridLine y.2)
    (hr_nonneg : 0 ≤ r) (hr_lt : r < 3) :
    (P.filter fun p => ‖gridToPoint2 y - gridToPoint2 p‖ ≤ r).card ≤ 4 := by
  classical
  set B := P.filter fun p => ‖gridToPoint2 y - gridToPoint2 p‖ ≤ r
  have hB_box : ∀ p ∈ B, |((p.1 - y.1 : ℤ) : ℝ)| ≤ r ∧ |((p.2 - y.2 : ℤ) : ℝ)| ≤ r := by
    intro p hp
    simp only [B, Finset.mem_filter] at hp
    have hsq : ‖gridToPoint2 y - gridToPoint2 p‖ ^ 2 ≤ r ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) hr_nonneg |>.mpr hp.2
    rw [norm_gridToPoint2_sub_sq] at hsq
    have hx : ((p.1 - y.1 : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := by
      have : ((y.1 - p.1 : ℤ) : ℝ) ^ 2 = ((p.1 - y.1 : ℤ) : ℝ) ^ 2 := by push_cast; ring
      nlinarith [sq_nonneg ((y.2 - p.2 : ℤ) : ℝ)]
    have hy' : ((p.2 - y.2 : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := by
      have : ((y.2 - p.2 : ℤ) : ℝ) ^ 2 = ((p.2 - y.2 : ℤ) : ℝ) ^ 2 := by push_cast; ring
      nlinarith [sq_nonneg ((y.1 - p.1 : ℤ) : ℝ)]
    exact ⟨abs_le_of_sq_le_sq hx hr_nonneg, abs_le_of_sq_le_sq hy' hr_nonneg⟩
  have hB_int : ∀ p ∈ B, (p.1 - y.1) ^ 2 + (p.2 - y.2) ^ 2 ≤ 8 := by
    intro p hp
    simp only [B, Finset.mem_filter] at hp
    have hsq : ‖gridToPoint2 y - gridToPoint2 p‖ ^ 2 < 9 := by
      have hle : ‖gridToPoint2 y - gridToPoint2 p‖ ^ 2 ≤ r ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) hr_nonneg |>.mpr hp.2
      nlinarith
    rw [norm_gridToPoint2_sub_sq_int] at hsq
    have hint : (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 < 9 := by exact_mod_cast hsq
    have heq : (p.1 - y.1) ^ 2 + (p.2 - y.2) ^ 2 = (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 := by ring
    omega
  -- Partition into the horizontal-line and vertical-line subsets, and note each direction has
  -- at most one spaced grid line in `[y - r, y + r]` (width `< 6 < 15`).
  have hunique_line : ∀ (c a b : ℤ),
      IsSpacedGridLine a → IsSpacedGridLine b →
      (-2 ≤ a - c ∧ a - c ≤ 2) → (-2 ≤ b - c ∧ b - c ≤ 2) → a = b := by
    intro c a b ha hb hac hbc
    by_contra hne
    have hgap := isSpacedGridLine_gap ha hb hne
    rw [le_abs] at hgap
    omega
  have hB_abs_le2 : ∀ p ∈ B,
      (-2 ≤ p.1 - y.1 ∧ p.1 - y.1 ≤ 2) ∧ (-2 ≤ p.2 - y.2 ∧ p.2 - y.2 ≤ 2) := by
    intro p hp
    have h8 := hB_int p hp
    constructor
    · have : (p.1 - y.1) ^ 2 ≤ 8 := by nlinarith [sq_nonneg (p.2 - y.2)]
      have h3 : -3 < p.1 - y.1 ∧ p.1 - y.1 < 3 := by constructor <;> nlinarith
      omega
    · have : (p.2 - y.2) ^ 2 ≤ 8 := by nlinarith [sq_nonneg (p.1 - y.1)]
      have h3 : -3 < p.2 - y.2 ∧ p.2 - y.2 < 3 := by constructor <;> nlinarith
      omega
  -- Case split on whether `y.2` or `y.1` is a spaced grid line.
  have hcore : ∀ (swap : Bool),
      (if swap then IsSpacedGridLine y.1 else IsSpacedGridLine y.2) →
      B.card ≤ 4 := by
    intro swap hyline
    -- Define the two candidate lines: `g_same` (equal to `y.2` or `y.1`) and `g_orth` (at most 1).
    let Bh := B.filter fun p => if swap then p.1 = y.1 else p.2 = y.2
    let Bo := B.filter fun p => if swap then IsSpacedGridLine p.2 else IsSpacedGridLine p.1
    have hB_sub : B ⊆ Bh ∪ Bo := by
      intro p hp
      simp only [Finset.mem_union, Bh, Bo, Finset.mem_filter]
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have habs := hB_abs_le2 p hp
      rcases hPgrid p hpP with hx | hy
      · cases swap
        · exact Or.inr ⟨hp, hx⟩
        · exact Or.inl ⟨hp, hunique_line y.1 p.1 y.1 hx hyline habs.1 (by omega)⟩
      · cases swap
        · exact Or.inl ⟨hp, hunique_line y.2 p.2 y.2 hy hyline habs.2 (by omega)⟩
        · exact Or.inr ⟨hp, hy⟩
    -- On `Bh`, the free coordinate differs from `y`'s by `±1` (odd parity, `|Δ| ≤ 2`).
    have hBh_sub : Bh ⊆
        (if swap then ({(y.1, y.2 - 1), (y.1, y.2 + 1)} : Finset (ℤ × ℤ))
         else ({(y.1 - 1, y.2), (y.1 + 1, y.2)} : Finset (ℤ × ℤ))) := by
      intro p hp
      simp only [Bh, Finset.mem_filter] at hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp.1).1
      have hpar := hPpar p hpP
      have habs := hB_abs_le2 p hp.1
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases p with ⟨px, py⟩
        dsimp only at hp habs hpar
        have : px = y.1 - 1 ∨ px = y.1 + 1 := by omega
        rcases this with rfl | rfl <;> simp [hp.2]
      · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases p with ⟨px, py⟩
        dsimp only at hp habs hpar
        have : py = y.2 - 1 ∨ py = y.2 + 1 := by omega
        rcases this with rfl | rfl <;> simp [hp.2]
    have hBh_card : Bh.card ≤ 2 := by
      refine (Finset.card_le_card hBh_sub).trans ?_
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact (Finset.card_insert_le _ _).trans (by simp)
    -- Now examine `Bo`: all points of `Bo` share ONE unique orthogonal spaced grid line `g`.
    by_cases hBo_empty : Bo.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hBo_empty
      simp only [Bo, Finset.mem_filter] at hq₀
      set g : ℤ := if swap then q₀.2 else q₀.1
      have hg_line : IsSpacedGridLine g := by
        cases swap <;> exact hq₀.2
      have hg_abs : -2 ≤ g - (if swap then y.2 else y.1) ∧
          g - (if swap then y.2 else y.1) ≤ 2 := by
        have h2 := hB_abs_le2 q₀ hq₀.1
        cases swap
        · simpa [g] using h2.1
        · simpa [g] using h2.2
      have hBo_on_g : ∀ p ∈ Bo, (if swap then p.2 else p.1) = g := by
        intro p hp
        simp only [Bo, Finset.mem_filter] at hp
        have habs := hB_abs_le2 p hp.1
        cases swap
        · exact hunique_line y.1 p.1 g hp.2 hg_line habs.1 hg_abs
        · exact hunique_line y.2 p.2 g hp.2 hg_line habs.2 hg_abs
      -- Split by parity of `g - y_orth`: if even, `|Bo| ≤ 2`; if odd, `|g - y_orth| = 1` and
      -- the point `(g, y_same)` already lies in `Bh`, so `|Bo \ Bh| ≤ 2`!
      by_cases hpar_g : (g - (if swap then y.2 else y.1)) % 2 = 0
      · have hBo_sub : Bo ⊆
            (if swap then ({(y.1 - 1, g), (y.1 + 1, g)} : Finset (ℤ × ℤ))
             else ({(g, y.2 - 1), (g, y.2 + 1)} : Finset (ℤ × ℤ))) := by
          intro p hp
          have hpg := hBo_on_g p hp
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hpar := hPpar p (Finset.mem_filter.mp hpB).1
          have habs := hB_abs_le2 p hpB
          cases swap
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hpg hpar_g ⊢
            rcases p with ⟨px, py⟩
            dsimp only at hpg habs hpar
            have : py = y.2 - 1 ∨ py = y.2 + 1 := by omega
            rcases this with rfl | rfl <;> simp [hpg]
          · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hpg hpar_g ⊢
            rcases p with ⟨px, py⟩
            dsimp only at hpg habs hpar
            have : px = y.1 - 1 ∨ px = y.1 + 1 := by omega
            rcases this with rfl | rfl <;> simp [hpg]
        have hBo_card : Bo.card ≤ 2 := by
          refine (Finset.card_le_card hBo_sub).trans ?_
          cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact (Finset.card_insert_le _ _).trans (by simp)
        calc B.card ≤ (Bh ∪ Bo).card := Finset.card_le_card hB_sub
          _ ≤ Bh.card + Bo.card := Finset.card_union_le _ _
          _ ≤ 2 + 2 := Nat.add_le_add hBh_card hBo_card
          _ = 4 := rfl
      · have hBo_sdiff_sub : Bo \ Bh ⊆
            (if swap then ({(y.1 - 2, g), (y.1 + 2, g)} : Finset (ℤ × ℤ))
             else ({(g, y.2 - 2), (g, y.2 + 2)} : Finset (ℤ × ℤ))) := by
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have hpg := hBo_on_g p hp.1
          have hpB : p ∈ B := (Finset.mem_filter.mp hp.1).1
          have hpnotBh : ¬ (if swap then p.1 = y.1 else p.2 = y.2) := fun heq =>
            hp.2 (Finset.mem_filter.mpr ⟨hpB, heq⟩)
          have hpar := hPpar p (Finset.mem_filter.mp hpB).1
          have habs := hB_abs_le2 p hpB
          cases swap
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hpg hpar_g hpnotBh ⊢
            rcases p with ⟨px, py⟩
            dsimp only at hpg habs hpar hpnotBh
            have : py = y.2 - 2 ∨ py = y.2 + 2 := by omega
            rcases this with rfl | rfl <;> simp [hpg]
          · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hpg hpar_g hpnotBh ⊢
            rcases p with ⟨px, py⟩
            dsimp only at hpg habs hpar hpnotBh
            have : px = y.1 - 2 ∨ px = y.1 + 2 := by omega
            rcases this with rfl | rfl <;> simp [hpg]
        have hBo_sdiff_card : (Bo \ Bh).card ≤ 2 := by
          refine (Finset.card_le_card hBo_sdiff_sub).trans ?_
          cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact (Finset.card_insert_le _ _).trans (by simp)
        have hunion : Bh ∪ Bo = Bh ∪ (Bo \ Bh) := by
          ext p; simp [Finset.mem_union]
        calc B.card ≤ (Bh ∪ Bo).card := Finset.card_le_card hB_sub
          _ = (Bh ∪ (Bo \ Bh)).card := by rw [hunion]
          _ ≤ Bh.card + (Bo \ Bh).card := Finset.card_union_le _ _
          _ ≤ 2 + 2 := Nat.add_le_add hBh_card hBo_sdiff_card
          _ = 4 := rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hBo_empty
      calc B.card ≤ (Bh ∪ Bo).card := Finset.card_le_card hB_sub
        _ = Bh.card := by simp [hBo_empty]
        _ ≤ 4 := hBh_card.trans (by omega)
  rcases hygrid with hx | hy
  · exact hcore true hx
  · exact hcore false hy

/-- **Core Density Inequality**: Every closed disk of radius `r ≥ √5` (`5 ≤ r²`) centered at an
odd-parity spaced-grid center `y` contains strictly fewer than `r²` even-parity spaced-grid
points of `P`. -/
theorem card_gridDisk_lt_sq {P : Finset (ℤ × ℤ)} {y : ℤ × ℤ} {r : ℝ}
    (hPpar : ∀ p ∈ P, (p.1 + p.2) % 2 = 0)
    (hypar : (y.1 + y.2) % 2 = 1)
    (hPgrid : ∀ p ∈ P, IsSpacedGridLine p.1 ∨ IsSpacedGridLine p.2)
    (hygrid : IsSpacedGridLine y.1 ∨ IsSpacedGridLine y.2)
    (hr_nonneg : 0 ≤ r) (hr5 : 5 ≤ r ^ 2) :
    ((P.filter fun p => ‖gridToPoint2 y - gridToPoint2 p‖ ≤ r).card : ℝ) < r ^ 2 := by
  classical
  by_cases hr3 : r < 3
  · have h4 := card_gridDisk_le_four_of_lt_three hPpar hypar hPgrid hygrid hr_nonneg hr3
    have h4R : ((P.filter fun p => ‖gridToPoint2 y - gridToPoint2 p‖ ≤ r).card : ℝ) ≤ 4 := by
      exact_mod_cast h4
    linarith
  · push Not at hr3
    set B := P.filter fun p => ‖gridToPoint2 y - gridToPoint2 p‖ ≤ r
    have hB_box : ∀ p ∈ B,
        (y.1 : ℝ) - r ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (y.1 : ℝ) + r ∧
        (y.2 : ℝ) - r ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (y.2 : ℝ) + r := by
      intro p hp
      simp only [B, Finset.mem_filter] at hp
      have hsq : ‖gridToPoint2 y - gridToPoint2 p‖ ^ 2 ≤ r ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) hr_nonneg |>.mpr hp.2
      rw [norm_gridToPoint2_sub_sq] at hsq
      have hx : ((p.1 : ℝ) - (y.1 : ℝ)) ^ 2 ≤ r ^ 2 := by
        have : ((y.1 - p.1 : ℤ) : ℝ) ^ 2 = ((p.1 : ℝ) - (y.1 : ℝ)) ^ 2 := by push_cast; ring
        nlinarith [sq_nonneg ((y.2 - p.2 : ℤ) : ℝ)]
      have hy' : ((p.2 : ℝ) - (y.2 : ℝ)) ^ 2 ≤ r ^ 2 := by
        have : ((y.2 - p.2 : ℤ) : ℝ) ^ 2 = ((p.2 : ℝ) - (y.2 : ℝ)) ^ 2 := by push_cast; ring
        nlinarith [sq_nonneg ((y.1 - p.1 : ℤ) : ℝ)]
      have hax := abs_le.mp (abs_le_of_sq_le_sq hx hr_nonneg)
      have hay := abs_le.mp (abs_le_of_sq_le_sq hy' hr_nonneg)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let Bv := B.filter fun p => IsSpacedGridLine p.1
    let Bh := B.filter fun p => IsSpacedGridLine p.2
    have hB_sub : B ⊆ Bv ∪ Bh := by
      intro p hp
      simp only [Finset.mem_union, Bv, Bh, Finset.mem_filter]
      rcases hPgrid p (Finset.mem_filter.mp hp).1 with hx | hy
      · exact Or.inl ⟨hp, hx⟩
      · exact Or.inr ⟨hp, hy⟩
    let Xlines := Bv.image Prod.fst
    let Ylines := Bh.image Prod.snd
    -- Each single line holds at most `r + 1` points of `B` (same parity => spacing ≥ 2).
    have hline_v : ∀ gx ∈ Xlines, ((Bv.filter fun p => p.1 = gx).card : ℝ) ≤ r + 1 := by
      intro gx _
      let Ys := (Bv.filter fun p => p.1 = gx).image Prod.snd
      have hinj : Set.InjOn Prod.snd (Bv.filter fun p => p.1 = gx : Set (ℤ × ℤ)) := by
        intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) heq
      have hcard_eq : (Bv.filter fun p => p.1 = gx).card = Ys.card :=
        (Finset.card_image_of_injOn hinj).symm
      rw [hcard_eq]
      have h2 := card_spaced_ints_le (S := Ys) (d := 2) (by omega)
        (L := (y.2 : ℝ) - r) (U := (y.2 : ℝ) + r) (by linarith)
        (fun a ha b hb hne => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
          simp only [Finset.mem_filter, Bv, B] at hp hq
          have hp2 := hPpar p hp.1.1.1
          have hq2 := hPpar q hq.1.1.1
          have hpx : p.1 = gx := hp.2
          have hqx : q.1 = gx := hq.2
          rw [le_abs]
          omega)
        (fun a ha => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
          have hpB : p ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          exact ⟨(hB_box p hpB).2.2.1, (hB_box p hpB).2.2.2⟩)
      have hsimp : ((y.2 : ℝ) + r - ((y.2 : ℝ) - r)) / (2 : ℤ) + 1 = r + 1 := by
        push_cast; ring
      linarith
    have hline_h : ∀ gy ∈ Ylines, ((Bh.filter fun p => p.2 = gy).card : ℝ) ≤ r + 1 := by
      intro gy _
      let Xs := (Bh.filter fun p => p.2 = gy).image Prod.fst
      have hinj : Set.InjOn Prod.fst (Bh.filter fun p => p.2 = gy : Set (ℤ × ℤ)) := by
        intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext heq (hp.2.trans hq.2.symm)
      have hcard_eq : (Bh.filter fun p => p.2 = gy).card = Xs.card :=
        (Finset.card_image_of_injOn hinj).symm
      rw [hcard_eq]
      have h2 := card_spaced_ints_le (S := Xs) (d := 2) (by omega)
        (L := (y.1 : ℝ) - r) (U := (y.1 : ℝ) + r) (by linarith)
        (fun a ha b hb hne => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
          simp only [Finset.mem_filter, Bh, B] at hp hq
          have hp2 := hPpar p hp.1.1.1
          have hq2 := hPpar q hq.1.1.1
          have hpy : p.2 = gy := hp.2
          have hqy : q.2 = gy := hq.2
          rw [le_abs]
          omega)
        (fun a ha => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
          have hpB : p ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          exact ⟨(hB_box p hpB).1, (hB_box p hpB).2.1⟩)
      have hsimp : ((y.1 : ℝ) + r - ((y.1 : ℝ) - r)) / (2 : ℤ) + 1 = r + 1 := by
        push_cast; ring
      linarith
    have hBv_card : (Bv.card : ℝ) ≤ (Xlines.card : ℝ) * (r + 1) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Bv) (t := Xlines)
        (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
      rw [hfib, Nat.cast_sum]
      calc (∑ gx ∈ Xlines, ((Bv.filter fun p => p.1 = gx).card : ℝ))
          ≤ ∑ _gx ∈ Xlines, (r + 1) := Finset.sum_le_sum hline_v
        _ = (Xlines.card : ℝ) * (r + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBh_card : (Bh.card : ℝ) ≤ (Ylines.card : ℝ) * (r + 1) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Bh) (t := Ylines)
        (fun p hp => Finset.mem_image_of_mem Prod.snd hp)
      rw [hfib, Nat.cast_sum]
      calc (∑ gy ∈ Ylines, ((Bh.filter fun p => p.2 = gy).card : ℝ))
          ≤ ∑ _gy ∈ Ylines, (r + 1) := Finset.sum_le_sum hline_h
        _ = (Ylines.card : ℝ) * (r + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_le : (B.card : ℝ) ≤ ((Xlines.card : ℝ) + (Ylines.card : ℝ)) * (r + 1) := by
      have h1 : B.card ≤ Bv.card + Bh.card :=
        (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
      have h1R : (B.card : ℝ) ≤ (Bv.card : ℝ) + (Bh.card : ℝ) := by exact_mod_cast h1
      linarith
    have hXgap : ∀ a ∈ Xlines, ∀ b ∈ Xlines, a ≠ b → 15 ≤ |a - b| := by
      intro a ha b hb hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact isSpacedGridLine_gap (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
    have hYgap : ∀ a ∈ Ylines, ∀ b ∈ Ylines, a ≠ b → 15 ≤ |a - b| := by
      intro a ha b hb hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact isSpacedGridLine_gap (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
    have hXbd : ∀ a ∈ Xlines, (y.1 : ℝ) - r ≤ (a : ℝ) ∧ (a : ℝ) ≤ (y.1 : ℝ) + r := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
      exact ⟨(hB_box p hpB).1, (hB_box p hpB).2.1⟩
    have hYbd : ∀ a ∈ Ylines, (y.2 : ℝ) - r ≤ (a : ℝ) ∧ (a : ℝ) ≤ (y.2 : ℝ) + r := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
      exact ⟨(hB_box p hpB).2.2.1, (hB_box p hpB).2.2.2⟩
    by_cases hr7 : r < 15 / 2
    · have hX1 : (Xlines.card : ℝ) ≤ 1 := by
        exact_mod_cast card_spaced_ints_le_one (d := 15) hXgap hXbd (by push_cast; linarith)
      have hY1 : (Ylines.card : ℝ) ≤ 1 := by
        exact_mod_cast card_spaced_ints_le_one (d := 15) hYgap hYbd (by push_cast; linarith)
      nlinarith
    · push Not at hr7
      have hXle := card_spaced_ints_le (d := 15) (by omega) (L := (y.1 : ℝ) - r)
        (U := (y.1 : ℝ) + r) (by linarith) hXgap hXbd
      have hYle := card_spaced_ints_le (d := 15) (by omega) (L := (y.2 : ℝ) - r)
        (U := (y.2 : ℝ) + r) (by linarith) hYgap hYbd
      have hXsimp : ((y.1 : ℝ) + r - ((y.1 : ℝ) - r)) / (15 : ℤ) + 1 = 2 * r / 15 + 1 := by
        push_cast; ring
      have hYsimp : ((y.2 : ℝ) + r - ((y.2 : ℝ) - r)) / (15 : ℤ) + 1 = 2 * r / 15 + 1 := by
        push_cast; ring
      rw [hXsimp] at hXle
      rw [hYsimp] at hYle
      nlinarith

/-- **Unit-Disk Normalization Theorem**: On any bipartite spaced-grid instance `(P, Y)` where
every point `P j` has some unit-distance center `Y i`, every continuous real disk cover `r`
normalizes to a `{0, 1}`-radius disk cover `S ⊆ Fin m` of no greater squared-radius sum. -/
theorem exists_unitDiskCover_le_of_covers {n m : ℕ}
    (P : Fin n → ℤ × ℤ) (Y : Fin m → ℤ × ℤ)
    (hPpar : ∀ j, ((P j).1 + (P j).2) % 2 = 0)
    (hYpar : ∀ i, ((Y i).1 + (Y i).2) % 2 = 1)
    (hPgrid : ∀ j, IsSpacedGridLine (P j).1 ∨ IsSpacedGridLine (P j).2)
    (hYgrid : ∀ i, IsSpacedGridLine (Y i).1 ∨ IsSpacedGridLine (Y i).2)
    (hunit : ∀ j, ∃ i, ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ = 1)
    {r : Fin m → NNReal}
    (hcov : (StaticDCInstance.mk (fun j => gridToPoint2 (P j))
      (fun i => gridToPoint2 (Y i))).Covers r) :
    ∃ S : Finset (Fin m),
      (∀ j : Fin n, ∃ i ∈ S, ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ = 1) ∧
      (S.card : ℝ) ≤ squaredRadiusSum r := by
  classical
  let Pset : Finset (ℤ × ℤ) := Finset.univ.image P
  have hPset_par : ∀ q ∈ Pset, (q.1 + q.2) % 2 = 0 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hPpar j
  have hPset_grid : ∀ q ∈ Pset, IsSpacedGridLine q.1 ∨ IsSpacedGridLine q.2 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hPgrid j
  have hcov' := (StaticDCInstance.covers_iff _ _).mp hcov
  -- Handle `m = 0` directly (then `n = 0` so `S = ∅` works trivially).
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, fun j => (Fin.elim0 (Classical.choose (hunit j))), ?_⟩
    simp [squaredRadiusSum_eq_sum]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let pick : ℤ × ℤ → Fin m := fun q =>
      if h : q ∈ Pset then Classical.choose (hunit (Classical.choose (Finset.mem_image.mp h)))
      else ⟨0, hm_pos⟩
    have hpick_spec : ∀ q ∈ Pset, ‖gridToPoint2 (Y (pick q)) - gridToPoint2 q‖ = 1 := by
      intro q hq
      have h1 := Classical.choose_spec (Finset.mem_image.mp hq)
      have h2 := Classical.choose_spec (hunit (Classical.choose (Finset.mem_image.mp hq)))
      simp only [pick, hq, ↓reduceDIte]
      exact (congrArg (fun x => ‖gridToPoint2 (Y (Classical.choose (hunit
        (Classical.choose (Finset.mem_image.mp hq))))) - gridToPoint2 x‖) h1.2).symm.trans h2
    let Iunit : Finset (Fin m) :=
      Finset.univ.filter fun i => 1 ≤ (r i : ℝ) ∧ (r i : ℝ) ^ 2 < 5
    let Ibig : Finset (Fin m) :=
      Finset.univ.filter fun i => 5 ≤ (r i : ℝ) ^ 2
    let Bi (i : Fin m) : Finset (ℤ × ℤ) :=
      Pset.filter fun q => ‖gridToPoint2 (Y i) - gridToPoint2 q‖ ≤ (r i : ℝ)
    let S : Finset (Fin m) := Iunit ∪ Ibig.biUnion fun i => (Bi i).image pick
    refine ⟨S, ?_, ?_⟩
    · intro j
      obtain ⟨i, hi⟩ := hcov' j
      have hsq_cases := grid_parity_sqDist_one_or_ge_five (hYpar i) (hPpar j)
      have hdist_ge1 : 1 ≤ ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ := by
        have hsq : 1 ≤ ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ ^ 2 := by
          rw [norm_gridToPoint2_sub_sq_int]
          rcases hsq_cases with h1 | h5
          · rw [h1]; norm_num
          · have : (5 : ℝ) ≤ (((Y i).1 - (P j).1) ^ 2 + ((Y i).2 - (P j).2) ^ 2 : ℤ) := by
              exact_mod_cast h5
            linarith
        nlinarith [norm_nonneg (gridToPoint2 (Y i) - gridToPoint2 (P j))]
      have hri_ge1 : 1 ≤ (r i : ℝ) := hdist_ge1.trans hi
      by_cases hbig : 5 ≤ (r i : ℝ) ^ 2
      · have hqmem : P j ∈ Pset := Finset.mem_image_of_mem P (Finset.mem_univ j)
        have hqBi : P j ∈ Bi i := Finset.mem_filter.mpr ⟨hqmem, hi⟩
        have himem : pick (P j) ∈ S := by
          refine Finset.mem_union_right _ ?_
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbig⟩,
            Finset.mem_image_of_mem pick hqBi⟩
        exact ⟨pick (P j), himem, hpick_spec (P j) hqmem⟩
      · push Not at hbig
        have hdist_eq1 : ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ = 1 := by
          rw [norm_gridToPoint2_sub_eq_one_iff]
          rcases hsq_cases with h1 | h5
          · exact h1
          · exfalso
            have hsq_le : ‖gridToPoint2 (Y i) - gridToPoint2 (P j)‖ ^ 2 ≤ (r i : ℝ) ^ 2 :=
              sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _) |>.mpr hi
            rw [norm_gridToPoint2_sub_sq_int] at hsq_le
            have h5R : (5 : ℝ) ≤ (((Y i).1 - (P j).1) ^ 2 + ((Y i).2 - (P j).2) ^ 2 : ℤ) := by
              exact_mod_cast h5
            linarith
        have himem : i ∈ S :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri_ge1, hbig⟩)
        exact ⟨i, himem, hdist_eq1⟩
    · have hScard : S.card ≤ Iunit.card + ∑ i ∈ Ibig, (Bi i).card := by
        calc S.card
            ≤ Iunit.card + (Ibig.biUnion fun i => (Bi i).image pick).card :=
              Finset.card_union_le _ _
          _ ≤ Iunit.card + ∑ i ∈ Ibig, ((Bi i).image pick).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ Iunit.card + ∑ i ∈ Ibig, (Bi i).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Finset.card_image_le) _
      have hScardR : (S.card : ℝ) ≤ (Iunit.card : ℝ) + ∑ i ∈ Ibig, ((Bi i).card : ℝ) := by
        exact_mod_cast hScard
      have hunit_le : (Iunit.card : ℝ) ≤ ∑ i ∈ Iunit, ((r i : ℝ) ^ 2) := by
        calc (Iunit.card : ℝ) = ∑ _i ∈ Iunit, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Iunit, ((r i : ℝ) ^ 2) := Finset.sum_le_sum fun i hi => by
            have h1 := (Finset.mem_filter.mp hi).2.1
            nlinarith
      have hbig_le : (∑ i ∈ Ibig, ((Bi i).card : ℝ)) ≤ ∑ i ∈ Ibig, ((r i : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h5 := (Finset.mem_filter.mp hi).2
        exact (card_gridDisk_lt_sq hPset_par (hYpar i) hPset_grid (hYgrid i)
          (NNReal.coe_nonneg _) h5).le
      have hdisj : Disjoint Iunit Ibig := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a := (Finset.mem_filter.mp h1).2.2
        have b := (Finset.mem_filter.mp h2).2
        linarith
      have hsub_sum :
          (∑ i ∈ Iunit, ((r i : ℝ) ^ 2)) + (∑ i ∈ Ibig, ((r i : ℝ) ^ 2)) ≤
            squaredRadiusSum r := by
        rw [← Finset.sum_union hdisj, squaredRadiusSum_eq_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      linarith

end Papers.arxiv_2603_05286
