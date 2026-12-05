module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.Defs

import Mathlib.Tactic.Linarith

/-!
# Cyclic Distances and Arc Spans on Cycles (`arXiv:2602.18317`)

Provides modular cyclic-distance arithmetic and arc-enclosure theorems for index subsets of
`Fin m`, supporting Section 3 Claims 2–8 (`HoleGeometry.lean`) and Claim 1 (`MWIS.lean`).

## Main definitions

* `Papers.arxiv_2602_18317.cyclicFwd`: forward cyclic distance modulo `m`.
* `Papers.arxiv_2602_18317.cyclicDist`: undirected cyclic distance modulo `m`.

## Main results

* `Papers.arxiv_2602_18317.cycleGraph_adj_iff_cyclicDist`: adjacency on `cycleGraph m` equals
  unit cyclic distance.
* `Papers.arxiv_2602_18317.exists_cyclicArc_of_pairwise_cyclicDist_le`: pairwise distance `≤ D`
  implies containment in a cyclic arc of length `D + 1`.
* `Papers.arxiv_2602_18317.exists_cyclicArc_of_bipartite_cyclicDist_le`: cross-distance `≤ D`
  between nonempty `X, Y` implies `X ∪ Y` lies in a cyclic arc of length `2 * D + 1`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph

section CyclicArithmetic

/-- Forward cyclic distance from `a` to `b` modulo `m`. -/
@[expose] def cyclicFwd (m a b : ℕ) : ℕ :=
  (b % m + m - a % m) % m

/-- Undirected cyclic distance between `a` and `b` modulo `m`. -/
@[expose] def cyclicDist (m a b : ℕ) : ℕ :=
  min (cyclicFwd m a b) (cyclicFwd m b a)

/-- `cyclicFwd m a b < m` whenever `0 < m`. -/
theorem cyclicFwd_lt {m : ℕ} (hm : 0 < m) (a b : ℕ) : cyclicFwd m a b < m :=
  Nat.mod_lt _ hm

/-- `cyclicFwd m a a = 0`. -/
theorem cyclicFwd_self (m a : ℕ) : cyclicFwd m a a = 0 := by
  unfold cyclicFwd
  have h1 : a % m + m - a % m = m := by omega
  rw [h1, Nat.mod_self]

/-- `cyclicDist` is symmetric. -/
theorem cyclicDist_comm (m a b : ℕ) : cyclicDist m a b = cyclicDist m b a :=
  min_comm _ _

/-- `cyclicDist m a a = 0`. -/
theorem cyclicDist_self (m a : ℕ) : cyclicDist m a a = 0 := by
  simp [cyclicDist, cyclicFwd_self]

/-- `cyclicFwd m a b` depends only on `a % m` and `b % m`. -/
theorem cyclicFwd_mod (m a b : ℕ) : cyclicFwd m (a % m) (b % m) = cyclicFwd m a b := by
  simp [cyclicFwd]

/-- `cyclicDist m a b` depends only on `a % m` and `b % m`. -/
theorem cyclicDist_mod (m a b : ℕ) : cyclicDist m (a % m) (b % m) = cyclicDist m a b := by
  simp [cyclicDist, cyclicFwd]

/-- Explicit value of `cyclicFwd m a b` when `a < m` and `b < m`. -/
theorem cyclicFwd_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) :
    cyclicFwd m a b = if a ≤ b then b - a else m - (a - b) := by
  unfold cyclicFwd
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs with hab
  · have h1 : b + m - a = m + (b - a) := by omega
    rw [h1, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · have h1 : b + m - a = m - (a - b) := by omega
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)

/-- `cyclicFwd m a b = 0 ↔ a % m = b % m` for `0 < m`. -/
theorem cyclicFwd_eq_zero_iff {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    cyclicFwd m a b = 0 ↔ a % m = b % m := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [← cyclicFwd_mod, cyclicFwd_of_lt ha hb]
  split_ifs <;> omega

/-- `cyclicFwd m a b + cyclicFwd m b a = m` whenever `a % m ≠ b % m`. -/
theorem cyclicFwd_add_symm {m : ℕ} (hm : 0 < m) {a b : ℕ} (hne : a % m ≠ b % m) :
    cyclicFwd m a b + cyclicFwd m b a = m := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [← cyclicFwd_mod m a b, ← cyclicFwd_mod m b a, cyclicFwd_of_lt ha hb, cyclicFwd_of_lt hb ha]
  split_ifs <;> omega

/-- Undirected cyclic distance expressed solely via `cyclicFwd m a b` when `a % m ≠ b % m`. -/
theorem cyclicDist_eq_min_sub {m : ℕ} (hm : 0 < m) {a b : ℕ} (hne : a % m ≠ b % m) :
    cyclicDist m a b = min (cyclicFwd m a b) (m - cyclicFwd m a b) := by
  have hsym := cyclicFwd_add_symm hm hne
  have hba : cyclicFwd m b a = m - cyclicFwd m a b := by omega
  rw [cyclicDist, hba]

/-- Explicit value of `cyclicDist m a b` when `a < m` and `b < m`. -/
theorem cyclicDist_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) :
    cyclicDist m a b =
      min (if a ≤ b then b - a else m - (a - b)) (if b ≤ a then a - b else m - (b - a)) := by
  rw [cyclicDist, cyclicFwd_of_lt ha hb, cyclicFwd_of_lt hb ha]

/-- When `cyclicFwd m a b ≤ cyclicFwd m b a`, `cyclicDist m a b = cyclicFwd m a b`. -/
theorem cyclicDist_eq_cyclicFwd_of_le {m a b : ℕ} (h : cyclicFwd m a b ≤ cyclicFwd m b a) :
    cyclicDist m a b = cyclicFwd m a b :=
  min_eq_left h

/-- When `cyclicFwd m b a ≤ cyclicFwd m a b`, `cyclicDist m a b = cyclicFwd m b a`. -/
theorem cyclicDist_eq_cyclicFwd_symm_of_le {m a b : ℕ} (h : cyclicFwd m b a ≤ cyclicFwd m a b) :
    cyclicDist m a b = cyclicFwd m b a :=
  min_eq_right h

/-- Two indices within forward distance `< k` from a common base `c` have cyclic distance `< k`. -/
theorem cyclicDist_lt_of_cyclicFwd_lt {m c a b k : ℕ} (hc : c < m) (ha : a < m) (hb : b < m)
    (h1 : cyclicFwd m c a < k) (h2 : cyclicFwd m c b < k) :
    cyclicDist m a b < k := by
  rw [cyclicDist_of_lt ha hb]
  rw [cyclicFwd_of_lt hc ha] at h1
  rw [cyclicFwd_of_lt hc hb] at h2
  split_ifs at h1 h2 ⊢ <;> omega

/-- Translation invariance of `cyclicFwd`: shifting both endpoints by `c` preserves forward
distance modulo `m`. -/
theorem cyclicFwd_add_left (m c a b : ℕ) :
    cyclicFwd m (c + a) (c + b) = cyclicFwd m a b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cyclicFwd]
    omega
  · rw [← cyclicFwd_mod m (c + a) (c + b), ← cyclicFwd_mod m a b]
    have ha := Nat.mod_lt a hm
    have hb := Nat.mod_lt b hm
    have hca := Nat.mod_lt (c + a) hm
    have hcb := Nat.mod_lt (c + b) hm
    have hmod : (c + a) % m = (c % m + a % m) % m := Nat.add_mod c a m
    have hmod' : (c + b) % m = (c % m + b % m) % m := Nat.add_mod c b m
    have hc := Nat.mod_lt c hm
    rw [cyclicFwd_of_lt hca hcb, cyclicFwd_of_lt ha hb]
    have h1 : (c + a) % m = if c % m + a % m < m then c % m + a % m else c % m + a % m - m := by
      rw [hmod]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsplit : c % m + a % m = m + (c % m + a % m - m) := by omega
        calc (c % m + a % m) % m = (m + (c % m + a % m - m)) % m := congrArg (· % m) hsplit
          _ = (c % m + a % m - m) % m := Nat.add_mod_left _ _
          _ = c % m + a % m - m := Nat.mod_eq_of_lt (by omega)
    have h2 : (c + b) % m = if c % m + b % m < m then c % m + b % m else c % m + b % m - m := by
      rw [hmod']
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsplit : c % m + b % m = m + (c % m + b % m - m) := by omega
        calc (c % m + b % m) % m = (m + (c % m + b % m - m)) % m := congrArg (· % m) hsplit
          _ = (c % m + b % m - m) % m := Nat.add_mod_left _ _
          _ = c % m + b % m - m := Nat.mod_eq_of_lt (by omega)
    split_ifs at h1 h2 ⊢ <;> omega

/-- Translation invariance of `cyclicDist`: shifting both endpoints by `c` preserves cyclic
distance modulo `m`. -/
theorem cyclicDist_add_left (m c a b : ℕ) :
    cyclicDist m (c + a) (c + b) = cyclicDist m a b := by
  rw [cyclicDist, cyclicDist, cyclicFwd_add_left, cyclicFwd_add_left]

/-- `cyclicFwd m a (a + r) = r` for `r < m`. -/
theorem cyclicFwd_add_right {m : ℕ} (hm : 0 < m) (a : ℕ) {r : ℕ} (hr : r < m) :
    cyclicFwd m a (a + r) = r := by
  unfold cyclicFwd
  have h1 : (a + r) % m = (a % m + r) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  rw [h1]
  have ha := Nat.mod_lt a hm
  by_cases hlt : a % m + r < m
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : a % m + r + m - a % m = m + r := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  · have h2 : a % m + r = m + (a % m + r - m) := by omega
    have hmod : (a % m + r) % m = a % m + r - m := by
      calc (a % m + r) % m = (m + (a % m + r - m)) % m := congrArg (· % m) h2
        _ = (a % m + r - m) % m := Nat.add_mod_left _ _
        _ = a % m + r - m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h3 : a % m + r - m + m - a % m = r := by omega
    rw [h3, Nat.mod_eq_of_lt hr]

/-- Forward cyclic addition: `(a + cyclicFwd m a b) % m = b % m`. -/
theorem add_cyclicFwd_mod {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    (a + cyclicFwd m a b) % m = b % m := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [Nat.add_mod, ← cyclicFwd_mod, cyclicFwd_of_lt ha hb]
  split_ifs with h
  · have hlt : b % m - a % m < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : a % m + (b % m - a % m) = b % m := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have hlt : m - (a % m - b % m) < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : a % m + (m - (a % m - b % m)) = m + b % m := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hb]

/-- Right cancellation modulo `m`. -/
theorem mod_add_cancel_right {m x y c : ℕ} (hm : 0 < m)
    (h : (x + c) % m = (y + c) % m) : x % m = y % m := by
  rw [Nat.add_mod x c, Nat.add_mod y c] at h
  set a := x % m
  set b := y % m
  set d := c % m
  have ha : a < m := Nat.mod_lt x hm
  have hb : b < m := Nat.mod_lt y hm
  have hd : d < m := Nat.mod_lt c hm
  have hred : ∀ u < m, (u + d) % m = if u + d < m then u + d else u + d - m := by
    intro u hu
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h1 : u + d = m + (u + d - m) := by omega
      calc (u + d) % m = (m + (u + d - m)) % m := congrArg (· % m) h1
        _ = (u + d - m) % m := Nat.add_mod_left _ _
        _ = u + d - m := Nat.mod_eq_of_lt (by omega)
  rw [hred a ha, hred b hb] at h
  split_ifs at h <;> omega

/-- Difference of forward offsets from a common origin `o`. -/
theorem cyclicFwd_sub_of_le {m o u v : ℕ} (hm : 0 < m)
    (hle : cyclicFwd m o u ≤ cyclicFwd m o v) :
    cyclicFwd m u v = cyclicFwd m o v - cyclicFwd m o u := by
  set r₁ := cyclicFwd m o u
  set r₂ := cyclicFwd m o v
  have hr₂ : r₂ < m := cyclicFwd_lt hm o v
  have h1 : (o + r₁) % m = u % m := add_cyclicFwd_mod hm o u
  have h2 : (o + r₂) % m = v % m := add_cyclicFwd_mod hm o v
  have h3 : (u + (r₂ - r₁)) % m = v % m := by
    rw [Nat.add_mod, ← h1, ← Nat.add_mod]
    have : o + r₁ + (r₂ - r₁) = o + r₂ := by omega
    rw [this, h2]
  have h4 := cyclicFwd_add_right hm u (r := r₂ - r₁) (by omega)
  rw [← cyclicFwd_mod, h3, cyclicFwd_mod] at h4
  exact h4

/-- Shifting origin backwards by `R` maps every point within cyclic distance `R` of `z₀` into
`[0, 2 * R]`. -/
private lemma cyclicFwd_shift_le {m R z₀ z : ℕ} (hm : 0 < m) (h2R : 2 * R < m)
    (hz₀ : z₀ < m) (hd : cyclicDist m z₀ z ≤ R) :
    cyclicFwd m ((z₀ + m - R) % m) z ≤ 2 * R := by
  set o := (z₀ + m - R) % m
  have ho_add : (o + R) % m = z₀ := by
    rw [Nat.add_mod]; simp only [o, Nat.mod_mod, ← Nat.add_mod]
    have : z₀ + m - R + R = z₀ + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hz₀]
  rcases le_or_gt (cyclicFwd m z₀ z) (cyclicFwd m z z₀) with hle | hgt
  · have hfwd : cyclicFwd m z₀ z ≤ R := by simpa [cyclicDist, hle] using hd
    have heq : (o + (R + cyclicFwd m z₀ z)) % m = z % m := by
      calc (o + (R + cyclicFwd m z₀ z)) % m
          = ((o + R) % m + cyclicFwd m z₀ z % m) % m := by rw [← add_assoc, Nat.add_mod]
        _ = (z₀ % m + cyclicFwd m z₀ z % m) % m := by rw [ho_add, Nat.mod_eq_of_lt hz₀]
        _ = (z₀ + cyclicFwd m z₀ z) % m := (Nat.add_mod _ _ _).symm
        _ = z % m := add_cyclicFwd_mod hm z₀ z
    have h2 := cyclicFwd_add_right hm o (r := R + cyclicFwd m z₀ z) (by omega)
    rw [← cyclicFwd_mod, heq, cyclicFwd_mod] at h2
    omega
  · have hbwd : cyclicFwd m z z₀ ≤ R := by
      have : min (cyclicFwd m z₀ z) (cyclicFwd m z z₀) = cyclicFwd m z z₀ :=
        min_eq_right (le_of_lt hgt)
      rw [cyclicDist, this] at hd; exact hd
    have h1 : (o + (R - cyclicFwd m z z₀) + cyclicFwd m z z₀) % m =
        (z + cyclicFwd m z z₀) % m := by
      have hadd : o + (R - cyclicFwd m z z₀) + cyclicFwd m z z₀ = o + R := by omega
      rw [hadd, ho_add, add_cyclicFwd_mod hm, Nat.mod_eq_of_lt hz₀]
    have heq : (o + (R - cyclicFwd m z z₀)) % m = z % m := mod_add_cancel_right hm h1
    have h2 := cyclicFwd_add_right hm o (r := R - cyclicFwd m z z₀) (by omega)
    rw [← cyclicFwd_mod, heq, cyclicFwd_mod] at h2
    omega

/-- `cyclicDist` matches `cycleGraph m` adjacency for `3 ≤ m`. -/
theorem cycleGraph_adj_iff_cyclicDist {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ cyclicDist m i.val j.val = 1 := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, cyclicDist,
    cyclicFwd_of_lt i.isLt j.isLt, cyclicFwd_of_lt j.isLt i.isLt]
  by_cases heq : i.val = j.val
  · rw [heq]
    have hsub : m - j.val + j.val = m := by omega
    simp [hsub]
  · have h1 : (m - j.val + i.val) % m =
        if j.val ≤ i.val then i.val - j.val else m - (j.val - i.val) := by
      split_ifs with hji
      · have : m - j.val + i.val = m + (i.val - j.val) := by omega
        rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      · have : m - j.val + i.val = m - (j.val - i.val) := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (m - i.val + j.val) % m =
        if i.val ≤ j.val then j.val - i.val else m - (i.val - j.val) := by
      split_ifs with hij
      · have : m - i.val + j.val = m + (j.val - i.val) := by omega
        rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      · have : m - i.val + j.val = m - (i.val - j.val) := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    split_ifs <;> omega

/-- Triangle inequality for `cyclicDist` on `Fin m`. -/
theorem cyclicDist_triangle {m : ℕ} (i j k : Fin m) :
    cyclicDist m i.val k.val ≤ cyclicDist m i.val j.val + cyclicDist m j.val k.val := by
  have h1 : cyclicFwd m i.val k.val ≤ cyclicFwd m i.val j.val + cyclicFwd m j.val k.val := by
    rw [cyclicFwd_of_lt i.isLt k.isLt, cyclicFwd_of_lt i.isLt j.isLt, cyclicFwd_of_lt j.isLt k.isLt]
    split_ifs <;> omega
  have h2 : cyclicFwd m k.val i.val ≤ cyclicFwd m k.val j.val + cyclicFwd m j.val i.val := by
    rw [cyclicFwd_of_lt k.isLt i.isLt, cyclicFwd_of_lt k.isLt j.isLt, cyclicFwd_of_lt j.isLt i.isLt]
    split_ifs <;> omega
  have h3 : cyclicFwd m i.val k.val ≤ cyclicFwd m i.val j.val + cyclicFwd m k.val j.val ∨
      cyclicFwd m k.val i.val ≤ cyclicFwd m i.val j.val + cyclicFwd m k.val j.val := by
    rw [cyclicFwd_of_lt i.isLt k.isLt, cyclicFwd_of_lt k.isLt i.isLt,
      cyclicFwd_of_lt i.isLt j.isLt, cyclicFwd_of_lt k.isLt j.isLt]
    split_ifs <;> omega
  have h4 : cyclicFwd m i.val k.val ≤ cyclicFwd m j.val i.val + cyclicFwd m j.val k.val ∨
      cyclicFwd m k.val i.val ≤ cyclicFwd m j.val i.val + cyclicFwd m j.val k.val := by
    rw [cyclicFwd_of_lt i.isLt k.isLt, cyclicFwd_of_lt k.isLt i.isLt,
      cyclicFwd_of_lt j.isLt i.isLt, cyclicFwd_of_lt j.isLt k.isLt]
    split_ifs <;> omega
  simp only [cyclicDist]
  omega

/-- Any subset `Z ⊆ Fin m` of pairwise cyclic distance `≤ D` (with `3 * D < m`) lies in a
cyclic arc of length `D + 1` (i.e., `cyclicFwd m a i ≤ D`). -/
theorem exists_cyclicArc_of_pairwise_cyclicDist_le {m D : ℕ} (hm : 0 < m) (h3D : 3 * D < m)
    {Z : Set (Fin m)} (hZ : ∀ i ∈ Z, ∀ j ∈ Z, cyclicDist m i.val j.val ≤ D) :
    ∃ a < m, ∀ i ∈ Z, cyclicFwd m a i.val ≤ D := by
  classical
  by_cases hne : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    set o : ℕ := (z₀.val + m - D) % m
    have hf_le : ∀ i ∈ Z, cyclicFwd m o i.val ≤ 2 * D := fun i hi ↦
      cyclicFwd_shift_le hm (by omega) z₀.isLt (hZ z₀ hz₀ i hi)
    let Zfin : Finset (Fin m) := Finset.univ.filter (· ∈ Z)
    have hZfin_ne : Zfin.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩⟩
    obtain ⟨i_min, hi_min_mem, hi_min⟩ :=
      Finset.exists_min_image Zfin (fun i : Fin m ↦ cyclicFwd m o i.val) hZfin_ne
    have hi_min_Z : i_min ∈ Z := (Finset.mem_filter.mp hi_min_mem).2
    refine ⟨i_min.val, i_min.isLt, fun i hi ↦ ?_⟩
    have hle_min : cyclicFwd m o i_min.val ≤ cyclicFwd m o i.val :=
      hi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hi_le : cyclicFwd m o i.val ≤ 2 * D := hf_le i hi
    have hfwd_eq := cyclicFwd_sub_of_le hm hle_min
    have hd := hZ i_min hi_min_Z i hi
    by_cases heq : i_min.val = i.val
    · rw [heq, cyclicFwd_self]; exact Nat.zero_le D
    · have hsym := cyclicFwd_add_symm hm (a := i_min.val) (b := i.val) (by
        rw [Nat.mod_eq_of_lt i_min.isLt, Nat.mod_eq_of_lt i.isLt]; exact heq)
      rw [cyclicDist] at hd
      omega
  · refine ⟨0, hm, fun i hi ↦ (hne ⟨i, hi⟩).elim⟩

/-- Any two nonempty sets `X, Y ⊆ Fin m` (with `5 * D < m`) satisfying
`∀ x ∈ X, ∀ y ∈ Y, cyclicDist ≤ D` have `X ∪ Y` contained in a cyclic arc of length `2 * D + 1`. -/
theorem exists_cyclicArc_of_bipartite_cyclicDist_le {m D : ℕ} (hm : 0 < m) (h5D : 5 * D < m)
    {X Y : Set (Fin m)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : ∀ i ∈ X, ∀ j ∈ Y, cyclicDist m i.val j.val ≤ D) :
    ∃ a < m, ∀ i ∈ X ∪ Y, cyclicFwd m a i.val ≤ 2 * D := by
  classical
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨x₀, hx₀⟩ := hX
  have hpair : ∀ i ∈ X ∪ Y, ∀ j ∈ X ∪ Y, cyclicDist m i.val j.val ≤ 2 * D := by
    rintro i (hiX | hiY) j (hjX | hjY)
    · calc
        cyclicDist m i.val j.val ≤ cyclicDist m i.val y₀.val + cyclicDist m y₀.val j.val :=
          cyclicDist_triangle i y₀ j
        _ ≤ D + D := add_le_add (hXY i hiX y₀ hy₀) (by rw [cyclicDist_comm]; exact hXY j hjX y₀ hy₀)
        _ = 2 * D := by omega
    · exact (hXY i hiX j hjY).trans (by omega)
    · rw [cyclicDist_comm]; exact (hXY j hjX i hiY).trans (by omega)
    · calc
        cyclicDist m i.val j.val ≤ cyclicDist m i.val x₀.val + cyclicDist m x₀.val j.val :=
          cyclicDist_triangle i x₀ j
        _ ≤ D + D := add_le_add (by rw [cyclicDist_comm]; exact hXY x₀ hx₀ i hiY) (hXY x₀ hx₀ j hjY)
        _ = 2 * D := by omega
  set o : ℕ := (y₀.val + m - 2 * D) % m
  have hf_le : ∀ z ∈ X ∪ Y, cyclicFwd m o z.val ≤ 4 * D := fun z hz ↦ by
    have h := cyclicFwd_shift_le hm (R := 2 * D) (by omega) y₀.isLt
      (hpair y₀ (Or.inr hy₀) z hz)
    simpa [o, show 2 * (2 * D) = 4 * D by omega] using h
  let Zfin : Finset (Fin m) := Finset.univ.filter (· ∈ X ∪ Y)
  have hZfin_ne : Zfin.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, Or.inr hy₀⟩⟩
  obtain ⟨i_min, hi_min_mem, hi_min⟩ :=
    Finset.exists_min_image Zfin (fun i : Fin m ↦ cyclicFwd m o i.val) hZfin_ne
  have hi_min_Z : i_min ∈ X ∪ Y := (Finset.mem_filter.mp hi_min_mem).2
  have hcross : ∀ u ∈ X, ∀ v ∈ Y,
      (cyclicFwd m o u.val ≤ cyclicFwd m o v.val → cyclicFwd m o v.val - cyclicFwd m o u.val ≤ D) ∧
      (cyclicFwd m o v.val ≤ cyclicFwd m o u.val →
        cyclicFwd m o u.val - cyclicFwd m o v.val ≤ D) := by
    intro u hu v hv
    have hu4 := hf_le u (Or.inl hu)
    have hv4 := hf_le v (Or.inr hv)
    have hd := hXY u hu v hv
    constructor
    · intro hle
      have hf := cyclicFwd_sub_of_le hm hle
      by_cases heq : u.val = v.val
      · rw [heq] at hf ⊢; omega
      · have hsym := cyclicFwd_add_symm hm (a := u.val) (b := v.val) (by
          rw [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]; exact heq)
        rw [cyclicDist] at hd
        omega
    · intro hle
      have hf := cyclicFwd_sub_of_le hm hle
      by_cases heq : v.val = u.val
      · rw [heq] at hf ⊢; omega
      · have hsym := cyclicFwd_add_symm hm (a := v.val) (b := u.val) (by
          rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt]; exact heq)
        rw [cyclicDist_comm, cyclicDist] at hd
        omega
  refine ⟨i_min.val, i_min.isLt, fun i hi ↦ ?_⟩
  have hle_min : cyclicFwd m o i_min.val ≤ cyclicFwd m o i.val :=
    hi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  rw [cyclicFwd_sub_of_le hm hle_min]
  rcases hi_min_Z with hmX | hmY <;> rcases hi with hiX | hiY
  · have h1 := hcross i_min hmX y₀ hy₀
    have h2 := hcross i hiX y₀ hy₀
    have hmin_y : cyclicFwd m o i_min.val ≤ cyclicFwd m o y₀.val :=
      hi_min y₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, Or.inr hy₀⟩)
    by_cases hiy : cyclicFwd m o i.val ≤ cyclicFwd m o y₀.val
    · have := h1.1 hmin_y; omega
    · have := h1.1 hmin_y; have := h2.2 (by omega); omega
  · have := (hcross i_min hmX i hiY).1 hle_min; omega
  · have := (hcross i hiX i_min hmY).2 hle_min; omega
  · have h1 := hcross x₀ hx₀ i_min hmY
    have h2 := hcross x₀ hx₀ i hiY
    have hmin_x : cyclicFwd m o i_min.val ≤ cyclicFwd m o x₀.val :=
      hi_min x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Or.inl hx₀⟩)
    by_cases hix : cyclicFwd m o i.val ≤ cyclicFwd m o x₀.val
    · have := h1.2 hmin_x; omega
    · have := h1.2 hmin_x; have := h2.1 (by omega); omega

end CyclicArithmetic

end Papers.arxiv_2602_18317

end
