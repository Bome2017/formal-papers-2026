module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.RhombusGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rhombus Grid $s$-of-$4$ Games: Section 5.2 (Theorem 12 & Dual $s = 3$ Upper Bound)

This module formalizes Section 5.2 (`\label{sec:rhombus}`, Theorem 12) and its Observation 1
dual upper bound for $s = 3$ (line 709) from
Duchêne, Gledel, and Stojaković (*"Positional $s$-of-$k$ games"*, `arXiv:2603.05007v1`) on both
toroidal rhombus grids `toroidalRhombusGridGame (12 * A) (4 * B)` ($A, B \ge 1$) and finite planar
rhombus grids `rhombusGridGame R C`:

- **Pairing strategy**: horizontal parity flip `rhomHorizFlipInv` (`rhomS2Pairing`) on
  $\mathbb{Z} \times \mathbb{Z}$ and `torusHorizFlipInv` (`torusS2Pairing`) on
  $\mathrm{ZMod}\ (12 A) \times \mathrm{ZMod}\ (4 B)$, matching $\{(2m, y), (2m + 1, y)\}$.
- **Orientation 1 (`dir1`)**: $2/3$ of all Orientation 1 rhombi are scored ($2$ internal pairs for
  even $x$, and $4$ horizontal pairs inside each triple at $x \equiv 1, 3, 5 \pmod 6$).
- **Orientation 2 (`dir2`)**: $1/2$ of all Orientation 2 rhombi are scored via matched distance-$2$
  pairs sharing a horizontal parity pair (`two_good_of_matched_pair`).
- **Orientation 3 (`dir3`)**: $5/12 = 1/4 + 1/6$ of all Orientation 3 rhombi are scored (matched
  even-$x$ vertical pairs for $1/4$, plus degree-$2$ worst-case counting via
  `deg_mul_card_pairs_le_sum_card_inter` and `sum_card_inter_le_of_uniform` on odd-$x$ rhombi
  for $1/6$).
- **Main results**: `thm_rhom_pairing_s2_torus`, `thm_rhom_s3_upper_torus`,
  `thm_rhom_pairing_s2_planar`, `thm_rhom_s2_planar`, `thm_rhom_s3_upper_planar`, and
  `thm_rhom_s2_s3_planar_asymp`.

## Source correspondence

- `main_journal.tex`: Section 5.2 (lines 646–679), Theorem 12, Figure 13, and Section 5.3 dual
  citation (line 709).

## Formalization Notes

None in this module (the $q = 5$ codegree erratum is documented in `RhombusGrid.lean`).
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Horizontal Parity-Flip Pairing and Shared Helpers -/

/-- Horizontal parity-flip involution `(2m, y) ↔ (2m + 1, y)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhomHorizFlipInv (p : ℤ × ℤ) : ℤ × ℤ :=
  (if p.1 % 2 = 0 then p.1 + 1 else p.1 - 1, p.2)

/-- Definitional unfolding of `rhomHorizFlipInv`. -/
lemma rhomHorizFlipInv_def (p : ℤ × ℤ) :
    rhomHorizFlipInv p = (if p.1 % 2 = 0 then p.1 + 1 else p.1 - 1, p.2) := rfl

/-- `rhomHorizFlipInv` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomHorizFlipInv_invol (p : ℤ × ℤ) : rhomHorizFlipInv (rhomHorizFlipInv p) = p := by
  dsimp only [rhomHorizFlipInv]
  split_ifs with h1 h2 h3 <;> first | omega | exact Prod.ext (by omega) rfl

/-- `rhomHorizFlipInv` has no fixed points on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomHorizFlipInv_ne (p : ℤ × ℤ) : rhomHorizFlipInv p ≠ p := by
  dsimp only [rhomHorizFlipInv]
  split_ifs <;> intro h <;> rw [Prod.mk.injEq] at h <;> omega

/-- Planar $s = 2$ pairing strategy on `rhombusGridGame R C`. -/
def rhomS2Pairing (R C : ℕ) : Pairing (rhombusGridGame R C).board :=
  pairingOfGlobalInvolution (rhombusGridGame R C).board rhomHorizFlipInv
    (fun v _ _ ↦ rhomHorizFlipInv_invol v) (fun v _ ↦ rhomHorizFlipInv_ne v)

/-- Toroidal horizontal parity-flip involution on `ZMod (12 * A) × ZMod (4 * B)`. -/
@[expose] def torusHorizFlipInv (A B : ℕ) (v : ZMod (12 * A) × ZMod (4 * B)) :
    ZMod (12 * A) × ZMod (4 * B) :=
  (zmodFlipEven ⟨6 * A, by ring⟩ v.1, v.2)

/-- Definitional unfolding of `torusHorizFlipInv`. -/
lemma torusHorizFlipInv_def (A B : ℕ) (v : ZMod (12 * A) × ZMod (4 * B)) :
    torusHorizFlipInv A B v = (zmodFlipEven ⟨6 * A, by ring⟩ v.1, v.2) := rfl

/-- `torusHorizFlipInv A B` is an involution. -/
lemma torusHorizFlipInv_invol (A B : ℕ) (v : ZMod (12 * A) × ZMod (4 * B)) :
    torusHorizFlipInv A B (torusHorizFlipInv A B v) = v :=
  Prod.ext (zmodFlipEven_invol ⟨6 * A, by ring⟩ v.1) rfl

/-- `torusHorizFlipInv A B` has no fixed points for $A \ge 1$. -/
lemma torusHorizFlipInv_ne {A : ℕ} (hA : 1 ≤ A) (B : ℕ) (v : ZMod (12 * A) × ZMod (4 * B)) :
    torusHorizFlipInv A B v ≠ v := fun h ↦
  zmodFlipEven_ne (by omega : 2 ≤ 12 * A) ⟨6 * A, by ring⟩ v.1 (congrArg Prod.fst h)

/-- Toroidal $s = 2$ pairing strategy on `toroidalRhombusGridGame (12 * A) (4 * B)`. -/
def torusS2Pairing (A B : ℕ) (hA : 1 ≤ A) :
    Pairing (toroidalRhombusGridGame (12 * A) (4 * B)).board :=
  pairingOfGlobalInvolution (toroidalRhombusGridGame (12 * A) (4 * B)).board
    (torusHorizFlipInv A B)
    (fun v _ _ ↦ torusHorizFlipInv_invol A B v)
    (fun v _ ↦ torusHorizFlipInv_ne hA B v)

private lemma planarS2_pair_hit {R C : ℕ} {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) {x y : ℤ}
    (hEven : x % 2 = 0) (hx0 : 0 ≤ x) (hxR : x + 1 < R + 2)
    (hy0 : 0 ≤ y) (hyC : y < C + 2) :
    (x, y) ∈ M ∨ (x + 1, y) ∈ M := by
  have hFlip : rhomHorizFlipInv (x, y) = (x + 1, y) := by
    rw [rhomHorizFlipInv_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hEven hn)]
  have hb1 : (x, y) ∈ (rhombusGridGame R C).board :=
    mem_rhombusGridBoard.mpr ⟨hx0, by omega, hy0, hyC⟩
  have hb2 : rhomHorizFlipInv (x, y) ∈ (rhombusGridGame R C).board := by
    rw [hFlip]; exact mem_rhombusGridBoard.mpr ⟨by omega, hxR, hy0, hyC⟩
  have h := mem_or_inv_mem_of_isTransversal hM hb1 hb2
  rwa [hFlip] at h

private lemma torusS2_pair_hit {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) (m : ZMod (12 * A)) (y : ZMod (4 * B)) :
    (2 * m, y) ∈ M ∨ (2 * m + 1, y) ∈ M := by
  have hFlip : torusHorizFlipInv A B (2 * m, y) = (2 * m + 1, y) := by
    rw [torusHorizFlipInv_def, zmodFlipEven_two_mul]
  have hBnd := mem_torusGridBoard (by omega : 0 < 12 * A) (by omega : 0 < 4 * B)
  have h := mem_or_inv_mem_of_isTransversal hM (hBnd _) (by rw [hFlip]; exact hBnd _)
  rwa [hFlip] at h

private lemma zmod_natCast_inj {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma torus_y_ne_add_one {B : ℕ} (hB : 1 ≤ B) (y : ZMod (4 * B)) : y ≠ y + 1 := by
  simpa using zmod_add_int_ne (N := 4 * B) (x := y) (a := 0) (b := 1) (by omega) (by omega)

private lemma torus_x_even_ne_odd {A : ℕ} (a b : ℕ) :
    ((2 * a : ℕ) : ZMod (12 * A)) ≠ ((2 * b + 1 : ℕ) : ZMod (12 * A)) := fun h ↦ by
  have hc := congrArg (ZMod.castHom ⟨6 * A, by ring⟩ (ZMod 2)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    map_add, map_mul, map_one, map_ofNat] at hc
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul, zero_add] at hc
  exact absurd hc (by decide)

private lemma two_good_of_two_row_pairs {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {e M : Finset (X × Y)} {a₀ a₁ : X} {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    (h00 : (a₀, y₀) ∈ e) (h10 : (a₁, y₀) ∈ e) (h01 : (a₀, y₁) ∈ e) (h11 : (a₁, y₁) ∈ e)
    (hRow0 : (a₀, y₀) ∈ M ∨ (a₁, y₀) ∈ M) (hRow1 : (a₀, y₁) ∈ M ∨ (a₁, y₁) ∈ M) :
    2 ≤ (e ∩ M).card := by
  rcases hRow0 with h0 | h0 <;> rcases hRow1 with h1 | h1
  · exact two_le_card_inter_of_mem_ne (fun h ↦ hy (congrArg Prod.snd h)) h00 h01 h0 h1
  · exact two_le_card_inter_of_mem_ne (fun h ↦ hy (congrArg Prod.snd h)) h00 h11 h0 h1
  · exact two_le_card_inter_of_mem_ne (fun h ↦ hy (congrArg Prod.snd h)) h10 h01 h0 h1
  · exact two_le_card_inter_of_mem_ne (fun h ↦ hy (congrArg Prod.snd h)) h10 h11 h0 h1

private lemma sixBlock_filter_four {V : Type*} [DecidableEq V] (f : ℕ → Finset V) (M : Finset V)
    {u₁ u₂ u₃ u₄ : V}
    (h0 : 2 ≤ (f 0 ∩ M).card) (h2 : 2 ≤ (f 2 ∩ M).card) (h4 : 2 ≤ (f 4 ∩ M).card)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (hm1 : u₁ ∈ M) (hm2 : u₂ ∈ M) (hm3 : u₃ ∈ M) (hm4 : u₄ ∈ M)
    (hr1 : u₁ ∈ f 1 ∨ u₁ ∈ f 3 ∨ u₁ ∈ f 5) (hr2 : u₂ ∈ f 1 ∨ u₂ ∈ f 3 ∨ u₂ ∈ f 5)
    (hr3 : u₃ ∈ f 1 ∨ u₃ ∈ f 3 ∨ u₃ ∈ f 5) (hr4 : u₄ ∈ f 1 ∨ u₄ ∈ f 3 ∨ u₄ ∈ f 5) :
    4 ≤ ((Finset.range 6).filter (fun d ↦ 2 ≤ (f d ∩ M).card)).card := by
  have hOdd : 2 ≤ (f 1 ∩ M).card ∨ 2 ≤ (f 3 ∩ M).card ∨ 2 ≤ (f 5 ∩ M).card := by
    have hC : ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    have hIn : ∀ {u}, u ∈ M → u ∈ f 1 ∨ u ∈ f 3 ∨ u ∈ f 5 →
        u ∈ (f 1 ∩ M) ∪ (f 3 ∩ M) ∪ (f 5 ∩ M) := by
      rintro u hm (h | h | h) <;> simp only [Finset.mem_union, Finset.mem_inter]
      · exact Or.inl (Or.inl ⟨h, hm⟩)
      · exact Or.inl (Or.inr ⟨h, hm⟩)
      · exact Or.inr ⟨h, hm⟩
    have hSub : ({u₁, u₂, u₃, u₄} : Finset V) ⊆ (f 1 ∩ M) ∪ (f 3 ∩ M) ∪ (f 5 ∩ M) := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hIn hm1 hr1
      · exact hIn hm2 hr2
      · exact hIn hm3 hr3
      · exact hIn hm4 hr4
    have hSum := le_trans (le_of_eq hC.symm) ((Finset.card_le_card hSub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
    omega
  have hFour : ∀ r ∈ ({1, 3, 5} : Finset ℕ), 2 ≤ (f r ∩ M).card →
      4 ≤ ((Finset.range 6).filter (fun d ↦ 2 ≤ (f d ∩ M).card)).card := by
    intro r hr hg
    have hr6 : r < 6 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
    have hNe : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
    have hC : ({0, 2, 4, r} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hNe.1.symm]),
        Finset.card_insert_of_notMem (by simp [hNe.2.1.symm]), Finset.card_pair hNe.2.2.symm]
    refine le_trans (le_of_eq hC.symm) (Finset.card_le_card fun d hd ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hd with rfl | rfl | rfl | rfl <;> [exact ⟨by omega, h0⟩; exact ⟨by omega, h2⟩;
      exact ⟨by omega, h4⟩; exact ⟨hr6, hg⟩]
  rcases hOdd with h1 | h3 | h5
  · exact hFour 1 (by simp) h1
  · exact hFour 3 (by simp) h3
  · exact hFour 5 (by simp) h5

private lemma dir1_sixBlock_good_of {X Y : Type*} [CommRing X] [CommRing Y]
    [DecidableEq X] [DecidableEq Y]
    (dir1 : X → Y → Finset (X × Y))
    (hMem : ∀ x y v, v ∈ dir1 x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1))
    (M : Finset (X × Y)) (x0 : X) (y : Y) (hy : y ≠ y + 1)
    (hHit : ∀ m : ℕ, m < 3 → ∀ z : Y, z = y ∨ z = y + 1 →
      (x0 + ((2 * m : ℕ) : X), z) ∈ M ∨ (x0 + ((2 * m : ℕ) : X) + 1, z) ∈ M)
    (hNe : ∀ a : ℕ, a = 2 ∨ a = 3 → ∀ b : ℕ, b = 4 ∨ b = 5 → x0 + (a : X) ≠ x0 + (b : X)) :
    4 ≤ ((Finset.range 6).filter (fun (d : ℕ) ↦ 2 ≤ (dir1 (x0 + (d : X)) y ∩ M).card)).card := by
  have hEven : ∀ m : ℕ, m < 3 → 2 ≤ (dir1 (x0 + ((2 * m : ℕ) : X)) y ∩ M).card := fun m hm ↦
    two_good_of_two_row_pairs hy
      ((hMem _ _ _).mpr (Or.inl rfl)) ((hMem _ _ _).mpr (Or.inr (Or.inl rfl)))
      ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl))))
      (hHit m hm y (Or.inl rfl)) (hHit m hm (y + 1) (Or.inr rfl))
  have hPick : ∀ (m : ℕ) (hm : m < 3) (z : Y) (hz : z = y ∨ z = y + 1),
      ∃ u : X × Y, u ∈ M ∧ u.2 = z ∧
        (u.1 = x0 + ((2 * m : ℕ) : X) ∨ u.1 = x0 + ((2 * m : ℕ) : X) + 1) := by
    intro m hm z hz
    rcases hHit m hm z hz with h | h
    · exact ⟨_, h, rfl, Or.inl rfl⟩
    · exact ⟨_, h, rfl, Or.inr rfl⟩
  obtain ⟨u₁, hu1M, hu1y, hu1x⟩ := hPick 1 (by omega) y (Or.inl rfl)
  obtain ⟨u₂, hu2M, hu2y, hu2x⟩ := hPick 1 (by omega) (y + 1) (Or.inr rfl)
  obtain ⟨u₃, hu3M, hu3y, hu3x⟩ := hPick 2 (by omega) y (Or.inl rfl)
  obtain ⟨u₄, hu4M, hu4y, hu4x⟩ := hPick 2 (by omega) (y + 1) (Or.inr rfl)
  have hDisjY : ∀ {a b : X × Y}, a.2 = y → b.2 = y + 1 → a ≠ b :=
    fun ha hb hEq ↦ hy (ha.symm.trans ((congrArg Prod.snd hEq).trans hb))
  have hDisjX : ∀ {a b : X × Y}, (a.1 = x0 + 2 ∨ a.1 = x0 + 3) →
      (b.1 = x0 + 4 ∨ b.1 = x0 + 5) → a ≠ b := by
    intro a b ha hb hEq; have hx := congrArg Prod.fst hEq
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hx
    · exact hNe 2 (Or.inl rfl) 4 (Or.inl rfl) (by simpa using hx)
    · exact hNe 2 (Or.inl rfl) 5 (Or.inr rfl) (by simpa using hx)
    · exact hNe 3 (Or.inr rfl) 4 (Or.inl rfl) (by simpa using hx)
    · exact hNe 3 (Or.inr rfl) 5 (Or.inr rfl) (by simpa using hx)
  have h12mem : ∀ {u : X × Y} {z : Y}, u.2 = z → (z = y ∨ z = y + 1) →
      (u.1 = x0 + ((2 * 1 : ℕ) : X) ∨ u.1 = x0 + ((2 * 1 : ℕ) : X) + 1) →
      u ∈ dir1 (x0 + (1 : ℕ)) y ∨ u ∈ dir1 (x0 + (3 : ℕ)) y ∨ u ∈ dir1 (x0 + (5 : ℕ)) y := by
    rintro ⟨ux, uy⟩ z rfl hz hx
    have hE1 : x0 + ((1 : ℕ) : X) + 1 = x0 + ((2 * 1 : ℕ) : X) := by push_cast; ring
    have hE3 : x0 + ((3 : ℕ) : X) = x0 + ((2 * 1 : ℕ) : X) + 1 := by push_cast; ring
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Or.inl ((hMem _ _ _).mpr (Or.inr (Or.inl (Prod.ext hE1.symm rfl))))
    · exact Or.inl ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr (Prod.ext hE1.symm rfl)))))
    · exact Or.inr (Or.inl ((hMem _ _ _).mpr (Or.inl (Prod.ext hE3.symm rfl))))
    · exact Or.inr (Or.inl ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl (Prod.ext hE3.symm rfl))))))
  have h34mem : ∀ {u : X × Y} {z : Y}, u.2 = z → (z = y ∨ z = y + 1) →
      (u.1 = x0 + ((2 * 2 : ℕ) : X) ∨ u.1 = x0 + ((2 * 2 : ℕ) : X) + 1) →
      u ∈ dir1 (x0 + (1 : ℕ)) y ∨ u ∈ dir1 (x0 + (3 : ℕ)) y ∨ u ∈ dir1 (x0 + (5 : ℕ)) y := by
    rintro ⟨ux, uy⟩ z rfl hz hx
    have hE3 : x0 + ((3 : ℕ) : X) + 1 = x0 + ((2 * 2 : ℕ) : X) := by push_cast; ring
    have hE5 : x0 + ((5 : ℕ) : X) = x0 + ((2 * 2 : ℕ) : X) + 1 := by push_cast; ring
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Or.inr (Or.inl ((hMem _ _ _).mpr (Or.inr (Or.inl (Prod.ext hE3.symm rfl)))))
    · exact Or.inr (Or.inl ((hMem _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Prod.ext hE3.symm rfl))))))
    · exact Or.inr (Or.inr ((hMem _ _ _).mpr (Or.inl (Prod.ext hE5.symm rfl))))
    · exact Or.inr (Or.inr ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl (Prod.ext hE5.symm rfl))))))
  have h23 : ∀ {u : X × Y}, (u.1 = x0 + ((2 * 1 : ℕ) : X) ∨ u.1 = x0 + ((2 * 1 : ℕ) : X) + 1) →
      u.1 = x0 + 2 ∨ u.1 = x0 + 3 := fun h ↦ by
    rcases h with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> ring
  have h45 : ∀ {u : X × Y}, (u.1 = x0 + ((2 * 2 : ℕ) : X) ∨ u.1 = x0 + ((2 * 2 : ℕ) : X) + 1) →
      u.1 = x0 + 4 ∨ u.1 = x0 + 5 := fun h ↦ by
    rcases h with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> ring
  exact sixBlock_filter_four (fun (d : ℕ) ↦ dir1 (x0 + (d : X)) y) M
    (by simpa using hEven 0 (by omega)) (by simpa using hEven 1 (by omega))
    (by simpa using hEven 2 (by omega))
    (hDisjY hu1y hu2y) (hDisjX (h23 hu1x) (h45 hu3x)) (hDisjX (h23 hu1x) (h45 hu4x))
    (hDisjX (h23 hu2x) (h45 hu3x)) (hDisjX (h23 hu2x) (h45 hu4x)) (hDisjY hu3y hu4y)
    hu1M hu2M hu3M hu4M
    (h12mem hu1y (Or.inl rfl) hu1x) (h12mem hu2y (Or.inr rfl) hu2x)
    (h34mem hu3y (Or.inl rfl) hu3x) (h34mem hu4y (Or.inr rfl) hu4x)

private lemma dir2_even_pair_good_of {X Y : Type*} [CommRing X] [CommRing Y]
    [DecidableEq X] [DecidableEq Y] (dir2 : X → Y → Finset (X × Y))
    (hMem : ∀ x y v, v ∈ dir2 x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x + 1, y + 1) ∨ v = (x + 2, y + 1))
    (M : Finset (X × Y)) (x : X) (y : Y) (hy : y ≠ y + 1)
    (h1 : (x, y) ∈ M ∨ (x + 1, y) ∈ M) (h2 : (x + 2, y) ∈ M ∨ (x + 3, y) ∈ M)
    (huv : (x + 2, y + 1) ∈ M ∨ (x + 3, y + 1) ∈ M) :
    2 ≤ (dir2 x y ∩ M).card ∨ 2 ≤ (dir2 (x + 2) y ∩ M).card :=
  two_good_of_matched_pair
    ((hMem _ _ _).mpr (Or.inl rfl)) ((hMem _ _ _).mpr (Or.inr (Or.inl rfl)))
    ((hMem _ _ _).mpr (Or.inl rfl)) ((hMem _ _ _).mpr (Or.inr (Or.inl (by ring_nf))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl (by ring_nf)))))
    (fun h ↦ hy.symm (congrArg Prod.snd h)) (fun h ↦ hy.symm (congrArg Prod.snd h))
    (fun h ↦ hy.symm (congrArg Prod.snd h)) (fun h ↦ hy.symm (congrArg Prod.snd h)) h1 h2 huv

private lemma dir2_odd_pair_good_of {X Y : Type*} [CommRing X] [CommRing Y]
    [DecidableEq X] [DecidableEq Y] (dir2 : X → Y → Finset (X × Y))
    (hMem : ∀ x y v, v ∈ dir2 x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x + 1, y + 1) ∨ v = (x + 2, y + 1))
    (M : Finset (X × Y)) (x : X) (y : Y) (hy : y ≠ y + 1)
    (h1 : (x + 1, y + 1) ∈ M ∨ (x + 2, y + 1) ∈ M)
    (h2 : (x + 3, y + 1) ∈ M ∨ (x + 4, y + 1) ∈ M)
    (huv : (x + 1, y) ∈ M ∨ (x + 2, y) ∈ M) :
    2 ≤ (dir2 x y ∩ M).card ∨ 2 ≤ (dir2 (x + 2) y ∩ M).card :=
  two_good_of_matched_pair
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl (by ring_nf)))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr (by ring_nf)))))
    ((hMem _ _ _).mpr (Or.inr (Or.inl rfl))) ((hMem _ _ _).mpr (Or.inl rfl))
    (fun h ↦ hy (congrArg Prod.snd h)) (fun h ↦ hy (congrArg Prod.snd h))
    (fun h ↦ hy (congrArg Prod.snd h)) (fun h ↦ hy (congrArg Prod.snd h)) h1 h2 huv

private lemma dir3_even_pair_good_of {X Y : Type*} [CommRing X] [CommRing Y]
    [DecidableEq X] [DecidableEq Y] (dir3 : X → Y → Finset (X × Y))
    (hMem : ∀ x y v, v ∈ dir3 x y ↔
      v = (x, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1) ∨ v = (x + 1, y + 2))
    (M : Finset (X × Y)) (x : X) (y : Y) (h12 : y + 1 ≠ y + 2) (h23 : y + 2 ≠ y + 3)
    (h1 : (x, y + 1) ∈ M ∨ (x + 1, y + 1) ∈ M) (h2 : (x, y + 3) ∈ M ∨ (x + 1, y + 3) ∈ M)
    (huv : (x + 1, y + 2) ∈ M ∨ (x, y + 2) ∈ M) :
    2 ≤ (dir3 x y ∩ M).card ∨ 2 ≤ (dir3 x (y + 2) ∩ M).card :=
  two_good_of_matched_pair
    ((hMem _ _ _).mpr (Or.inr (Or.inl rfl)))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hMem _ _ _).mpr (Or.inr (Or.inl (by ring_nf))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inl (by ring_nf)))))
    ((hMem _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))) ((hMem _ _ _).mpr (Or.inl rfl))
    (fun h ↦ h12.symm (congrArg Prod.snd h)) (fun h ↦ h12.symm (congrArg Prod.snd h))
    (fun h ↦ h23 (congrArg Prod.snd h)) (fun h ↦ h23 (congrArg Prod.snd h)) h1 h2 huv

private lemma card_add_add_le_of_disjoint {V : Type*} {A B C U : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    A.card + B.card + C.card ≤ U.card := by
  classical
  have h := Finset.card_le_card (Finset.union_subset (Finset.union_subset hAU hBU) hCU)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB] at h

private lemma planar_err_le (E D : ℕ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (E : ℝ) * ((R : ℝ) + C) ≤ (D : ℝ) * ε * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (E : ℝ)) / (3 * (D : ℝ) * ε))
  refine ⟨max N 1, fun R C hR hC ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_right N 1) hR
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_right N 1) hC
  have hRN : (N : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_left N 1) hR
  have hCN : (N : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_left N 1) hC
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDen : 0 < 3 * (D : ℝ) * ε := by positivity
  have h1 : 2 * (E : ℝ) ≤ (N : ℝ) * (3 * (D : ℝ) * ε) := ((div_lt_iff₀ hDen).mp hN).le
  have hER : 2 * (E : ℝ) * R ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * C := h1.trans (by nlinarith); nlinarith
  have hEC : 2 * (E : ℝ) * C ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * R := h1.trans (by nlinarith); nlinarith
  rw [rhombusGridGame_numWinningSets]; push_cast; linarith

/-! ### 2. Planar Orientation Bounds and Theorem 12 (`rhombusGridGame R C`) -/

private lemma planar_dir1_good_lb (R C : ℕ) {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) :
    ∃ G₁ : Finset (Finset (ℤ × ℤ)),
      (∀ e ∈ G₁, ∃ x y : ℤ, 0 ≤ x ∧ x < R ∧ 0 ≤ y ∧ y < C ∧ e = rhombusDir1 x y) ∧
      (∀ e ∈ G₁, 2 ≤ (e ∩ M).card) ∧ 4 * ((R / 6) * C) ≤ G₁.card := by
  let f : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun p ↦
    ((Finset.range 6).filter (fun d ↦
      2 ≤ (rhombusDir1 (6 * p.1 + d : ℕ) (p.2 : ℕ) ∩ M).card)).image
      (fun d ↦ rhombusDir1 (6 * p.1 + d : ℕ) (p.2 : ℕ))
  let Grid := Finset.range (R / 6) ×ˢ Finset.range C
  refine ⟨Grid.biUnion f, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨t, y⟩, hty, heF⟩ := Finset.mem_biUnion.mp he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hty
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp heF
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨(6 * t + d : ℕ), y, by omega, by omega, by omega, by omega, rfl⟩
  · intro e he
    obtain ⟨⟨t, y⟩, _, heF⟩ := Finset.mem_biUnion.mp he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp heF
    exact (Finset.mem_filter.mp hd).2
  · have hDisj : (Grid : Set (ℕ × ℕ)).PairwiseDisjoint f := by
      rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ hNe
      rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
      dsimp only [f] at he1 he2
      obtain ⟨d₁, hd1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨d₂, hd2, hEq⟩ := Finset.mem_image.mp he2
      rw [Finset.mem_filter, Finset.mem_range] at hd1 hd2
      obtain ⟨hx, hy⟩ := rhombusDir1_inj.mp hEq
      exact hNe (Prod.ext (by omega) (by omega))
    have hInjD : ∀ p : ℕ × ℕ, Set.InjOn
        (fun d ↦ rhombusDir1 (6 * p.1 + d : ℕ) (p.2 : ℕ)) (Finset.range 6) := by
      rintro ⟨t, y⟩ d₁ _ d₂ _ hEq; have := (rhombusDir1_inj.mp hEq).1; omega
    calc 4 * ((R / 6) * C) = 4 * Grid.card := by simp [Grid, Finset.card_product]
      _ = ∑ _ ∈ Grid, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Grid, (f p).card := Finset.sum_le_sum fun ⟨t, y⟩ hty ↦ by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hty
          dsimp only [f]
          rw [Finset.card_image_of_injOn ((hInjD (t, y)).mono (Finset.filter_subset _ _))]
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            dir1_sixBlock_good_of rhombusDir1 (fun _ _ _ ↦ mem_rhombusDir1) M
              ((6 * t : ℕ) : ℤ) (y : ℤ) (by omega)
              (fun m hm z hz ↦ planarS2_pair_hit hM (by omega) (by omega) (by omega)
                (by rcases hz with rfl | rfl <;> omega) (by rcases hz with rfl | rfl <;> omega))
              (fun a ha b hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega)
      _ = (Grid.biUnion f).card := (Finset.card_biUnion hDisj).symm

private lemma planar_dir2_good_lb (R C : ℕ) {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) :
    ∃ G₂ : Finset (Finset (ℤ × ℤ)),
      (∀ e ∈ G₂, ∃ x y : ℤ, 0 ≤ x ∧ x < R ∧ 0 ≤ y ∧ y < C ∧ e = rhombusDir2 x y) ∧
      (∀ e ∈ G₂, 2 ≤ (e ∩ M).card) ∧ 2 * ((R / 4) * C) ≤ G₂.card := by
  let g : ℕ × ℕ × ℕ → Finset (ℤ × ℤ) := fun ⟨k, y, r⟩ ↦
    if 2 ≤ (rhombusDir2 (4 * k + r : ℕ) (y : ℕ) ∩ M).card then
      rhombusDir2 (4 * k + r : ℕ) (y : ℕ)
    else rhombusDir2 (4 * k + r + 2 : ℕ) (y : ℕ)
  let I := Finset.range (R / 4) ×ˢ Finset.range C ×ˢ Finset.range 2
  refine ⟨I.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨k, y, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]; split_ifs
    · exact ⟨(4 * k + r : ℕ), y, by omega, by omega, by omega, by omega, rfl⟩
    · exact ⟨(4 * k + r + 2 : ℕ), y, by omega, by omega, by omega, by omega, rfl⟩
  · intro e he
    obtain ⟨⟨k, y, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]
    split_ifs with h
    · exact h
    · have hOut : 2 ≤ (rhombusDir2 (4 * k + r : ℕ) (y : ℕ) ∩ M).card ∨
          2 ≤ (rhombusDir2 (4 * k + r + 2 : ℕ) (y : ℕ) ∩ M).card := by
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using dir2_even_pair_good_of rhombusDir2
            (fun _ _ _ ↦ mem_rhombusDir2) M (4 * (k : ℤ)) (y : ℤ) (by omega)
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
        · simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using dir2_odd_pair_good_of rhombusDir2
            (fun _ _ _ ↦ mem_rhombusDir2) M (4 * (k : ℤ) + 1) (y : ℤ) (by omega)
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
            (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
      exact hOut.resolve_left h
  · have hInj : Set.InjOn g I := by
      rintro ⟨k₁, y₁, r₁⟩ h1 ⟨k₂, y₂, r₂⟩ h2 hEq
      simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only [g] at hEq
      split_ifs at hEq <;>
        (obtain ⟨hx, hy⟩ := rhombusDir2_inj.mp hEq
         simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)
    rw [Finset.card_image_of_injOn hInj]
    simp only [I, Finset.card_product, Finset.card_range]; exact le_of_eq (by ring)

private lemma planar_dir3_even_good_lb (R C : ℕ) {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) :
    ∃ G₃e : Finset (Finset (ℤ × ℤ)),
      (∀ e ∈ G₃e, ∃ m y : ℕ, 2 * m < R ∧ y < C ∧ e = rhombusDir3 (2 * m : ℕ) (y : ℕ)) ∧
      (∀ e ∈ G₃e, 2 ≤ (e ∩ M).card) ∧ 2 * ((R / 2) * (C / 4)) ≤ G₃e.card := by
  let g : ℕ × ℕ × ℕ → Finset (ℤ × ℤ) := fun ⟨m, ℓ, r⟩ ↦
    if 2 ≤ (rhombusDir3 (2 * m : ℕ) (4 * ℓ + r : ℕ) ∩ M).card then
      rhombusDir3 (2 * m : ℕ) (4 * ℓ + r : ℕ)
    else rhombusDir3 (2 * m : ℕ) (4 * ℓ + r + 2 : ℕ)
  let I := Finset.range (R / 2) ×ˢ Finset.range (C / 4) ×ˢ Finset.range 2
  refine ⟨I.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨m, ℓ, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]; split_ifs
    · exact ⟨m, 4 * ℓ + r, by omega, by omega, rfl⟩
    · exact ⟨m, 4 * ℓ + r + 2, by omega, by omega, rfl⟩
  · intro e he
    obtain ⟨⟨m, ℓ, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]
    split_ifs with h
    · exact h
    · have hp := dir3_even_pair_good_of rhombusDir3 (fun _ _ _ ↦ mem_rhombusDir3) M
        (2 * (m : ℤ)) (4 * (ℓ : ℤ) + r) (by omega) (by omega)
        (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
        (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega))
        (planarS2_pair_hit hM (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      have hp' : 2 ≤ (rhombusDir3 (2 * m : ℕ) (4 * ℓ + r : ℕ) ∩ M).card ∨
          2 ≤ (rhombusDir3 (2 * m : ℕ) (4 * ℓ + r + 2 : ℕ) ∩ M).card := by
        simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hp
      exact hp'.resolve_left h
  · have hInj : Set.InjOn g I := by
      rintro ⟨m₁, ℓ₁, r₁⟩ h1 ⟨m₂, ℓ₂, r₂⟩ h2 hEq
      simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only [g] at hEq
      split_ifs at hEq <;>
        (obtain ⟨hx, hy⟩ := rhombusDir3_inj.mp hEq
         simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)
    rw [Finset.card_image_of_injOn hInj]
    simp only [I, Finset.card_product, Finset.card_range]; exact le_of_eq (by ring)

private lemma planar_dir3_odd_good_lb (R C : ℕ) {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) :
    ∃ G₃o : Finset (Finset (ℤ × ℤ)),
      (∀ e ∈ G₃o, ∃ m y : ℕ, 2 * m + 1 < R ∧ y < C ∧ e = rhombusDir3 (2 * m + 1 : ℕ) (y : ℕ)) ∧
      (∀ e ∈ G₃o, 2 ≤ (e ∩ M).card) ∧
      (R / 2) * C ≤ 3 * G₃o.card + 4 * (R / 2) + 2 * C := by
  let S_odd : Finset (Finset (ℤ × ℤ)) :=
    (Finset.range (R / 2) ×ˢ Finset.range C).image (fun p ↦ rhombusDir3 (2 * p.1 + 1 : ℕ) p.2)
  let G₃o := S_odd.filter (fun e ↦ 2 ≤ (e ∩ M).card)
  refine ⟨G₃o, ?_, fun _ he ↦ (Finset.mem_filter.mp he).2, ?_⟩
  · intro e he
    obtain ⟨⟨m, y⟩, hmy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmy
    exact ⟨m, y, by omega, hmy.2, rfl⟩
  · let Q : Finset (Finset (ℤ × ℤ)) := (Finset.Ico 1 (R / 2) ×ˢ Finset.Ico 2 C).image
      (fun p ↦ ({((2 * p.1 : ℤ), (p.2 : ℤ)), ((2 * p.1 + 1 : ℤ), (p.2 : ℤ))} : Finset (ℤ × ℤ)))
    have hSCard : S_odd.card = (R / 2) * C := by
      rw [Finset.card_image_of_injOn (fun ⟨m₁, y₁⟩ _ ⟨m₂, y₂⟩ _ hEq ↦ by
        obtain ⟨hx, hy⟩ := rhombusDir3_inj.mp hEq; exact Prod.ext (by omega) (by omega)),
        Finset.card_product, Finset.card_range, Finset.card_range]
    have hQCard : Q.card = (R / 2 - 1) * (C - 2) := by
      rw [Finset.card_image_of_injOn (fun ⟨m₁, y₁⟩ _ ⟨m₂, y₂⟩ _ hEq ↦ by
        have hm := hEq ▸ Finset.mem_insert_self ((2 * m₁ : ℤ), (y₁ : ℤ))
          {((2 * m₁ + 1 : ℤ), (y₁ : ℤ))}
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        exact Prod.ext (by omega) (by omega)), Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    have hQDisj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p q := by
      intro p hp q hq hpq
      obtain ⟨⟨m₁, y₁⟩, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨m₂, y₂⟩, _, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.disjoint_left]; intro ⟨vx, vy⟩ h1 h2; apply hpq
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rw [show m₁ = m₂ by omega, show y₁ = y₂ by omega]
    have hDeg : ∀ v ∈ Q.biUnion id, 2 ≤ (S_odd.filter (v ∈ ·)).card := by
      intro v hv
      obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨⟨m, y⟩, hmy, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hmy
      have hMemS : ∀ a b : ℕ, a < R / 2 → b < C → rhombusDir3 (2 * a + 1 : ℕ) b ∈ S_odd :=
        fun a b ha hb ↦ Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩
      rcases Finset.mem_insert.mp hvq with rfl | hvq'
      · let e₁ := rhombusDir3 (2 * (m - 1) + 1 : ℕ) (y - 2 : ℕ)
        let e₂ := rhombusDir3 (2 * (m - 1) + 1 : ℕ) (y - 1 : ℕ)
        have he12 : e₁ ≠ e₂ := fun hEq ↦ by have := (rhombusDir3_inj.mp hEq).2; omega
        rw [← Finset.card_pair he12]
        refine Finset.card_le_card fun e he ↦ ?_; rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hMemS (m - 1) (y - 2) (by omega) (by omega), by
            dsimp only [e₁]; rw [show (2 * m : ℤ) = ((2 * (m - 1) + 1 : ℕ) : ℤ) + 1 by omega,
              show (y : ℤ) = ((y - 2 : ℕ) : ℤ) + 2 by omega]
            exact mem_rhombusDir3.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
        · rw [Finset.mem_singleton.mp he']
          exact ⟨hMemS (m - 1) (y - 1) (by omega) (by omega), by
            dsimp only [e₂]; rw [show (2 * m : ℤ) = ((2 * (m - 1) + 1 : ℕ) : ℤ) + 1 by omega,
              show (y : ℤ) = ((y - 1 : ℕ) : ℤ) + 1 by omega]
            exact mem_rhombusDir3.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · rw [Finset.mem_singleton.mp hvq']
        let e₁ := rhombusDir3 (2 * m + 1 : ℕ) (y - 1 : ℕ)
        let e₂ := rhombusDir3 (2 * m + 1 : ℕ) (y : ℕ)
        have he12 : e₁ ≠ e₂ := fun hEq ↦ by have := (rhombusDir3_inj.mp hEq).2; omega
        rw [← Finset.card_pair he12]
        refine Finset.card_le_card fun e he ↦ ?_; rw [Finset.mem_filter]
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hMemS m (y - 1) (by omega) (by omega), by
            dsimp only [e₁]; rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
              show (y : ℤ) = ((y - 1 : ℕ) : ℤ) + 1 by omega]
            exact mem_rhombusDir3.mpr (Or.inr (Or.inl rfl))⟩
        · rw [Finset.mem_singleton.mp he']
          exact ⟨hMemS m y (by omega) (by omega), by
            dsimp only [e₂]; rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl]
            exact mem_rhombusDir3.mpr (Or.inl rfl)⟩
    have hHit : ∀ q ∈ Q, (q ∩ M).Nonempty := by
      intro q hq; obtain ⟨⟨m, y⟩, hmy, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hmy
      rcases planarS2_pair_hit hM (x := 2 * (m : ℤ)) (y := (y : ℤ)) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h | h
      · exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
      · exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩⟩
    have hDegSum := deg_mul_card_pairs_le_sum_card_inter S_odd Q M 2 hQDisj hDeg hHit
    have hUnifSum := sum_card_inter_le_of_uniform S_odd M (k := 4) (s := 2)
      (fun e he ↦ by obtain ⟨⟨m, y⟩, _, rfl⟩ := Finset.mem_image.mp he; exact card_rhombusDir3 _ _)
      (by omega) (by omega)
    change ∑ e ∈ S_odd, (e ∩ M).card ≤ (2 - 1) * S_odd.card + (4 + 1 - 2) * G₃o.card at hUnifSum
    have hAlg : 2 * ((R / 2) * C) ≤ 2 * Q.card + 4 * (R / 2) + 2 * C := by
      rw [hQCard]
      by_cases hR : R / 2 < 1
      · have : R / 2 = 0 := by omega
        simp [this]
      · by_cases hC : C < 2
        · rcases (by omega : C = 0 ∨ C = 1) with rfl | rfl <;> simp; omega
        · have hR' : 1 ≤ R / 2 := by omega
          have hC' : 2 ≤ C := by omega
          zify [hR', hC']; linarith
    rw [hSCard] at hUnifSum; omega

private lemma planar_dir3_good_lb (R C : ℕ) {M : Finset (ℤ × ℤ)}
    (hM : (rhomS2Pairing R C).IsTransversal M) :
    ∃ G₃ : Finset (Finset (ℤ × ℤ)),
      (∀ e ∈ G₃, ∃ x y : ℤ, 0 ≤ x ∧ x < R ∧ 0 ≤ y ∧ y < C ∧ e = rhombusDir3 x y) ∧
      (∀ e ∈ G₃, 2 ≤ (e ∩ M).card) ∧ 5 * (R * C) ≤ 12 * G₃.card + 17 * R + 13 * C := by
  obtain ⟨G₃e, hEWin, hEGood, hECard⟩ := planar_dir3_even_good_lb R C hM
  obtain ⟨G₃o, hOWin, hOGood, hOCard⟩ := planar_dir3_odd_good_lb R C hM
  have hDisj : Disjoint G₃e G₃o := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨m₁, y₁, _, _, rfl⟩ := hEWin e he1
    obtain ⟨m₂, y₂, _, _, hEq⟩ := hOWin _ he2
    have := (rhombusDir3_inj.mp hEq).1; omega
  refine ⟨G₃e ∪ G₃o, ?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_union.mp he with he | he
    · obtain ⟨m, y, hm, hy, rfl⟩ := hEWin e he
      exact ⟨(2 * m : ℕ), y, by omega, by omega, by omega, by omega, rfl⟩
    · obtain ⟨m, y, hm, hy, rfl⟩ := hOWin e he
      exact ⟨(2 * m + 1 : ℕ), y, by omega, by omega, by omega, by omega, rfl⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he <;> [exact hEGood e he; exact hOGood e he]
  · rw [Finset.card_union_of_disjoint hDisj]
    have hEvenRC : (R / 2) * C ≤ 2 * G₃e.card + 3 * (R / 2) := by
      have hMul : (R / 2) * C ≤ (R / 2) * (4 * (C / 4) + 3) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at hMul
      have hMul2 : (R / 2) * (4 * (C / 4)) = 4 * ((R / 2) * (C / 4)) := by ring
      omega
    have hRC2 : R * C ≤ 2 * ((R / 2) * C) + C := by
      have hMul : R * C ≤ (2 * (R / 2) + 1) * C := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hMul; exact hMul
    omega

/-- **Theorem 12 on the Finite Planar Rhombus Grid**:
on `rhombusGridGame R C` ($n = 3 R C$),
$19 n \le 36 \cdot \mathrm{SC}_2(\mathcal{G}_\lozenge, 2) + 213 (R + C)$. -/
theorem thm_rhom_pairing_s2_planar (R C : ℕ) :
    19 * (rhombusGridGame R C).numWinningSets ≤
      36 * (rhombusGridGame R C).pairingScore 2 + 213 * (R + C) := by
  rw [rhombusGridGame_numWinningSets]
  let c := (57 * (R * C) - 213 * (R + C) + 35) / 36
  have hc : c ≤ (rhombusGridGame R C).pairingScore 2 := by
    refine (rhombusGridGame R C).le_pairingScore_of_pairing 2 (rhomS2Pairing R C) fun M _ hM ↦ ?_
    obtain ⟨G₁, h1W, h1G, h1C⟩ := planar_dir1_good_lb R C hM
    obtain ⟨G₂, h2W, h2G, h2C⟩ := planar_dir2_good_lb R C hM
    obtain ⟨G₃, h3W, h3G, h3C⟩ := planar_dir3_good_lb R C hM
    have hSub1 : G₁ ⊆ (rhombusGridGame R C).goodWinningSets 2 M := fun e he ↦ by
      have hg := h1G e he; obtain ⟨x, y, hx0, hxR, hy0, hyC, rfl⟩ := h1W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨rhombusDir1_mem_winningSets hx0 hxR hy0 hyC, hg⟩
    have hSub2 : G₂ ⊆ (rhombusGridGame R C).goodWinningSets 2 M := fun e he ↦ by
      have hg := h2G e he; obtain ⟨x, y, hx0, hxR, hy0, hyC, rfl⟩ := h2W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨rhombusDir2_mem_winningSets hx0 hxR hy0 hyC, hg⟩
    have hSub3 : G₃ ⊆ (rhombusGridGame R C).goodWinningSets 2 M := fun e he ↦ by
      have hg := h3G e he; obtain ⟨x, y, hx0, hxR, hy0, hyC, rfl⟩ := h3W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨rhombusDir3_mem_winningSets hx0 hxR hy0 hyC, hg⟩
    have hD12 : Disjoint G₁ G₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1W e h1
      obtain ⟨_, _, _, _, _, _, hEq⟩ := h2W _ h2
      exact rhombusDir1_ne_rhombusDir2 _ _ _ _ hEq
    have hD13 : Disjoint G₁ G₃ := by
      rw [Finset.disjoint_left]; intro e h1 h3
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1W e h1
      obtain ⟨_, _, _, _, _, _, hEq⟩ := h3W _ h3
      exact rhombusDir1_ne_rhombusDir3 _ _ _ _ hEq
    have hD23 : Disjoint G₂ G₃ := by
      rw [Finset.disjoint_left]; intro e h2 h3
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h2W e h2
      obtain ⟨_, _, _, _, _, _, hEq⟩ := h3W _ h3
      exact rhombusDir2_ne_rhombusDir3 _ _ _ _ hEq
    have hTot := card_add_add_le_of_disjoint hSub1 hSub2 hSub3 hD12 hD13 hD23
    rw [← PositionalGame.terminalScore_def] at hTot
    have hB1 : 2 * (R * C) ≤ 3 * G₁.card + 10 * C := by
      have hMul : R * C ≤ (6 * (R / 6) + 5) * C := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.mul_assoc] at hMul; omega
    have hB2 : R * C ≤ 2 * G₂.card + 3 * C := by
      have hMul : R * C ≤ (4 * (R / 4) + 3) * C := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.mul_assoc] at hMul; omega
    have h57 : 57 * (R * C) ≤ 36 * (rhombusGridGame R C).terminalScore 2 M + 213 * (R + C) := by
      omega
    omega
  omega

/-- Corollary of **Theorem 12** for Maker's optimal score on `rhombusGridGame R C`:
$19 n \le 36 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 2) + 213 (R + C)$. -/
theorem thm_rhom_s2_planar (R C : ℕ) :
    19 * (rhombusGridGame R C).numWinningSets ≤
      36 * (rhombusGridGame R C).score 2 + 213 * (R + C) :=
  (thm_rhom_pairing_s2_planar R C).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 36 ((rhombusGridGame R C).obs_two_pairingScore_le 2)) _)

/-- **Dual $s = 3$ Upper Bound on the Finite Planar Rhombus Grid (line 709)**:
by Observation 1 duality ($k = 4$) and Theorem 12,
$36 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 3) \le 17 n + 213 (R + C)$. -/
theorem thm_rhom_s3_upper_planar (R C : ℕ) :
    36 * (rhombusGridGame R C).score 3 ≤
      17 * (rhombusGridGame R C).numWinningSets + 213 * (R + C) :=
  mul_score_le_of_mul_le_pairingScore_add (rhombusGridGame_isUniform R C)
    (s := 3) (s' := 2) (by omega) rfl (by omega : 17 + 19 = 36)
    (thm_rhom_pairing_s2_planar R C)

/-- Asymptotic $o(n)$ form of **Theorem 12** and its $s = 3$ dual on finite planar rhombus grids:
for every $\varepsilon > 0$, $(19 / 36 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\lozenge, 2)$
and $\mathrm{SC}(\mathcal{G}_\lozenge, 3) \le (17 / 36 + \varepsilon) n$ for all sufficiently large
$R, C$. -/
theorem thm_rhom_s2_s3_planar_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (19 / 36 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).pairingScore 2 : ℝ) ∧
      ((rhombusGridGame R C).score 3 : ℝ) ≤
        (17 / 36 + ε) * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := planar_err_le 213 36 (by omega) hε
  refine ⟨N, fun R C hR hC ↦ ?_⟩
  have hErr := hN R C hR hC
  have hP : ((19 * (rhombusGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((36 * (rhombusGridGame R C).pairingScore 2 + 213 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_pairing_s2_planar R C)
  have hS : ((36 * (rhombusGridGame R C).score 3 : ℕ) : ℝ) ≤
      ((17 * (rhombusGridGame R C).numWinningSets + 213 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_s3_upper_planar R C)
  push_cast at hP hS hErr
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Toroidal Orientation Bounds and Theorem 12 (`(12 * A) × (4 * B)`) -/

private lemma torus_dir1_good_lb {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) :
    ∃ G₁ : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))),
      (∀ e ∈ G₁, ∃ x : ZMod (12 * A), ∃ y : ZMod (4 * B),
        e = torusRhom1 (12 * A) (4 * B) x y) ∧
      (∀ e ∈ G₁, 2 ≤ (e ∩ M).card) ∧ 32 * (A * B) ≤ G₁.card := by
  let f : ℕ × ℕ → Finset (Finset (ZMod (12 * A) × ZMod (4 * B))) := fun p ↦
    ((Finset.range 6).filter (fun d ↦ 2 ≤ (torusRhom1 (12 * A) (4 * B)
        ((6 * p.1 + d : ℕ) : ZMod (12 * A)) (p.2 : ZMod (4 * B)) ∩ M).card)).image
      (fun d ↦ torusRhom1 (12 * A) (4 * B)
        ((6 * p.1 + d : ℕ) : ZMod (12 * A)) (p.2 : ZMod (4 * B)))
  let Grid := Finset.range (2 * A) ×ˢ Finset.range (4 * B)
  refine ⟨Grid.biUnion f, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨_, _, heF⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp heF; exact ⟨_, _, rfl⟩
  · intro e he; obtain ⟨_, _, heF⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp heF; exact (Finset.mem_filter.mp hd).2
  · have hDisj : (Grid : Set (ℕ × ℕ)).PairwiseDisjoint f := by
      rintro ⟨t₁, y₁⟩ h1 ⟨t₂, y₂⟩ h2 hNe
      simp only [Grid, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
      dsimp only [f] at he1 he2
      obtain ⟨d₁, hd1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨d₂, hd2, hEq⟩ := Finset.mem_image.mp he2
      rw [Finset.mem_filter, Finset.mem_range] at hd1 hd2
      obtain ⟨hx, hy⟩ := (torusRhom1_inj (by omega) (by omega)).mp hEq
      have hx' := zmod_natCast_inj (by omega : 6 * t₂ + d₂ < 12 * A) (by omega) hx
      exact hNe (Prod.ext (by omega) (zmod_natCast_inj h2.2 h1.2 hy).symm)
    have hInjD : ∀ p ∈ Grid, Set.InjOn (fun d ↦ torusRhom1 (12 * A) (4 * B)
        ((6 * p.1 + d : ℕ) : ZMod (12 * A)) (p.2 : ZMod (4 * B))) (Finset.range 6) := by
      rintro ⟨t, y⟩ hp d₁ hd1 d₂ hd2 hEq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2
      have hx := ((torusRhom1_inj (by omega) (by omega)).mp hEq).1
      have hx' := zmod_natCast_inj (by omega : 6 * t + d₁ < 12 * A) (by omega) hx
      omega
    calc 32 * (A * B) = 4 * Grid.card := by
          simp [Grid, Finset.card_product, Finset.card_range]; ring
      _ = ∑ _ ∈ Grid, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Grid, (f p).card := Finset.sum_le_sum fun ⟨t, y⟩ hty ↦ by
          have hty' := hty; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hty'
          dsimp only [f]
          rw [Finset.card_image_of_injOn ((hInjD (t, y) hty).mono (Finset.filter_subset _ _))]
          have hHit : ∀ m : ℕ, m < 3 → ∀ z : ZMod (4 * B), z = y ∨ z = y + 1 →
              (((6 * t : ℕ) : ZMod (12 * A)) + ((2 * m : ℕ) : ZMod (12 * A)), z) ∈ M ∨
              (((6 * t : ℕ) : ZMod (12 * A)) + ((2 * m : ℕ) : ZMod (12 * A)) + 1, z) ∈ M := by
            intro m _ z _
            have h := torusS2_pair_hit hA hB hM ((3 * t + m : ℕ) : ZMod (12 * A)) z
            rw [show 2 * ((3 * t + m : ℕ) : ZMod (12 * A)) =
              ((6 * t : ℕ) : ZMod (12 * A)) + ((2 * m : ℕ) : ZMod (12 * A)) by
                push_cast; ring] at h
            exact h
          have hNe : ∀ a : ℕ, a = 2 ∨ a = 3 → ∀ b : ℕ, b = 4 ∨ b = 5 →
              ((6 * t : ℕ) : ZMod (12 * A)) + (a : ZMod (12 * A)) ≠
              ((6 * t : ℕ) : ZMod (12 * A)) + (b : ZMod (12 * A)) := fun a ha b hb ↦ by
            simpa using zmod_add_int_ne (N := 12 * A) (x := ((6 * t : ℕ) : ZMod (12 * A)))
              (a := a) (b := b)
              (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega)
              (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega)
          simpa only [Nat.cast_add] using
            dir1_sixBlock_good_of (torusRhom1 (12 * A) (4 * B)) (fun _ _ _ ↦ mem_torusRhom1)
              M ((6 * t : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B))
              (torus_y_ne_add_one hB _) hHit hNe
      _ = (Grid.biUnion f).card := (Finset.card_biUnion hDisj).symm

private lemma torus_dir2_good_lb {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) :
    ∃ G₂ : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))),
      (∀ e ∈ G₂, ∃ x : ZMod (12 * A), ∃ y : ZMod (4 * B),
        e = torusRhom2 (12 * A) (4 * B) x y) ∧
      (∀ e ∈ G₂, 2 ≤ (e ∩ M).card) ∧ 24 * (A * B) ≤ G₂.card := by
  let g : ℕ × ℕ × ℕ → Finset (ZMod (12 * A) × ZMod (4 * B)) := fun ⟨k, y, r⟩ ↦
    if 2 ≤ (torusRhom2 (12 * A) (4 * B)
        ((4 * k + r : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B)) ∩ M).card then
      torusRhom2 (12 * A) (4 * B) ((4 * k + r : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B))
    else torusRhom2 (12 * A) (4 * B) ((4 * k + r + 2 : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B))
  let I := Finset.range (3 * A) ×ˢ Finset.range (4 * B) ×ˢ Finset.range 2
  refine ⟨I.image g, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨⟨k, y, r⟩, _, rfl⟩ := Finset.mem_image.mp he
    dsimp only [g]; split_ifs <;> exact ⟨_, _, rfl⟩
  · intro e he
    obtain ⟨⟨k, y, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]
    split_ifs with h
    · exact h
    · have hyNe := torus_y_ne_add_one hB (y : ZMod (4 * B))
      have hOut : 2 ≤ (torusRhom2 (12 * A) (4 * B)
            ((4 * k + r : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B)) ∩ M).card ∨
          2 ≤ (torusRhom2 (12 * A) (4 * B)
            ((4 * k + r + 2 : ℕ) : ZMod (12 * A)) (y : ZMod (4 * B)) ∩ M).card := by
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · let X : ZMod (12 * A) := ((4 * k : ℕ) : ZMod (12 * A))
          let Y0 : ZMod (4 * B) := (y : ZMod (4 * B))
          have h1 := torusS2_pair_hit hA hB hM ((2 * k : ℕ) : ZMod (12 * A)) Y0
          rw [show 2 * ((2 * k : ℕ) : ZMod (12 * A)) = X by dsimp [X]; push_cast; ring] at h1
          have h2 := torusS2_pair_hit hA hB hM ((2 * k + 1 : ℕ) : ZMod (12 * A)) Y0
          rw [show 2 * ((2 * k + 1 : ℕ) : ZMod (12 * A)) = X + 2 by
            dsimp [X]; push_cast; ring] at h2
          have huv := torusS2_pair_hit hA hB hM ((2 * k + 1 : ℕ) : ZMod (12 * A)) (Y0 + 1)
          rw [show 2 * ((2 * k + 1 : ℕ) : ZMod (12 * A)) = X + 2 by
            dsimp [X]; push_cast; ring] at huv
          rw [show X + 2 + 1 = X + 3 by ring] at h2 huv
          have h0 := dir2_even_pair_good_of (torusRhom2 (12 * A) (4 * B))
            (fun _ _ _ ↦ mem_torusRhom2) M X Y0 hyNe h1 h2 huv
          simpa [X, Y0, show 4 * k + 0 = 4 * k by omega, Nat.cast_add] using h0
        · let X : ZMod (12 * A) := ((4 * k + 1 : ℕ) : ZMod (12 * A))
          let Y0 : ZMod (4 * B) := (y : ZMod (4 * B))
          have h1 := torusS2_pair_hit hA hB hM ((2 * k + 1 : ℕ) : ZMod (12 * A)) (Y0 + 1)
          rw [show 2 * ((2 * k + 1 : ℕ) : ZMod (12 * A)) = X + 1 by
            dsimp [X]; push_cast; ring] at h1
          have h2 := torusS2_pair_hit hA hB hM ((2 * k + 2 : ℕ) : ZMod (12 * A)) (Y0 + 1)
          rw [show 2 * ((2 * k + 2 : ℕ) : ZMod (12 * A)) = X + 3 by
            dsimp [X]; push_cast; ring] at h2
          have huv := torusS2_pair_hit hA hB hM ((2 * k + 1 : ℕ) : ZMod (12 * A)) Y0
          rw [show 2 * ((2 * k + 1 : ℕ) : ZMod (12 * A)) = X + 1 by
            dsimp [X]; push_cast; ring] at huv
          rw [show X + 1 + 1 = X + 2 by ring] at h1 huv
          rw [show X + 3 + 1 = X + 4 by ring] at h2
          have hOut1 := dir2_odd_pair_good_of (torusRhom2 (12 * A) (4 * B))
            (fun _ _ _ ↦ mem_torusRhom2) M X Y0 hyNe h1 h2 huv
          simpa [X, Y0, Nat.cast_add] using hOut1
      exact hOut.resolve_left h
  · have hInj : Set.InjOn g I := by
      rintro ⟨k₁, y₁, r₁⟩ h1 ⟨k₂, y₂, r₂⟩ h2 hEq
      simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only [g] at hEq
      split_ifs at hEq <;>
        (obtain ⟨hx, hy⟩ := (torusRhom2_inj (by omega) (by omega)).mp hEq
         have hx' := zmod_natCast_inj (by omega) (by omega) hx
         have hy' := zmod_natCast_inj h1.2.1 h2.2.1 hy
         simp only [Prod.mk.injEq]
         exact ⟨by omega, hy', by omega⟩)
    rw [Finset.card_image_of_injOn hInj]
    simp only [I, Finset.card_product, Finset.card_range]; exact le_of_eq (by ring)

private lemma torus_dir3_even_good_lb {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) :
    ∃ G₃e : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))),
      (∀ e ∈ G₃e, ∃ m : ℕ, ∃ y : ZMod (4 * B),
        e = torusRhom3 (12 * A) (4 * B) ((2 * m : ℕ) : ZMod (12 * A)) y) ∧
      (∀ e ∈ G₃e, 2 ≤ (e ∩ M).card) ∧ 12 * (A * B) ≤ G₃e.card := by
  let g : ℕ × ℕ × ℕ → Finset (ZMod (12 * A) × ZMod (4 * B)) := fun ⟨m, ℓ, r⟩ ↦
    if 2 ≤ (torusRhom3 (12 * A) (4 * B)
        ((2 * m : ℕ) : ZMod (12 * A)) ((4 * ℓ + r : ℕ) : ZMod (4 * B)) ∩ M).card then
      torusRhom3 (12 * A) (4 * B) ((2 * m : ℕ) : ZMod (12 * A)) ((4 * ℓ + r : ℕ) : ZMod (4 * B))
    else
      torusRhom3 (12 * A) (4 * B)
        ((2 * m : ℕ) : ZMod (12 * A)) ((4 * ℓ + r + 2 : ℕ) : ZMod (4 * B))
  let I := Finset.range (6 * A) ×ˢ Finset.range B ×ˢ Finset.range 2
  refine ⟨I.image g, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨⟨m, ℓ, r⟩, _, rfl⟩ := Finset.mem_image.mp he
    dsimp only [g]; split_ifs <;> exact ⟨m, _, rfl⟩
  · intro e he
    obtain ⟨⟨m, ℓ, r⟩, hI, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_product, Finset.mem_range] at hI; dsimp only [g]
    split_ifs with h
    · exact h
    · let X : ZMod (12 * A) := ((2 * m : ℕ) : ZMod (12 * A))
      let y : ZMod (4 * B) := ((4 * ℓ + r : ℕ) : ZMod (4 * B))
      have h12 : y + 1 ≠ y + 2 := by
        simpa using zmod_add_int_ne (N := 4 * B) (x := y) (a := 1) (b := 2) (by omega) (by omega)
      have h23 : y + 2 ≠ y + 3 := by
        simpa using zmod_add_int_ne (N := 4 * B) (x := y) (a := 2) (b := 3) (by omega) (by omega)
      have h1 := torusS2_pair_hit hA hB hM (m : ZMod (12 * A)) (y + 1)
      have h2 := torusS2_pair_hit hA hB hM (m : ZMod (12 * A)) (y + 3)
      have huv := (torusS2_pair_hit hA hB hM (m : ZMod (12 * A)) (y + 2)).symm
      rw [show 2 * (m : ZMod (12 * A)) = X by dsimp [X]; push_cast; rfl] at h1 h2 huv
      have hp := dir3_even_pair_good_of (torusRhom3 (12 * A) (4 * B))
        (fun _ _ _ ↦ mem_torusRhom3) M X y h12 h23 h1 h2 huv
      have hp' : 2 ≤ (torusRhom3 (12 * A) (4 * B)
            ((2 * m : ℕ) : ZMod (12 * A)) ((4 * ℓ + r : ℕ) : ZMod (4 * B)) ∩ M).card ∨
          2 ≤ (torusRhom3 (12 * A) (4 * B)
            ((2 * m : ℕ) : ZMod (12 * A)) ((4 * ℓ + r + 2 : ℕ) : ZMod (4 * B)) ∩ M).card := by
        simpa [X, y, Nat.cast_add] using hp
      exact hp'.resolve_left h
  · have hInj : Set.InjOn g I := by
      rintro ⟨m₁, ℓ₁, r₁⟩ h1 ⟨m₂, ℓ₂, r₂⟩ h2 hEq
      simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only [g] at hEq
      split_ifs at hEq <;>
        (obtain ⟨hx, hy⟩ := (torusRhom3_inj (by omega) (by omega)).mp hEq
         have hx' := zmod_natCast_inj (by omega : 2 * m₁ < 12 * A) (by omega) hx
         have hy' := zmod_natCast_inj (by omega) (by omega) hy
         simp only [Prod.mk.injEq]
         exact ⟨by omega, by omega, by omega⟩)
    rw [Finset.card_image_of_injOn hInj]
    simp only [I, Finset.card_product, Finset.card_range]; exact le_of_eq (by ring)

private lemma torus_dir3_odd_good_lb {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) :
    ∃ G₃o : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))),
      (∀ e ∈ G₃o, ∃ m : ℕ, ∃ y : ZMod (4 * B),
        e = torusRhom3 (12 * A) (4 * B) ((2 * m + 1 : ℕ) : ZMod (12 * A)) y) ∧
      (∀ e ∈ G₃o, 2 ≤ (e ∩ M).card) ∧ 8 * (A * B) ≤ G₃o.card := by
  let S_odd : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))) :=
    (Finset.range (6 * A) ×ˢ Finset.range (4 * B)).image (fun p ↦
      torusRhom3 (12 * A) (4 * B) ((2 * p.1 + 1 : ℕ) : ZMod (12 * A)) (p.2 : ZMod (4 * B)))
  let G₃o := S_odd.filter (fun e ↦ 2 ≤ (e ∩ M).card)
  refine ⟨G₃o, ?_, fun _ he ↦ (Finset.mem_filter.mp he).2, ?_⟩
  · intro e he
    obtain ⟨⟨m, y⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    exact ⟨m, (y : ZMod (4 * B)), rfl⟩
  · let Q : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))) :=
      (Finset.range (6 * A) ×ˢ Finset.range (4 * B)).image (fun p ↦
        ({(((2 * p.1 : ℕ) : ZMod (12 * A)), (p.2 : ZMod (4 * B))),
          (((2 * p.1 + 1 : ℕ) : ZMod (12 * A)), (p.2 : ZMod (4 * B)))} :
          Finset (ZMod (12 * A) × ZMod (4 * B))))
    have hSCard : S_odd.card = 24 * (A * B) := by
      rw [Finset.card_image_of_injOn (fun ⟨m₁, y₁⟩ h1 ⟨m₂, y₂⟩ h2 hEq ↦ by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
        obtain ⟨hx, hy⟩ := (torusRhom3_inj (by omega) (by omega)).mp hEq
        have hx' := zmod_natCast_inj (by omega : 2 * m₁ + 1 < 12 * A) (by omega) hx
        exact Prod.ext (by omega) (zmod_natCast_inj h1.2 h2.2 hy)),
        Finset.card_product, Finset.card_range, Finset.card_range]; ring
    have hQCard : Q.card = 24 * (A * B) := by
      rw [Finset.card_image_of_injOn (fun ⟨m₁, y₁⟩ h1 ⟨m₂, y₂⟩ h2 hEq ↦ by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
        have hMem := hEq ▸ Finset.mem_insert_self
          (((2 * m₁ : ℕ) : ZMod (12 * A)), (y₁ : ZMod (4 * B)))
          {(((2 * m₁ + 1 : ℕ) : ZMod (12 * A)), (y₁ : ZMod (4 * B)))}
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨hx, hy⟩ | ⟨hx, _⟩
        · have hx' := zmod_natCast_inj (by omega : 2 * m₁ < 12 * A) (by omega) hx
          exact Prod.ext (by omega) (zmod_natCast_inj h1.2 h2.2 hy)
        · exact absurd hx (torus_x_even_ne_odd m₁ m₂)),
        Finset.card_product, Finset.card_range, Finset.card_range]; ring
    have hQDisj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p q := by
      intro p hp q hq hpq
      obtain ⟨⟨m₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨m₂, y₂⟩, h2, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
      rw [Finset.disjoint_left]; intro ⟨vx, vy⟩ hv1 hv2; apply hpq
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv1 hv2
      rcases hv1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [show m₁ = m₂ by
          have := zmod_natCast_inj (by omega : 2 * m₁ < 12 * A) (by omega) hx; omega,
          zmod_natCast_inj h1.2 h2.2 hy]
      · exact absurd hx (torus_x_even_ne_odd m₁ m₂)
      · exact absurd hx.symm (torus_x_even_ne_odd m₂ m₁)
      · rw [show m₁ = m₂ by
          have := zmod_natCast_inj (by omega : 2 * m₁ + 1 < 12 * A) (by omega) hx; omega,
          zmod_natCast_inj h1.2 h2.2 hy]
    have hDeg : ∀ v ∈ Q.biUnion id, 2 ≤ (S_odd.filter (v ∈ ·)).card := by
      intro ⟨vx, vy⟩ _
      have : NeZero (12 * A) := ⟨by omega⟩
      have : NeZero (4 * B) := ⟨by omega⟩
      have hVxLt : vx.val < 12 * A := ZMod.val_lt vx
      have hMemS : ∀ a : ℕ, a < 6 * A → ∀ b : ℕ, b < 4 * B →
          torusRhom3 (12 * A) (4 * B) ((2 * a + 1 : ℕ) : ZMod (12 * A)) (b : ZMod (4 * B)) ∈
            S_odd := fun a ha b hb ↦ Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩
      by_cases hPar : vx.val % 2 = 0
      · let m := vx.val / 2
        let m' := if m = 0 then 6 * A - 1 else m - 1
        have hm'Lt : m' < 6 * A := by dsimp only [m']; split_ifs <;> omega
        have hXPlus : ((2 * m' + 1 : ℕ) : ZMod (12 * A)) + 1 = vx := by
          rw [show ((2 * m' + 1 : ℕ) : ZMod (12 * A)) + 1 =
            ((2 * m' + 2 : ℕ) : ZMod (12 * A)) by push_cast; ring]
          dsimp only [m']; split_ifs with hm0
          · rw [show 2 * (6 * A - 1) + 2 = 12 * A by omega, ZMod.natCast_self,
              ← ZMod.natCast_zmod_val vx, show vx.val = 0 by omega, Nat.cast_zero]
          · rw [show 2 * (m - 1) + 2 = vx.val by omega, ZMod.natCast_zmod_val]
        let y₁ := (vy - 1).val; let y₂ := (vy - 2).val
        let e₁ := torusRhom3 (12 * A) (4 * B)
          ((2 * m' + 1 : ℕ) : ZMod (12 * A)) (y₁ : ZMod (4 * B))
        let e₂ := torusRhom3 (12 * A) (4 * B)
          ((2 * m' + 1 : ℕ) : ZMod (12 * A)) (y₂ : ZMod (4 * B))
        have hy1 : (y₁ : ZMod (4 * B)) = vy - 1 := ZMod.natCast_zmod_val _
        have hy2 : (y₂ : ZMod (4 * B)) = vy - 2 := ZMod.natCast_zmod_val _
        have he12 : e₁ ≠ e₂ := fun hEq ↦ by
          have hy := ((torusRhom3_inj (by omega) (by omega)).mp hEq).2
          rw [hy1, hy2] at hy
          exact torus_y_ne_add_one hB (vy - 2) (by rw [show (vy - 2) + 1 = vy - 1 by ring, hy])
        rw [← Finset.card_pair he12]; refine Finset.card_le_card fun e he ↦ ?_
        rw [Finset.mem_filter]; rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hMemS m' hm'Lt y₁ (ZMod.val_lt _), by
            dsimp only [e₁]; rw [← hXPlus, hy1]
            exact mem_torusRhom3.mpr
              (Or.inr (Or.inr (Or.inl (Prod.ext rfl (sub_add_cancel vy 1).symm))))⟩
        · rw [Finset.mem_singleton.mp he']
          exact ⟨hMemS m' hm'Lt y₂ (ZMod.val_lt _), by
            dsimp only [e₂]; rw [← hXPlus, hy2]
            exact mem_torusRhom3.mpr (Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring)))))⟩
      · let m := vx.val / 2
        have hmLt : m < 6 * A := by omega
        have hXEq : ((2 * m + 1 : ℕ) : ZMod (12 * A)) = vx := by
          rw [show 2 * m + 1 = vx.val by omega, ZMod.natCast_zmod_val]
        let y₁ := vy.val; let y₂ := (vy - 1).val
        let e₁ := torusRhom3 (12 * A) (4 * B)
          ((2 * m + 1 : ℕ) : ZMod (12 * A)) (y₁ : ZMod (4 * B))
        let e₂ := torusRhom3 (12 * A) (4 * B)
          ((2 * m + 1 : ℕ) : ZMod (12 * A)) (y₂ : ZMod (4 * B))
        have hy1 : (y₁ : ZMod (4 * B)) = vy := ZMod.natCast_zmod_val _
        have hy2 : (y₂ : ZMod (4 * B)) = vy - 1 := ZMod.natCast_zmod_val _
        have he12 : e₁ ≠ e₂ := fun hEq ↦ by
          have hy := ((torusRhom3_inj (by omega) (by omega)).mp hEq).2
          rw [hy1, hy2] at hy
          exact torus_y_ne_add_one hB (vy - 1) (by rw [sub_add_cancel]; exact hy.symm)
        rw [← Finset.card_pair he12]; refine Finset.card_le_card fun e he ↦ ?_
        rw [Finset.mem_filter]; rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hMemS m hmLt y₁ (ZMod.val_lt _), by
            dsimp only [e₁]; rw [← hXEq, hy1]; exact mem_torusRhom3.mpr (Or.inl rfl)⟩
        · rw [Finset.mem_singleton.mp he']
          exact ⟨hMemS m hmLt y₂ (ZMod.val_lt _), by
            dsimp only [e₂]; rw [← hXEq, hy2]
            exact mem_torusRhom3.mpr (Or.inr (Or.inl (Prod.ext rfl (sub_add_cancel vy 1).symm)))⟩
    have hHit : ∀ q ∈ Q, (q ∩ M).Nonempty := by
      intro q hq; obtain ⟨⟨m, y⟩, _, rfl⟩ := Finset.mem_image.mp hq
      have hmCast : 2 * ((m : ZMod (12 * A))) = ((2 * m : ℕ) : ZMod (12 * A)) := by push_cast; rfl
      rcases torusS2_pair_hit hA hB hM (m : ZMod (12 * A)) (y : ZMod (4 * B)) with h | h
      · rw [hmCast] at h; exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩
      · rw [show 2 * (m : ZMod (12 * A)) + 1 = ((2 * m + 1 : ℕ) : ZMod (12 * A)) by
          push_cast; ring] at h
        exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩⟩
    have hDegSum := deg_mul_card_pairs_le_sum_card_inter S_odd Q M 2 hQDisj hDeg hHit
    have hUnifSum := sum_card_inter_le_of_uniform S_odd M (k := 4) (s := 2)
      (fun e he ↦ by obtain ⟨⟨m, y⟩, _, rfl⟩ := Finset.mem_image.mp he
                     exact card_torusRhom3 (by omega) (by omega) _ _) (by omega) (by omega)
    change ∑ e ∈ S_odd, (e ∩ M).card ≤ (2 - 1) * S_odd.card + (4 + 1 - 2) * G₃o.card at hUnifSum
    rw [hQCard] at hDegSum; rw [hSCard] at hUnifSum; omega

private lemma torus_dir3_good_lb {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {M : Finset (ZMod (12 * A) × ZMod (4 * B))}
    (hM : (torusS2Pairing A B hA).IsTransversal M) :
    ∃ G₃ : Finset (Finset (ZMod (12 * A) × ZMod (4 * B))),
      (∀ e ∈ G₃, ∃ x : ZMod (12 * A), ∃ y : ZMod (4 * B),
        e = torusRhom3 (12 * A) (4 * B) x y) ∧
      (∀ e ∈ G₃, 2 ≤ (e ∩ M).card) ∧ 20 * (A * B) ≤ G₃.card := by
  obtain ⟨G₃e, hEWin, hEGood, hECard⟩ := torus_dir3_even_good_lb hA hB hM
  obtain ⟨G₃o, hOWin, hOGood, hOCard⟩ := torus_dir3_odd_good_lb hA hB hM
  have hDisj : Disjoint G₃e G₃o := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨m₁, y₁, rfl⟩ := hEWin e he1
    obtain ⟨m₂, y₂, hEq⟩ := hOWin _ he2
    exact torus_x_even_ne_odd m₁ m₂ ((torusRhom3_inj (by omega) (by omega)).mp hEq).1
  refine ⟨G₃e ∪ G₃o, ?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_union.mp he with he | he
    · obtain ⟨_, _, rfl⟩ := hEWin e he; exact ⟨_, _, rfl⟩
    · obtain ⟨_, _, rfl⟩ := hOWin e he; exact ⟨_, _, rfl⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he <;> [exact hEGood e he; exact hOGood e he]
  · rw [Finset.card_union_of_disjoint hDisj]; omega

/-- **Theorem 12 on the Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (12 * A) (4 * B)` ($A, B \ge 1$) of $n = 144 A B$ rhombi,
$19 n \le 36 \cdot \mathrm{SC}_2(\mathcal{G}, 2)$, $19 n \le 36 \cdot \mathrm{SC}(\mathcal{G}, 2)$,
and $(19 : \mathbb{R}) n / 36 \le \mathrm{SC}_2(\mathcal{G}, 2)$ with zero boundary error. -/
theorem thm_rhom_pairing_s2_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    19 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets ≤
      36 * (toroidalRhombusGridGame (12 * A) (4 * B)).pairingScore 2 ∧
    19 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets ≤
      36 * (toroidalRhombusGridGame (12 * A) (4 * B)).score 2 ∧
    19 * ((toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets : ℝ) / 36 ≤
      ((toroidalRhombusGridGame (12 * A) (4 * B)).pairingScore 2 : ℝ) := by
  have hR3 : 3 ≤ 12 * A := by omega
  have hC3 : 3 ≤ 4 * B := by omega
  have hNum : (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets = 144 * (A * B) := by
    rw [toroidalRhombusGridGame_numWinningSets hR3 hC3]; ring
  have hLow : 76 * (A * B) ≤ (toroidalRhombusGridGame (12 * A) (4 * B)).pairingScore 2 := by
    refine (toroidalRhombusGridGame (12 * A) (4 * B)).le_pairingScore_of_pairing 2
      (torusS2Pairing A B hA) fun M _ hM ↦ ?_
    obtain ⟨G₁, h1W, h1G, h1C⟩ := torus_dir1_good_lb hA hB hM
    obtain ⟨G₂, h2W, h2G, h2C⟩ := torus_dir2_good_lb hA hB hM
    obtain ⟨G₃, h3W, h3G, h3C⟩ := torus_dir3_good_lb hA hB hM
    have hSub1 : G₁ ⊆ (toroidalRhombusGridGame (12 * A) (4 * B)).goodWinningSets 2 M := by
      intro e he; have hg := h1G e he; obtain ⟨x, y, rfl⟩ := h1W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusRhom1_mem_winningSets (by omega) (by omega) x y, hg⟩
    have hSub2 : G₂ ⊆ (toroidalRhombusGridGame (12 * A) (4 * B)).goodWinningSets 2 M := by
      intro e he; have hg := h2G e he; obtain ⟨x, y, rfl⟩ := h2W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusRhom2_mem_winningSets (by omega) (by omega) x y, hg⟩
    have hSub3 : G₃ ⊆ (toroidalRhombusGridGame (12 * A) (4 * B)).goodWinningSets 2 M := by
      intro e he; have hg := h3G e he; obtain ⟨x, y, rfl⟩ := h3W e he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusRhom3_mem_winningSets (by omega) (by omega) x y, hg⟩
    have hD12 : Disjoint G₁ G₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, _, rfl⟩ := h1W e h1; obtain ⟨_, _, hEq⟩ := h2W _ h2
      exact torusRhom1_ne_torusRhom2 hR3 _ _ _ _ hEq
    have hD13 : Disjoint G₁ G₃ := by
      rw [Finset.disjoint_left]; intro e h1 h3
      obtain ⟨_, _, rfl⟩ := h1W e h1; obtain ⟨_, _, hEq⟩ := h3W _ h3
      exact torusRhom1_ne_torusRhom3 hC3 _ _ _ _ hEq
    have hD23 : Disjoint G₂ G₃ := by
      rw [Finset.disjoint_left]; intro e h2 h3
      obtain ⟨_, _, rfl⟩ := h2W e h2; obtain ⟨_, _, hEq⟩ := h3W _ h3
      exact torusRhom2_ne_torusRhom3 hR3 _ _ _ _ hEq
    have hTot := card_add_add_le_of_disjoint hSub1 hSub2 hSub3 hD12 hD13 hD23
    rw [← PositionalGame.terminalScore_def] at hTot; omega
  have hP : 19 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets ≤
      36 * (toroidalRhombusGridGame (12 * A) (4 * B)).pairingScore 2 := by omega
  have hS := hP.trans (Nat.mul_le_mul_left 36
    ((toroidalRhombusGridGame (12 * A) (4 * B)).obs_two_pairingScore_le 2))
  have hCast : ((19 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets : ℕ) : ℝ) ≤
      ((36 * (toroidalRhombusGridGame (12 * A) (4 * B)).pairingScore 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hP
  push_cast at hCast; exact ⟨hP, hS, by linarith⟩

/-- **Dual $s = 3$ Upper Bound on the Toroidal Rhombus Grid (line 709)**:
on `toroidalRhombusGridGame (12 * A) (4 * B)` ($A, B \ge 1$), by Observation 1 duality ($k = 4$)
and Theorem 12, $36 \cdot \mathrm{SC}(\mathcal{G}, 3) \le 17 n$ and
$\mathrm{SC}(\mathcal{G}, 3) \le (17 : \mathbb{R}) n / 36$. -/
theorem thm_rhom_s3_upper_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    36 * (toroidalRhombusGridGame (12 * A) (4 * B)).score 3 ≤
      17 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets ∧
    ((toroidalRhombusGridGame (12 * A) (4 * B)).score 3 : ℝ) ≤
      17 * ((toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets : ℝ) / 36 := by
  have hP : 36 * (toroidalRhombusGridGame (12 * A) (4 * B)).score 3 ≤
      17 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets :=
    mul_score_le_of_mul_le_pairingScore
      (toroidalRhombusGridGame_isUniform (by omega) (by omega))
      (s := 3) (s' := 2) (by omega) rfl (by omega : 17 + 19 = 36)
      (thm_rhom_pairing_s2_torus hA hB).1
  have hCast : ((36 * (toroidalRhombusGridGame (12 * A) (4 * B)).score 3 : ℕ) : ℝ) ≤
      ((17 * (toroidalRhombusGridGame (12 * A) (4 * B)).numWinningSets : ℕ) : ℝ) :=
    Nat.cast_le.mpr hP
  push_cast at hCast; exact ⟨hP, by linarith⟩

end Papers.arxiv_2603_05007
