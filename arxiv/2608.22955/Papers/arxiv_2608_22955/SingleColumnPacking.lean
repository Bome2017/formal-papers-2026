module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22955.Defs

import PaperLib.Combinatorics.BoardTiling.RectTiling
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_22955.StripPacking

/-!
# Single-Column Strip Packing and Canonical Multiset Recovery

This module defines the minimum part-size parameter $A_a$, the canonical rectangle multiset
`lowerBoundMultiset` assigned to a tuple of restricted partitions, multiset recovery injectivity,
and the single-column greedy strip packing construction used in Section 4 of `arXiv:2608.22955v1`
under standard Lean axioms.

## Main declarations

* `partA`, `partA_def`, `two_le_partA`: minimum part-size parameter $A_a$ equal to $2$ for $a = 0$
  and $a + 1$ for $1 \le a < m$.
* `mkCanon`, `lowerBoundMultiset`, `lowerBoundMultiset_def`, `lowerBoundMultiset_injective`:
  canonical rectangle multiset associated to a tuple of restricted partitions and injectivity of
  the assignment via width-filtered recovery.
* `packColumn`: single-column greedy packing of `(a + 1) × b` rectangles into $q_a$ height-$(a+1)$
  strips and decomposition of the unused remainder into $m$ unit-height strips.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`, Section 4 `\label{sec: proof}`
  and Figure 1 `\label{fig: columns}`): `partA`, `lowerBoundMultiset`,
  `lowerBoundMultiset_injective`, and `packColumn`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open Combinatorics.Grid

namespace Papers.arxiv_2608_22955

/-! ### Minimum Part-Size Parameter and Multiset Recovery -/

/-- Minimum admissible part size $A_a$ for index $a \in \{0, \dots, m - 1\}$, equal to $2$ when
$a = 0$ (corresponding to $1 \times b$ rectangles with $b \ge 2$) and $a + 1$ when $a \ge 1$
(corresponding to $(a + 1) \times b$ rectangles with $b \ge a + 1$). -/
def partA (m : ℕ) (a : Fin m) : ℕ :=
  if (a : ℕ) = 0 then 2 else (a : ℕ) + 1

/-- Definitional unfolding of `partA`. -/
theorem partA_def (m : ℕ) (a : Fin m) :
    partA m a = if (a : ℕ) = 0 then 2 else (a : ℕ) + 1 := by
  rw [partA]

/-- Every index `a : Fin m` has minimum part-size parameter `2 ≤ partA m a`. -/
theorem two_le_partA {m : ℕ} (a : Fin m) : 2 ≤ partA m a := by
  rw [partA_def]
  split_ifs <;> omega

/-- Canonical rectangle constructor for `0 < a ≤ b`, defaulting to `1 × 1` outside the domain. -/
def mkCanon (a b : ℕ) : CanonRect :=
  if h : 0 < a ∧ a ≤ b then ⟨a, b, h.1, h.2⟩ else ⟨1, 1, Nat.one_pos, le_rfl⟩

/-- Definitional unfolding of `mkCanon`. -/
theorem mkCanon_def (a b : ℕ) :
    mkCanon a b =
      if h : 0 < a ∧ a ≤ b then ⟨a, b, h.1, h.2⟩ else ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
  rw [mkCanon]

/-- Canonical width of `mkCanon a b` when `0 < a ≤ b`. -/
theorem mkCanon_width {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (mkCanon a b).width = a := by
  simp [mkCanon_def, ha, hab]

/-- Canonical height of `mkCanon a b` when `0 < a ≤ b`. -/
theorem mkCanon_height {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (mkCanon a b).height = b := by
  simp [mkCanon_def, ha, hab]

/-- Area of `mkCanon a b` when `0 < a ≤ b`. -/
theorem mkCanon_area {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (mkCanon a b).area = a * b := by
  simp [CanonRect.area_def, mkCanon_width ha hab, mkCanon_height ha hab]

/-- A horizontal tile of height `a` and width at least `a` has canonical form `mkCanon a width`. -/
theorem ofRectTile_eq_mkCanon {t : RectTile} {a : ℕ} (ht : t.height = a)
    (ha : a ≤ t.width) : CanonRect.ofRectTile t = mkCanon a t.width := by
  have ha_pos : 0 < a := ht ▸ t.height_pos
  ext
  · rw [CanonRect.ofRectTile_width, mkCanon_width ha_pos ha, ht, min_eq_right ha]
  · rw [CanonRect.ofRectTile_height, mkCanon_height ha_pos ha, ht, max_eq_left ha]

private lemma multiset_filter_sum {α ι : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Multiset.filter_add, ih]

/-- Multiset of canonical rectangles associated to a tuple `lam` of restricted partitions, formed
by mapping each part `b` of `lam a` to the canonical rectangle of width `1` (when `a = 0`) or
`a + 1` (when `a ≥ 1`) and height `b`, and padding the remaining area up to `m * n` with `1 × 1`
unit squares. -/
noncomputable def lowerBoundMultiset (m n : ℕ) (T : Fin m → ℕ)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    Multiset CanonRect :=
  (∑ a : Fin m,
    let w := if (a : ℕ) = 0 then 1 else (a : ℕ) + 1
    (lam a).1.2.parts.map fun b ↦
      if h : 0 < w ∧ w ≤ b then ⟨w, b, h.1, h.2⟩ else ⟨1, 1, Nat.one_pos, le_rfl⟩) +
    Multiset.replicate
      (m * n - ∑ a : Fin m, (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1) * (lam a).1.1)
      ⟨1, 1, Nat.one_pos, le_rfl⟩

/-- Definitional unfolding of `lowerBoundMultiset`. -/
theorem lowerBoundMultiset_def (m n : ℕ) (T : Fin m → ℕ)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    lowerBoundMultiset m n T lam =
      (∑ a : Fin m,
        let w := if (a : ℕ) = 0 then 1 else (a : ℕ) + 1
        (lam a).1.2.parts.map fun b ↦
          if h : 0 < w ∧ w ≤ b then ⟨w, b, h.1, h.2⟩ else ⟨1, 1, Nat.one_pos, le_rfl⟩) +
        Multiset.replicate
          (m * n - ∑ a : Fin m, (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1) * (lam a).1.1)
          ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
  rw [lowerBoundMultiset]

/-- Expression of `lowerBoundMultiset` using `mkCanon`. -/
theorem lowerBoundMultiset_eq_mkCanon (m n : ℕ) (T : Fin m → ℕ)
    (lam : ∀ a : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) (T a)}) :
    lowerBoundMultiset m n T lam =
      (∑ a : Fin m,
        (lam a).1.2.parts.map (mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1))) +
        Multiset.replicate
          (m * n - ∑ a : Fin m, (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1) * (lam a).1.1)
          ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
  rw [lowerBoundMultiset_def]
  congr 1

private lemma filter_replicate_eq_zero {α : Type*} (k : ℕ) (x : α) (p : α → Prop)
    [DecidablePred p] (hx : ¬ p x) : (Multiset.replicate k x).filter p = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  obtain ⟨hr1, hr2⟩ := Multiset.mem_filter.mp hr
  obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hr1
  exact hx hr2

private lemma filter_lowerBoundMultiset (m n : ℕ) (T : Fin m → ℕ) (a : Fin m)
    (p : CanonRect → Prop) [DecidablePred p]
    (lam : ∀ b : Fin m,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m b) (m ^ 2) (T b)})
    (hp_unit : ¬ p ⟨1, 1, Nat.one_pos, le_rfl⟩)
    (hp_ne : ∀ i ≠ a, ∀ b ∈ (lam i).1.2.parts,
      ¬ p (mkCanon (if (i : ℕ) = 0 then 1 else (i : ℕ) + 1) b))
    (hp_eq : ∀ b ∈ (lam a).1.2.parts,
      p (mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1) b)) :
    ((lowerBoundMultiset m n T lam).filter p).map CanonRect.height = (lam a).1.2.parts := by
  rw [lowerBoundMultiset_eq_mkCanon, Multiset.filter_add, multiset_filter_sum,
    filter_replicate_eq_zero _ _ p hp_unit, add_zero,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest : ∑ i ∈ Finset.univ.erase a,
      ((lam i).1.2.parts.map (mkCanon (if (i : ℕ) = 0 then 1 else (i : ℕ) + 1))).filter p = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    obtain ⟨hr1, hr2⟩ := Multiset.mem_filter.mp hr
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hr1
    exact hp_ne i (Finset.mem_erase.mp hi).1 b hb hr2
  rw [hrest, add_zero, Multiset.filter_eq_self.mpr ?_]
  · rw [Multiset.map_map]
    have hcongr : (lam a).1.2.parts.map
        (CanonRect.height ∘ mkCanon (if (a : ℕ) = 0 then 1 else (a : ℕ) + 1)) =
        (lam a).1.2.parts.map id := by
      refine Multiset.map_congr rfl fun b hb ↦ ?_
      have hb_ge := (mem_familyA_iff.mp (lam a).2).2 b hb
      rw [partA_def] at hb_ge
      by_cases ha0 : (a : ℕ) = 0
      · simp only [Function.comp_def, ha0, ↓reduceIte, id]
        exact mkCanon_height Nat.one_pos (by simp [ha0] at hb_ge; omega)
      · simp only [Function.comp_def, ha0, ↓reduceIte, id]
        exact mkCanon_height (by omega) (by simp [ha0] at hb_ge; omega)
    rw [hcongr, Multiset.map_id]
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hr
    exact hp_eq b hb

/-- Injectivity of `lowerBoundMultiset`: deleting `1 × 1` squares and filtering by canonical width
uniquely recovers every partition in the tuple `lam`. -/
theorem lowerBoundMultiset_injective (m n : ℕ) (T : Fin m → ℕ) :
    Function.Injective (lowerBoundMultiset m n T) := by
  intro lam₁ lam₂ heq
  funext a
  have hparts : (lam₁ a).1.2.parts = (lam₂ a).1.2.parts := by
    by_cases ha0 : (a : ℕ) = 0
    · let p : CanonRect → Prop := fun r ↦ r.width = 1 ∧ 2 ≤ r.height
      have hfilt := congrArg (fun P ↦ (P.filter p).map CanonRect.height) heq
      have h1 : ∀ lam : ∀ b : Fin m,
          {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m b) (m ^ 2) (T b)},
          ((lowerBoundMultiset m n T lam).filter p).map CanonRect.height =
            (lam a).1.2.parts := fun lam ↦ by
        refine filter_lowerBoundMultiset m n T a p lam (by dsimp [p]; omega) ?_ ?_
        · intro i hne b hb
          have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext (h.trans ha0.symm))
          have hb_ge := (mem_familyA_iff.mp (lam i).2).2 b hb
          rw [partA_def] at hb_ge
          simp only [hi0, ↓reduceIte] at hb_ge
          simp only [hi0, ↓reduceIte, p]
          rw [mkCanon_width (by omega) hb_ge.1]
          omega
        · intro b hb
          have hb_ge := (mem_familyA_iff.mp (lam a).2).2 b hb
          rw [partA_def] at hb_ge
          simp only [ha0, ↓reduceIte] at hb_ge
          simp only [ha0, ↓reduceIte, p]
          exact ⟨mkCanon_width Nat.one_pos (by omega),
            by rw [mkCanon_height Nat.one_pos (by omega)]; exact hb_ge.1⟩
      rw [h1 lam₁, h1 lam₂] at hfilt
      exact hfilt
    · let p : CanonRect → Prop := fun r ↦ r.width = (a : ℕ) + 1
      have hfilt := congrArg (fun P ↦ (P.filter p).map CanonRect.height) heq
      have h1 : ∀ lam : ∀ b : Fin m,
          {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m b) (m ^ 2) (T b)},
          ((lowerBoundMultiset m n T lam).filter p).map CanonRect.height =
            (lam a).1.2.parts := fun lam ↦ by
        refine filter_lowerBoundMultiset m n T a p lam (by dsimp [p]; omega) ?_ ?_
        · intro i hne b hb
          have hb_ge := (mem_familyA_iff.mp (lam i).2).2 b hb
          rw [partA_def] at hb_ge
          by_cases hi0 : (i : ℕ) = 0
          · simp only [hi0, ↓reduceIte] at hb_ge
            simp only [hi0, ↓reduceIte, p]
            rw [mkCanon_width Nat.one_pos (by omega)]
            omega
          · simp only [hi0, ↓reduceIte] at hb_ge
            simp only [hi0, ↓reduceIte, p]
            rw [mkCanon_width (by omega) hb_ge.1]
            intro hval
            exact hne (Fin.ext (by omega))
        · intro b hb
          have hb_ge := (mem_familyA_iff.mp (lam a).2).2 b hb
          rw [partA_def] at hb_ge
          simp only [ha0, ↓reduceIte] at hb_ge
          simp only [ha0, ↓reduceIte, p]
          exact mkCanon_width (by omega) hb_ge.1
      rw [h1 lam₁, h1 lam₂] at hfilt
      exact hfilt
  have hsum : (lam₁ a).1.1 = (lam₂ a).1.1 := by
    rw [← (lam₁ a).1.2.parts_sum, ← (lam₂ a).1.2.parts_sum, hparts]
  apply Subtype.ext
  rcases h1 : (lam₁ a).1 with ⟨t₁, p₁⟩
  rcases h2 : (lam₂ a).1 with ⟨t₂, p₂⟩
  rw [h1, h2] at hsum hparts
  dsimp at hsum hparts
  subst hsum
  congr 1
  exact Nat.Partition.ext hparts

/-! ### Single-Column Strip Packing -/

private def colStrips (x₀ : ℤ) (q h : ℕ) (j : Fin q) : ℤ × ℤ :=
  (x₀, ((j.1 * h : ℕ) : ℤ))

private def colUnusedSlices (x₀ : ℤ) (c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (used : Fin q → ℕ) : List ((ℤ × ℤ) × ℕ) :=
  (List.finRange (q * h)).map fun k ↦
    let j : Fin q := ⟨k.1 / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr k.2⟩
    ((x₀ + (used j : ℤ), (k.1 : ℤ)), c_a - used j)

private def colTopStrips (x₀ : ℤ) (m c_a q h : ℕ) : List ((ℤ × ℤ) × ℕ) :=
  (List.finRange (m - q * h)).map fun y ↦ ((x₀, ((q * h + y.1 : ℕ) : ℤ)), c_a)

private def colRemStrips (x₀ : ℤ) (m c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (used : Fin q → ℕ) : List ((ℤ × ℤ) × ℕ) :=
  colUnusedSlices x₀ c_a q h hh_pos used ++ colTopStrips x₀ m c_a q h

private lemma colStrips_disjoint (x₀ : ℤ) (c q h : ℕ) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) :
    Disjoint (rectCells (colStrips x₀ q h j₁) c h)
      (rectCells (colStrips x₀ q h j₂) c h) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_rectCells] at hp₁ hp₂
  dsimp [colStrips] at hp₁ hp₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
  · have hnat : j₁.1 * h + h ≤ j₂.1 * h := by
      calc j₁.1 * h + h = (j₁.1 + 1) * h := by rw [Nat.add_mul, one_mul]
        _ ≤ j₂.1 * h := Nat.mul_le_mul_right h hlt
    have hint : ((j₁.1 * h : ℕ) : ℤ) + (h : ℤ) ≤ ((j₂.1 * h : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith [hp₁.2.2.2, hp₂.2.2.1]
  · have hnat : j₂.1 * h + h ≤ j₁.1 * h := by
      calc j₂.1 * h + h = (j₂.1 + 1) * h := by rw [Nat.add_mul, one_mul]
        _ ≤ j₁.1 * h := Nat.mul_le_mul_right h hlt
    have hint : ((j₂.1 * h : ℕ) : ℤ) + (h : ℤ) ≤ ((j₁.1 * h : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith [hp₂.2.2.2, hp₁.2.2.1]

private lemma packColumn_rem_sub {m : ℕ} (x₀ : ℤ) (c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (hqh_le : q * h ≤ m) (used : Fin q → ℕ) (hused_le : ∀ j, used j ≤ c_a)
    {s : (ℤ × ℤ) × ℕ} (hs : s ∈ colRemStrips x₀ m c_a q h hh_pos used) :
    rectCells s.1 s.2 1 ⊆ rectCells (x₀, 0) c_a m := by
  intro p hp
  rw [mem_rectCells] at hp ⊢
  rw [colRemStrips] at hs
  rcases List.mem_append.mp hs with hs₁ | hs₂
  · rw [colUnusedSlices] at hs₁
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs₁
    dsimp at hp ⊢
    let j : Fin q := ⟨k.1 / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr k.2⟩
    have hused_nn : (0 : ℤ) ≤ (used j : ℤ) := Int.natCast_nonneg _
    have hdiff_z : (used j : ℤ) + ((c_a - used j : ℕ) : ℤ) = (c_a : ℤ) := by
      exact_mod_cast Nat.add_sub_cancel' (hused_le j)
    have hk_nn : (0 : ℤ) ≤ (k.1 : ℤ) := Int.natCast_nonneg _
    have hk_lt : (k.1 : ℤ) + (1 : ℕ) ≤ 0 + (m : ℤ) := by
      rw [zero_add]
      exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le k.2 hqh_le)
    exact ⟨by linarith [hp.1], by linarith [hp.2.1],
      hk_nn.trans hp.2.2.1, hp.2.2.2.trans_le hk_lt⟩
  · rw [colTopStrips] at hs₂
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
    dsimp at hp ⊢
    have hy_nn : (0 : ℤ) ≤ ((q * h + y.1 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hy_lt : ((q * h + y.1 : ℕ) : ℤ) + (1 : ℕ) ≤ 0 + (m : ℤ) := by
      rw [zero_add]
      exact_mod_cast (by have hy := y.2; omega : q * h + y.1 + 1 ≤ m)
    exact ⟨hp.1, hp.2.1, hy_nn.trans hp.2.2.1, hp.2.2.2.trans_le hy_lt⟩

private lemma packColumn_rem_pairwise (x₀ : ℤ) (m c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (used : Fin q → ℕ) :
    (colRemStrips x₀ m c_a q h hh_pos used).Pairwise (fun s₁ s₂ ↦ s₁.1.2 < s₂.1.2) := by
  rw [colRemStrips]
  have hp1 : (colUnusedSlices x₀ c_a q h hh_pos used).Pairwise
      (fun s₁ s₂ ↦ s₁.1.2 < s₂.1.2) := by
    rw [colUnusedSlices, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact_mod_cast hij
  have hp2 : (colTopStrips x₀ m c_a q h).Pairwise
      (fun s₁ s₂ ↦ s₁.1.2 < s₂.1.2) := by
    rw [colTopStrips, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact_mod_cast Nat.add_lt_add_left hij _
  refine List.pairwise_append.mpr ⟨hp1, hp2, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [colUnusedSlices] at hs₁
  rw [colTopStrips] at hs₂
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs₁
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
  dsimp
  exact_mod_cast Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)

private lemma packColumn_rem_disjoint (x₀ : ℤ) (m c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (used : Fin q → ℕ) {M : ℕ} (tiles : Fin M → RectTile) (anchors : Fin M → ℤ × ℤ)
    (stripOf : Fin M → Fin q)
    (hsub_s : ∀ i, (tiles i).cellsAt (anchors i) ⊆
      rectCells (colStrips x₀ q h (stripOf i)) (used (stripOf i)) h)
    (hdisj_tu : ∀ i j, Disjoint ((tiles i).cellsAt (anchors i))
      (rectCells ((colStrips x₀ q h j).1 + used j, (colStrips x₀ q h j).2) (c_a - used j) h)) :
    ∀ i, ∀ s ∈ colRemStrips x₀ m c_a q h hh_pos used,
      Disjoint ((tiles i).cellsAt (anchors i)) (rectCells s.1 s.2 1) := by
  intro i s hs
  rw [colRemStrips] at hs
  rcases List.mem_append.mp hs with hs₁ | hs₂
  · rw [colUnusedSlices] at hs₁
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs₁
    let j : Fin q := ⟨k.1 / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr k.2⟩
    have hdiv : j.1 * h + k.1 % h = k.1 := by
      simpa [j, mul_comm] using Nat.div_add_mod k.1 h
    have hmod : k.1 % h < h := Nat.mod_lt k.1 hh_pos
    have hk_ge : ((j.1 * h : ℕ) : ℤ) ≤ (k.1 : ℤ) := by
      exact_mod_cast (by omega : j.1 * h ≤ k.1)
    have hk_lt : (k.1 : ℤ) + ((1 : ℕ) : ℤ) ≤ ((j.1 * h : ℕ) : ℤ) + (h : ℤ) := by
      exact_mod_cast (by omega : k.1 + 1 ≤ j.1 * h + h)
    have hsub_u : rectCells ((x₀ + (used j : ℤ), (k.1 : ℤ))) (c_a - used j) 1 ⊆
        rectCells ((colStrips x₀ q h j).1 + used j, (colStrips x₀ q h j).2) (c_a - used j) h := by
      intro p hp
      rw [mem_rectCells] at hp ⊢
      dsimp [colStrips]
      exact ⟨hp.1, hp.2.1, hk_ge.trans hp.2.2.1, hp.2.2.2.trans_le hk_lt⟩
    exact (hdisj_tu i j).mono_right hsub_u
  · rw [colTopStrips] at hs₂
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hs₂
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hp1' := hsub_s i hp₁
    rw [mem_rectCells] at hp1' hp₂
    dsimp [colStrips] at hp1' hp₂
    have h2 : (stripOf i).1 * h + h ≤ q * h + y.1 := by
      have hlt : (stripOf i).1 + 1 ≤ q := (stripOf i).2
      calc (stripOf i).1 * h + h
          = ((stripOf i).1 + 1) * h := by rw [Nat.add_mul, one_mul]
        _ ≤ q * h := Nat.mul_le_mul_right h hlt
        _ ≤ q * h + y.1 := Nat.le_add_right _ _
    have h2z : (((stripOf i).1 * h : ℕ) : ℤ) + (h : ℤ) ≤ ((q * h + y.1 : ℕ) : ℤ) := by
      exact_mod_cast h2
    linarith [hp1'.2.2.2, hp₂.2.2.1]

private lemma packColumn_cover (x₀ : ℤ) (m c_a q h : ℕ) (hh_pos : 1 ≤ h)
    (used : Fin q → ℕ) (hused_le : ∀ j, used j ≤ c_a) {M : ℕ}
    (tiles : Fin M → RectTile) (anchors : Fin M → ℤ × ℤ)
    (hpart : (Finset.univ.biUnion fun j : Fin q ↦ rectCells (colStrips x₀ q h j) c_a h) =
      (Finset.univ.biUnion fun i : Fin M ↦ (tiles i).cellsAt (anchors i)) ∪
      (Finset.univ.biUnion fun j : Fin q ↦
        rectCells ((colStrips x₀ q h j).1 + used j, (colStrips x₀ q h j).2) (c_a - used j) h)) :
    ∀ p ∈ rectCells (x₀, 0) c_a m,
      (∃ i, p ∈ (tiles i).cellsAt (anchors i)) ∨
        (∃ s ∈ colRemStrips x₀ m c_a q h hh_pos used, p ∈ rectCells s.1 s.2 1) := by
  intro p hp
  rw [mem_rectCells] at hp
  dsimp at hp
  by_cases hp_lt : p.2 < ((q * h : ℕ) : ℤ)
  · let y := Int.toNat p.2
    have hy_eq : (y : ℤ) = p.2 := Int.toNat_of_nonneg (by linarith [hp.2.2.1])
    have hy_lt : y < q * h := by exact_mod_cast (hy_eq.symm ▸ hp_lt)
    let j : Fin q := ⟨y / h, (Nat.div_lt_iff_lt_mul hh_pos).mpr hy_lt⟩
    have hy_div : j.1 * h + y % h = y := by
      simpa [j, mul_comm] using Nat.div_add_mod y h
    have hy_mod : y % h < h := Nat.mod_lt y hh_pos
    have hy_ge_z : ((j.1 * h : ℕ) : ℤ) ≤ p.2 := by
      rw [← hy_eq]; exact_mod_cast (by omega : j.1 * h ≤ y)
    have hy_lt_z : p.2 < ((j.1 * h : ℕ) : ℤ) + (h : ℤ) := by
      rw [← hy_eq]; exact_mod_cast (by omega : y < j.1 * h + h)
    have hp_in : p ∈ Finset.univ.biUnion fun j' : Fin q ↦
        rectCells (colStrips x₀ q h j') c_a h := by
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [mem_rectCells]; dsimp [colStrips]
      exact ⟨hp.1, hp.2.1, hy_ge_z, hy_lt_z⟩
    rw [hpart, Finset.mem_union] at hp_in
    rcases hp_in with htile | hunused
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp htile
      exact Or.inl ⟨i, hi⟩
    · obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hunused
      rw [mem_rectCells] at hj'; dsimp [colStrips] at hj'
      have hj_eq : j' = j := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hnat : j'.1 * h + h ≤ j.1 * h := by
            calc j'.1 * h + h = (j'.1 + 1) * h := by rw [Nat.add_mul, one_mul]
              _ ≤ j.1 * h := Nat.mul_le_mul_right h hlt
          have hint : ((j'.1 * h : ℕ) : ℤ) + (h : ℤ) ≤ ((j.1 * h : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hint hy_ge_z
          linarith [hj'.2.2.2, hy_ge_z]
        · have hnat : j.1 * h + h ≤ j'.1 * h := by
            calc j.1 * h + h = (j.1 + 1) * h := by rw [Nat.add_mul, one_mul]
              _ ≤ j'.1 * h := Nat.mul_le_mul_right h hlt
          have hint : ((j.1 * h : ℕ) : ℤ) + (h : ℤ) ≤ ((j'.1 * h : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hint hy_lt_z
          linarith [hj'.2.2.1, hy_lt_z]
      subst hj_eq
      have hdiff_c : (used j : ℤ) + ((c_a - used j : ℕ) : ℤ) = (c_a : ℤ) := by
        exact_mod_cast Nat.add_sub_cancel' (hused_le j)
      refine Or.inr ⟨((x₀ + (used j : ℤ), (y : ℤ)), c_a - used j), ?_, ?_⟩
      · rw [colRemStrips, colUnusedSlices]
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨⟨y, hy_lt⟩, List.mem_finRange _, rfl⟩)
      · rw [mem_rectCells]; dsimp
        exact ⟨hj'.1, by linarith [hj'.2.1], by linarith [hy_eq], by linarith [hy_eq]⟩
  · have hp_ge : ((q * h : ℕ) : ℤ) ≤ p.2 := not_lt.mp hp_lt
    let y' := Int.toNat (p.2 - ((q * h : ℕ) : ℤ))
    have hy'_eq : (y' : ℤ) = p.2 - ((q * h : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hp_ge)
    have hy'_lt : y' < m - q * h := by
      have hp_lt_m : p.2 < (m : ℤ) := by linarith [hp.2.2.2]
      have hsum_z : (y' : ℤ) + ((q * h : ℕ) : ℤ) < (m : ℤ) := by linarith [hy'_eq, hp_lt_m]
      have hsum_n : y' + q * h < m := by exact_mod_cast hsum_z
      omega
    have hy'_p2 : ((q * h : ℕ) : ℤ) + (y' : ℤ) = p.2 := by linarith [hy'_eq]
    push_cast at hy'_p2
    refine Or.inr ⟨((x₀, ((q * h + y' : ℕ) : ℤ)), c_a), ?_, ?_⟩
    · rw [colRemStrips, colTopStrips]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨⟨y', hy'_lt⟩, List.mem_finRange _, rfl⟩)
    · rw [mem_rectCells]; dsimp
      exact ⟨hp.1, hp.2.1, by linarith [hy'_p2], by linarith [hy'_p2]⟩

/-- Single-column greedy strip packing: for `1 ≤ a < m`, packs the rectangles arising from
`lam_a ∈ familyA (partA m a) (m ^ 2) T_a` into `q_a = ⌊m / (a + 1)⌋` horizontal strips of height
`a + 1` inside `[x₀, x₀ + c_a) × [0, m)` and decomposes the uncovered remainder into `m` pairwise
disjoint unit-height strips ordered strictly by vertical coordinate. -/
theorem packColumn (m : ℕ) (a : Fin m) (ha : 1 ≤ (a : ℕ)) (x₀ : ℤ)
    (c_a T_a : ℕ)
    (hcap : sigmaParam (m ^ 2) T_a + (m / (a.1 + 1)) * nuParam (m ^ 2) T_a ≤
      (m / (a.1 + 1)) * c_a)
    (lam_a : {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA m a) (m ^ 2) T_a}) :
    ∃ (M : ℕ) (tiles : Fin M → RectTile) (anchors : Fin M → ℤ × ℤ)
      (remStrips : List ((ℤ × ℤ) × ℕ)),
      Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) =
        lam_a.1.2.parts.map (mkCanon (a.1 + 1)) ∧
      (∀ i, (tiles i).cellsAt (anchors i) ⊆ rectCells (x₀, 0) c_a m) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂))) ∧
      remStrips.length = m ∧
      (∀ s ∈ remStrips, rectCells s.1 s.2 1 ⊆ rectCells (x₀, 0) c_a m) ∧
      remStrips.Pairwise (fun s₁ s₂ ↦ s₁.1.2 < s₂.1.2) ∧
      (∀ i, ∀ s ∈ remStrips,
        Disjoint ((tiles i).cellsAt (anchors i)) (rectCells s.1 s.2 1)) ∧
      (∀ p ∈ rectCells (x₀, 0) c_a m,
        (∃ i, p ∈ (tiles i).cellsAt (anchors i)) ∨
          (∃ s ∈ remStrips, p ∈ rectCells s.1 s.2 1)) := by
  have hh_pos : 1 ≤ a.1 + 1 := by omega
  have hq_pos : 1 ≤ m / (a.1 + 1) := Nat.div_pos (by omega) hh_pos
  have hqh_le : m / (a.1 + 1) * (a.1 + 1) ≤ m := Nat.div_mul_le_self m (a.1 + 1)
  have hcap' : (m / (a.1 + 1)) * nuParam (m ^ 2) T_a ≤ (m / (a.1 + 1)) * c_a := by omega
  have hnu_le_c : nuParam (m ^ 2) T_a ≤ c_a := Nat.le_of_mul_le_mul_left hcap' hq_pos
  have hmem := mem_familyA_iff.mp lam_a.2
  have hpartA_eq : partA m a = a.1 + 1 := by
    rw [partA_def]
    exact ite_eq_right_iff.mpr fun hz ↦ absurd hz (by omega)
  have hws : ∀ w ∈ lam_a.1.2.parts, 1 ≤ w ∧ w ≤ nuParam (m ^ 2) T_a := fun w hw ↦ by
    have := hmem.2 w hw
    rw [hpartA_eq] at this
    exact ⟨by omega, this.2⟩
  have hdisj_strips : ∀ j₁ j₂ : Fin (m / (a.1 + 1)), j₁ ≠ j₂ →
      Disjoint (rectCells (colStrips x₀ (m / (a.1 + 1)) (a.1 + 1) j₁) c_a (a.1 + 1))
        (rectCells (colStrips x₀ (m / (a.1 + 1)) (a.1 + 1) j₂) c_a (a.1 + 1)) :=
    fun j₁ j₂ hj ↦ colStrips_disjoint x₀ c_a (m / (a.1 + 1)) (a.1 + 1) hj
  have hsum_ws : lam_a.1.2.parts.sum + (m / (a.1 + 1)) * nuParam (m ^ 2) T_a ≤
      ∑ _ : Fin (m / (a.1 + 1)), c_a := by
    rw [lam_a.1.2.parts_sum]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact (Nat.add_le_add_right hmem.1 _).trans hcap
  obtain ⟨used, M, tiles, anchors, stripOf, hused_le, hws_eq, hh_eq, hsub_s, hdisj_t,
    _, hdisj_tu, _, hpart⟩ :=
    exists_greedy_strip_packing hq_pos hh_pos
      (colStrips x₀ (m / (a.1 + 1)) (a.1 + 1)) (fun _ ↦ c_a) (fun _ ↦ hnu_le_c)
      hdisj_strips lam_a.1.2.parts hws hsum_ws
  refine ⟨M, tiles, anchors, colRemStrips x₀ m c_a (m / (a.1 + 1)) (a.1 + 1) hh_pos used,
    ?_, ?_, hdisj_t, ?_, ?_, ?_, ?_, ?_⟩
  · have hlist : (List.ofFn fun i : Fin M ↦ CanonRect.ofRectTile (tiles i)) =
        (List.ofFn fun i : Fin M ↦ (tiles i).width).map (mkCanon (a.1 + 1)) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hiM : i < M := by simpa using hi₁
      simp only [List.getElem_ofFn, List.getElem_map]
      have hw_mem : (tiles ⟨i, hiM⟩).width ∈ lam_a.1.2.parts := by
        rw [← hws_eq]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨i, hiM⟩, rfl⟩)
      have hw_ge : a.1 + 1 ≤ (tiles ⟨i, hiM⟩).width := by
        have := (hmem.2 _ hw_mem).1; rwa [hpartA_eq] at this
      exact ofRectTile_eq_mkCanon (hh_eq ⟨i, hiM⟩) hw_ge
    change ((List.ofFn fun i : Fin M ↦ CanonRect.ofRectTile (tiles i) :
        List CanonRect) : Multiset CanonRect) = _
    rw [hlist, ← Multiset.map_coe, hws_eq]
  · intro i p hp
    have hp' := hsub_s i hp
    rw [mem_rectCells] at hp' ⊢
    dsimp [colStrips] at hp'
    have h1 := hused_le (stripOf i)
    have h2 : (stripOf i).1 * (a.1 + 1) + (a.1 + 1) ≤ m := by
      have hlt : (stripOf i).1 + 1 ≤ m / (a.1 + 1) := (stripOf i).2
      calc (stripOf i).1 * (a.1 + 1) + (a.1 + 1)
          = ((stripOf i).1 + 1) * (a.1 + 1) := by rw [Nat.add_mul, one_mul]
        _ ≤ m / (a.1 + 1) * (a.1 + 1) := Nat.mul_le_mul_right _ hlt
        _ ≤ m := hqh_le
    have h1z : (used (stripOf i) : ℤ) ≤ (c_a : ℤ) := by exact_mod_cast h1
    have h0z : (0 : ℤ) ≤ ((stripOf i).1 * (a.1 + 1) : ℕ) := Int.natCast_nonneg _
    have h2z : (((stripOf i).1 * (a.1 + 1) : ℕ) : ℤ) + ((a.1 + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast h2
    exact ⟨hp'.1, lt_of_lt_of_le hp'.2.1 (by linarith), h0z.trans hp'.2.2.1,
      lt_of_lt_of_le hp'.2.2.2 (by linarith)⟩
  · simp [colRemStrips, colUnusedSlices, colTopStrips, hqh_le]
  · intro s hs
    exact packColumn_rem_sub x₀ c_a (m / (a.1 + 1)) (a.1 + 1) hh_pos hqh_le used hused_le hs
  · exact packColumn_rem_pairwise x₀ m c_a (m / (a.1 + 1)) (a.1 + 1) hh_pos used
  · exact packColumn_rem_disjoint x₀ m c_a (m / (a.1 + 1)) (a.1 + 1) hh_pos used tiles anchors
      stripOf hsub_s hdisj_tu
  · exact packColumn_cover x₀ m c_a (m / (a.1 + 1)) (a.1 + 1) hh_pos used hused_le tiles anchors
      hpart

end Papers.arxiv_2608_22955
