module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.DisjPeeling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchy Separation for `ELDL` via `INT_{km}^{(k)}` (Section 5, Part 2)

This module proves the strict alternation-depth hierarchy for Exact Linear Decision Lists (`ELDL`):

* **Claim 49** (`blocky_col_intersection_sum_le`): column-disjointness bound for blocky families;
* **Lemma 48** (`layeredInt_uncovered_cell`): inductive bound on the fraction of covered rows and
  columns in a non-monochromatic layer-`r` cell of restricted `INT_{3mk}^{(k)}`;
* **Theorem 46** (`layeredInt_eldl_size_lower_bound_allTriggersTrue`,
  `layeredInt_eldl_size_lower_bound`): any `ELDL_{k, 1}` computing `INT_{3mk}^{(k)}` (`k ≥ 1`,
  `m ≥ 1`) satisfies `2 ^ (m / 2) / (2 * m + 1) ≤ (16 / 3) * 11 ^ k * L.size`
  (i.e. `2 ^ (Ω(n / k) - O(k))`).
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### Claim 49, Lemma 48, and Theorem 46 -/

section Theorem46

/-- **Claim 49**: For pairwise disjoint column sets `B : Fin t → Set Y` and any finite slice
`cl : Finset Y`, `∑ j : Fin t, (cl.filter (· ∈ B j)).card ≤ cl.card`. -/
theorem blocky_col_intersection_sum_le {Y : Type*} {t : ℕ}
    (B : Fin t → Set Y) (hdisjB : Pairwise fun i j => Disjoint (B i) (B j))
    (cl : Finset Y) [∀ j, DecidablePred (· ∈ B j)] :
    ∑ j : Fin t, (cl.filter fun y => y ∈ B j).card ≤ cl.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t))
      (fun j => cl.filter fun y => y ∈ B j) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact Set.disjoint_left.mp (hdisjB hij) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ cl)

/-- Glue a prefix `s : Fin r → BalVec m` and a suffix `u : Fin (k - r) → BalVec m` into a full
input `Fin k × Fin (3 * m) → Bool` (valid for `r ≤ k`). -/
@[expose] def glueBal {k m r : ℕ} (hr : r ≤ k)
    (s : Fin r → BalVec m) (u : Fin (k - r) → BalVec m) : Fin k × Fin (3 * m) → Bool :=
  fun p =>
    if h : p.1.1 < r then (s ⟨p.1.1, h⟩).1 p.2
    else (u ⟨p.1.1 - r, by omega⟩).1 p.2

private theorem glueBal_curry_lt {k m r : ℕ} (hr : r ≤ k)
    (s : Fin r → BalVec m) (u : Fin (k - r) → BalVec m) (i : Fin k) (hi : i.1 < r) :
    Function.curry (glueBal hr s u) i = (s ⟨i.1, hi⟩).1 := by
  funext b; simp [Function.curry, glueBal, hi]

private theorem glueBal_curry_ge {k m r : ℕ} (hr : r ≤ k)
    (s : Fin r → BalVec m) (u : Fin (k - r) → BalVec m) (i : Fin k) (hi : ¬ i.1 < r) :
    Function.curry (glueBal hr s u) i = (u ⟨i.1 - r, by omega⟩).1 := by
  funext b; simp [Function.curry, glueBal, hi]

/-- Split a suffix `u : Fin (k - r) → BalVec m` (with `r < k`) into its head `BalVec m` and
tail `Fin (k - (r + 1)) → BalVec m`. -/
private def consTail {k m r : ℕ} (hr : r < k)
    (x : BalVec m) (u : Fin (k - (r + 1)) → BalVec m) : Fin (k - r) → BalVec m :=
  fun j => if h : j.1 = 0 then x else u ⟨j.1 - 1, by omega⟩

private theorem consTail_equiv {k m r : ℕ} (hr : r < k) :
    Function.Bijective (fun p : BalVec m × (Fin (k - (r + 1)) → BalVec m) =>
      consTail hr p.1 p.2) := by
  constructor
  · intro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ heq
    have hx : x₁ = x₂ := by
      have := congrFun heq ⟨0, by omega⟩
      simpa [consTail] using this
    have hu : u₁ = u₂ := by
      funext j
      have := congrFun heq ⟨j.1 + 1, by omega⟩
      simpa [consTail] using this
    exact Prod.ext hx hu
  · intro v
    refine ⟨(v ⟨0, by omega⟩, fun j => v ⟨j.1 + 1, by omega⟩), ?_⟩
    funext j
    dsimp only [consTail]
    split_ifs with h0
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext (by dsimp only; omega)

private theorem glueBal_snoc {k m r : ℕ} (hr : r < k)
    (s : Fin r → BalVec m) (x : BalVec m) (u : Fin (k - (r + 1)) → BalVec m) :
    glueBal (Nat.le_of_lt hr) s (consTail hr x u) =
      glueBal hr (Fin.snoc s x) u := by
  funext ⟨i, b⟩
  dsimp only [glueBal]
  by_cases hlt : i.1 < r
  · have hlt1 : i.1 < r + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt1)]
    have hsn : Fin.snoc (α := fun _ => BalVec m) s x ⟨i.1, hlt1⟩ = s ⟨i.1, hlt⟩ :=
      Fin.snoc_castSucc (α := fun _ => BalVec m) x s ⟨i.1, hlt⟩
    rw [hsn]
  · by_cases heq : i.1 = r
    · have hlt1 : i.1 < r + 1 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true hlt1)]
      have hsub0 : i.1 - r = 0 := by omega
      have hct : consTail hr x u ⟨i.1 - r, by omega⟩ = x := by
        dsimp only [consTail]
        exact dite_eq_left_of_eq_true (eq_true hsub0)
      have hsn : Fin.snoc (α := fun _ => BalVec m) s x ⟨i.1, hlt1⟩ = x := by
        have hlast : (⟨i.1, hlt1⟩ : Fin (r + 1)) = Fin.last r := Fin.ext heq
        rw [hlast, Fin.snoc_last]
      rw [hct, hsn]
    · have hlt1 : ¬ i.1 < r + 1 := by omega
      have hne0 : i.1 - r ≠ 0 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt1)]
      have hct : consTail hr x u ⟨i.1 - r, by omega⟩ = u ⟨i.1 - (r + 1), by omega⟩ := by
        dsimp only [consTail]
        rw [dite_eq_right_of_eq_false (eq_false hne0)]
        exact congrArg u (Fin.ext (by dsimp only; omega))
      rw [hct]

private theorem entry_bad_sets {k m r : ℕ} (hr_lt : r < k)
    (s t : Fin r → BalVec m) (badR badC : Finset (Fin (k - r) → BalVec m))
    (R' C' : Finset (BalVec m)) (Ω : Finset (BalVec m × BalVec m))
    (hΩ_sub : Ω ⊆ R' ×ˢ C')
    (e : DecisionListEntry ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)))
    (hq_eltf : IsELTF₂ e.query) (hq_tr : e.trigger = true)
    (hfire_val : ∀ (x y : BalVec m) (u v : Fin (k - (r + 1)) → BalVec m),
      consTail hr_lt x u ∉ badR → consTail hr_lt y v ∉ badC →
      e.query (glueBal (Nat.le_of_lt hr_lt) s (consTail hr_lt x u),
        glueBal (Nat.le_of_lt hr_lt) t (consTail hr_lt y v)) = e.trigger →
      disjFn (x.1, y.1) = true) :
    ∃ (eBadR : BalVec m × BalVec m → Finset (Fin (k - (r + 1)) → BalVec m))
      (eBadC : BalVec m × BalVec m → Finset (Fin (k - (r + 1)) → BalVec m)),
      (∀ (p : BalVec m × BalVec m) (u v : Fin (k - (r + 1)) → BalVec m),
        p ∈ Ω → consTail hr_lt p.1 u ∉ badR → consTail hr_lt p.2 v ∉ badC →
        u ∉ eBadR p → v ∉ eBadC p →
        e.query (glueBal (Nat.le_of_lt hr_lt) s (consTail hr_lt p.1 u),
          glueBal (Nat.le_of_lt hr_lt) t (consTail hr_lt p.2 v)) ≠ e.trigger) ∧
      (∑ p ∈ Ω, ((eBadR p).card : ℝ)) ≤ (R'.card : ℝ) *
        ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (Fintype.card (Fin (k - (r + 1)) → BalVec m) : ℝ)) ∧
      (∑ p ∈ Ω, ((eBadC p).card : ℝ)) ≤ (C'.card : ℝ) *
        ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (Fintype.card (Fin (k - (r + 1)) → BalVec m) : ℝ)) := by
  classical
  let W : ℕ := Fintype.card (Fin (k - (r + 1)) → BalVec m)
  obtain ⟨tlen, A, B, ⟨hdisjA, hdisjB⟩, hiff⟩ := isBlockyMatrix_of_isELTF₂ hq_eltf
  let survA (j : Fin tlen) : Finset (BalVec m × (Fin (k - (r + 1)) → BalVec m)) :=
    Finset.univ.filter fun p => p.1 ∈ R' ∧ consTail hr_lt p.1 p.2 ∉ badR ∧
      glueBal (Nat.le_of_lt hr_lt) s (consTail hr_lt p.1 p.2) ∈ A j
  let survB (j : Fin tlen) : Finset (BalVec m × (Fin (k - (r + 1)) → BalVec m)) :=
    Finset.univ.filter fun q => q.1 ∈ C' ∧ consTail hr_lt q.1 q.2 ∉ badC ∧
      glueBal (Nat.le_of_lt hr_lt) t (consTail hr_lt q.1 q.2) ∈ B j
  let projA (j : Fin tlen) : Finset (BalVec m) := (survA j).image Prod.fst
  let projB (j : Fin tlen) : Finset (BalVec m) := (survB j).image Prod.fst
  have hproj_prod : ∀ j : Fin tlen, (projA j).card * (projB j).card ≤ 2 ^ (3 * m) := by
    intro j
    let A_bs : Finset (BitString (3 * m)) := (projA j).image Subtype.val
    let B_bs : Finset (BitString (3 * m)) := (projB j).image Subtype.val
    have hA_card : A_bs.card = (projA j).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hB_card : B_bs.card = (projB j).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hA_card, ← hB_card]
    apply disj_one_mono_rect_card_le
    intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨⟨x₁, u⟩, hxu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨y₁, v⟩, hyv, rfl⟩ := Finset.mem_image.mp hy
    have hxu' := (Finset.mem_filter.mp hxu).2
    have hyv' := (Finset.mem_filter.mp hyv).2
    have hfire : e.query (glueBal (Nat.le_of_lt hr_lt) s (consTail hr_lt x₁ u),
        glueBal (Nat.le_of_lt hr_lt) t (consTail hr_lt y₁ v)) = e.trigger := by
      rw [hq_tr, hiff]
      exact ⟨j, hxu'.2.2, hyv'.2.2⟩
    exact hfire_val x₁ y₁ u v hxu'.2.1 hyv'.2.1 hfire
  let isWide (j : Fin tlen) : Prop :=
    ((projA j).card : ℝ) ≤ (2 : ℝ) ^ ((3 * m : ℝ) / 2)
  have htall_bound : ∀ j : Fin tlen, ¬ isWide j →
      ((projB j).card : ℝ) ≤ (2 : ℝ) ^ ((3 * m : ℝ) / 2) := by
    intro j hnw
    have hgt : (2 : ℝ) ^ ((3 * m : ℝ) / 2) < ((projA j).card : ℝ) := not_le.mp hnw
    have hprodR : ((projA j).card : ℝ) * ((projB j).card : ℝ) ≤ (2 : ℝ) ^ (3 * m) := by
      exact_mod_cast hproj_prod j
    have hexp : (3 * (m : ℝ) / 2) + (3 * (m : ℝ) / 2) = ((3 * m : ℕ) : ℝ) := by push_cast; ring
    have hpow_sq : (2 : ℝ) ^ ((3 * m : ℝ) / 2) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) =
        (2 : ℝ) ^ (3 * m) := by
      rw [← Real.rpow_add (by norm_num), hexp, Real.rpow_natCast]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((3 * m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  let eBadC (p : BalVec m × BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    (Finset.univ.filter fun j : Fin tlen => isWide j ∧ p.1 ∈ projA j).biUnion fun j =>
      Finset.univ.filter fun v => (p.2, v) ∈ survB j
  let eBadR (p : BalVec m × BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    (Finset.univ.filter fun j : Fin tlen => ¬ isWide j ∧ p.2 ∈ projB j).biUnion fun j =>
      Finset.univ.filter fun u => (p.1, u) ∈ survA j
  refine ⟨eBadR, eBadC, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ u v hpΩ hu hv hu_not hv_not hfire
    obtain ⟨hxR', hyC'⟩ := Finset.mem_product.mp (hΩ_sub hpΩ)
    rw [hq_tr, hiff] at hfire
    obtain ⟨j, hAj, hBj⟩ := hfire
    have hsurvA : (x, u) ∈ survA j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR', hu, hAj⟩
    have hsurvB : (y, v) ∈ survB j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC', hv, hBj⟩
    by_cases hw : isWide j
    · apply hv_not
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw,
        Finset.mem_image.mpr ⟨(x, u), hsurvA, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurvB⟩⟩
    · apply hu_not
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw,
        Finset.mem_image.mpr ⟨(y, v), hsurvB, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurvA⟩⟩
  · have hslice_sum : ∀ x : BalVec m,
        ∑ j : Fin tlen,
          ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) ≤ (W : ℝ) := by
      intro x
      have hdisj_u : Set.PairwiseDisjoint (Finset.univ : Finset (Fin tlen))
          (fun j => Finset.univ.filter fun u : Fin (k - (r + 1)) → BalVec m =>
            (x, u) ∈ survA j) := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        have hA1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2.2.2
        have hA2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.2.2
        exact Set.disjoint_left.mp (hdisjA hne) hA1 hA2
      have hnat : ∑ j : Fin tlen, (Finset.univ.filter fun u => (x, u) ∈ survA j).card ≤ W := by
        rw [← Finset.card_biUnion hdisj_u]
        exact Finset.card_le_univ _
      exact_mod_cast hnat
    calc ∑ p ∈ Ω, ((eBadR p).card : ℝ)
        ≤ ∑ p ∈ R' ×ˢ C', ((eBadR p).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hΩ_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ x ∈ R', ∑ y ∈ C', ((eBadR (x, y)).card : ℝ) := Finset.sum_product ..
      _ ≤ ∑ x ∈ R', ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : ∀ y ∈ C', ((eBadR (x, y)).card : ℝ) ≤
              ∑ j : Fin tlen, if ¬ isWide j ∧ y ∈ projB j then
                ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) else 0 := by
            intro y _
            have hnat : (eBadR (x, y)).card ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin tlen => ¬ isWide j ∧ y ∈ projB j),
                  (Finset.univ.filter fun u => (x, u) ∈ survA j).card :=
              Finset.card_biUnion_le
            have hR : ((eBadR (x, y)).card : ℝ) ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin tlen => ¬ isWide j ∧ y ∈ projB j),
                  ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) := by
              exact_mod_cast hnat
            rwa [Finset.sum_filter] at hR
          calc ∑ y ∈ C', ((eBadR (x, y)).card : ℝ)
              ≤ ∑ y ∈ C', ∑ j : Fin tlen, if ¬ isWide j ∧ y ∈ projB j then
                  ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) else 0 :=
                Finset.sum_le_sum h1
            _ = ∑ j : Fin tlen, ∑ y ∈ C', if ¬ isWide j ∧ y ∈ projB j then
                  ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) else 0 :=
                Finset.sum_comm
            _ ≤ ∑ j : Fin tlen, (2 : ℝ) ^ ((3 * m : ℝ) / 2) *
                  ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hnw : ¬ isWide j
                · have hsub : (C'.filter fun y => ¬ isWide j ∧ y ∈ projB j) ⊆ projB j :=
                    fun y hy => (Finset.mem_filter.mp hy).2.2
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  have hc : ((C'.filter fun y => ¬ isWide j ∧ y ∈ projB j).card : ℝ) ≤
                      ((projB j).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                  exact mul_le_mul_of_nonneg_right (hc.trans (htall_bound j hnw))
                    (Nat.cast_nonneg _)
                · have h0 : ∀ y ∈ C', (if ¬ isWide j ∧ y ∈ projB j then
                      ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) else 0) = 0 :=
                    fun y _ => by split_ifs with h <;> first | exact absurd h.1 hnw | rfl
                  rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
                  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ ((3 * m : ℝ) / 2) *
                  ∑ j : Fin tlen, ((Finset.univ.filter fun u => (x, u) ∈ survA j).card : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ (2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ) :=
                mul_le_mul_of_nonneg_left (hslice_sum x) (Real.rpow_nonneg (by norm_num) _)
      _ = (R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by simp
  · have hslice_sum : ∀ y : BalVec m,
        ∑ j : Fin tlen,
          ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) ≤ (W : ℝ) := by
      intro y
      have hdisj_v : Set.PairwiseDisjoint (Finset.univ : Finset (Fin tlen))
          (fun j => Finset.univ.filter fun v : Fin (k - (r + 1)) → BalVec m =>
            (y, v) ∈ survB j) := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v h1 h2
        have hB1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2.2.2
        have hB2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.2.2
        exact Set.disjoint_left.mp (hdisjB hne) hB1 hB2
      have hnat : ∑ j : Fin tlen, (Finset.univ.filter fun v => (y, v) ∈ survB j).card ≤ W := by
        rw [← Finset.card_biUnion hdisj_v]
        exact Finset.card_le_univ _
      exact_mod_cast hnat
    calc ∑ p ∈ Ω, ((eBadC p).card : ℝ)
        ≤ ∑ p ∈ R' ×ˢ C', ((eBadC p).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hΩ_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ y ∈ C', ∑ x ∈ R', ((eBadC (x, y)).card : ℝ) := Finset.sum_product_right ..
      _ ≤ ∑ y ∈ C', ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : ∀ x ∈ R', ((eBadC (x, y)).card : ℝ) ≤
              ∑ j : Fin tlen, if isWide j ∧ x ∈ projA j then
                ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) else 0 := by
            intro x _
            have hnat : (eBadC (x, y)).card ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin tlen => isWide j ∧ x ∈ projA j),
                  (Finset.univ.filter fun v => (y, v) ∈ survB j).card :=
              Finset.card_biUnion_le
            have hR : ((eBadC (x, y)).card : ℝ) ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin tlen => isWide j ∧ x ∈ projA j),
                  ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) := by
              exact_mod_cast hnat
            rwa [Finset.sum_filter] at hR
          calc ∑ x ∈ R', ((eBadC (x, y)).card : ℝ)
              ≤ ∑ x ∈ R', ∑ j : Fin tlen, if isWide j ∧ x ∈ projA j then
                  ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) else 0 :=
                Finset.sum_le_sum h1
            _ = ∑ j : Fin tlen, ∑ x ∈ R', if isWide j ∧ x ∈ projA j then
                  ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) else 0 :=
                Finset.sum_comm
            _ ≤ ∑ j : Fin tlen, (2 : ℝ) ^ ((3 * m : ℝ) / 2) *
                  ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hw : isWide j
                · have hsub : (R'.filter fun x => isWide j ∧ x ∈ projA j) ⊆ projA j :=
                    fun x hx => (Finset.mem_filter.mp hx).2.2
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  have hc : ((R'.filter fun x => isWide j ∧ x ∈ projA j).card : ℝ) ≤
                      ((projA j).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                  exact mul_le_mul_of_nonneg_right (hc.trans hw) (Nat.cast_nonneg _)
                · have h0 : ∀ x ∈ R', (if isWide j ∧ x ∈ projA j then
                      ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) else 0) = 0 :=
                    fun x _ => by split_ifs with h <;> first | exact absurd h.1 hw | rfl
                  rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
                  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ ((3 * m : ℝ) / 2) *
                  ∑ j : Fin tlen, ((Finset.univ.filter fun v => (y, v) ∈ survB j).card : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ (2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ) :=
                mul_le_mul_of_nonneg_left (hslice_sum y) (Real.rpow_nonneg (by norm_num) _)
      _ = (C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by simp

private theorem layeredInt_uncovered_step {k m r : ℕ} (hm : 1 ≤ m)
    (hr : r + 1 ≤ k)
    (L : DecisionList ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)))
    (hELTF : L.UsesClass IsELTF₂) (hTr : L.AllTriggersTrue)
    (hcomp : L.Computes (layeredIntFlat k (3 * m)))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true)
    (s t : Fin r → BalVec m) (badR badC : Finset (Fin (k - r) → BalVec m))
    (hdisj_st : ∀ j : Fin r, disjFn ((s j).1, (t j).1) = true)
    (hbadR : (badR.card : ℝ) ≤ (if r = 0 then 0 else (11 : ℝ) ^ r *
      ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / ((2 * m).choose m : ℝ)))) *
      (Fintype.card (Fin (k - r) → BalVec m) : ℝ))
    (hbadC : (badC.card : ℝ) ≤ (if r = 0 then 0 else (11 : ℝ) ^ r *
      ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / ((2 * m).choose m : ℝ)))) *
      (Fintype.card (Fin (k - r) → BalVec m) : ℝ))
    (huncov : ∀ (j : Fin L.layers.length), j.1 < r →
      ∀ e ∈ (L.layers.get j).2,
        ∀ (u v : Fin (k - r) → BalVec m),
          u ∉ badR → v ∉ badC →
          e.query (glueBal (Nat.le_of_lt hr) s u, glueBal (Nat.le_of_lt hr) t v) ≠ e.trigger) :
    ∃ (s' t' : Fin (r + 1) → BalVec m)
      (badR' badC' : Finset (Fin (k - (r + 1)) → BalVec m)),
      (∀ j : Fin (r + 1), disjFn ((s' j).1, (t' j).1) = true) ∧
      (badR'.card : ℝ) ≤ (11 : ℝ) ^ (r + 1) *
        ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / ((2 * m).choose m : ℝ))) *
        (Fintype.card (Fin (k - (r + 1)) → BalVec m) : ℝ) ∧
      (badC'.card : ℝ) ≤ (11 : ℝ) ^ (r + 1) *
        ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / ((2 * m).choose m : ℝ))) *
        (Fintype.card (Fin (k - (r + 1)) → BalVec m) : ℝ) ∧
      ∀ (j : Fin L.layers.length), j.1 < r + 1 →
        ∀ e ∈ (L.layers.get j).2,
          ∀ (u v : Fin (k - (r + 1)) → BalVec m),
            u ∉ badR' → v ∉ badC' →
            e.query (glueBal hr s' u, glueBal hr t' v) ≠ e.trigger := by
  classical
  set D : ℝ := ((2 * m).choose m : ℝ)
  set μ : ℝ := (8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / D)
  set εr : ℝ := if r = 0 then 0 else (11 : ℝ) ^ r * μ
  have hD_nat_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hD_pos : 0 < D := Nat.cast_pos.mpr hD_nat_pos
  have hN_nat_pos : 0 < (3 * m).choose m := Nat.choose_pos (by omega)
  have hμ_nn : 0 ≤ μ := by positivity
  have hε_nn : 0 ≤ εr := by dsimp only [εr]; split_ifs <;> positivity
  have hr_lt : r < k := hr
  have hr_le : r ≤ k := Nat.le_of_lt hr_lt
  change (badR.card : ℝ) ≤ εr * (Fintype.card (Fin (k - r) → BalVec m) : ℝ) at hbadR
  change (badC.card : ℝ) ≤ εr * (Fintype.card (Fin (k - r) → BalVec m) : ℝ) at hbadC
  let N : ℕ := (3 * m).choose m
  let W : ℕ := Fintype.card (Fin (k - (r + 1)) → BalVec m)
  have hW_pos : 0 < W := Fintype.card_pos_iff.mpr ⟨fun _ =>
    ⟨fun i => decide (i.1 < m), by
      have : (Finset.univ.filter fun i : Fin (3 * m) => decide (i.1 < m) = true) =
          Finset.univ.filter fun i : Fin (3 * m) => i.1 < m := by ext i; simp
      rw [this]
      have hbij : (Finset.univ.filter fun i : Fin (3 * m) => i.1 < m).card = m := by
        have : (Finset.univ.filter fun i : Fin (3 * m) => i.1 < m) =
            (Finset.univ : Finset (Fin m)).map ⟨fun j => ⟨j.1, by omega⟩,
              fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro h; exact ⟨⟨i.1, h⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.2
        rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hbij⟩⟩
  have hW_rpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hcard_prod : Fintype.card (Fin (k - r) → BalVec m) = N * W := by
    have h1 := Fintype.card_of_bijective (consTail_equiv (m := m) hr_lt)
    rw [Fintype.card_prod, card_balVec m] at h1
    exact h1.symm
  let rowBadSlice (x : BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    Finset.univ.filter fun u => consTail hr_lt x u ∈ badR
  let colBadSlice (y : BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    Finset.univ.filter fun v => consTail hr_lt y v ∈ badC
  have hsum_badR : ∑ x : BalVec m, (rowBadSlice x).card = badR.card := by
    have hbij : (Finset.univ.sigma rowBadSlice).card = badR.card := by
      refine Finset.card_bij (fun p _ => consTail hr_lt p.1 p.2) ?_ ?_ ?_
      · intro ⟨x, u⟩ hp
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ heq
        have h : (x₁, u₁) = (x₂, u₂) := (consTail_equiv hr_lt).1 heq
        cases h; rfl
      · intro w hw
        obtain ⟨⟨x, u⟩, hxu⟩ := (consTail_equiv hr_lt).2 w
        exact ⟨⟨x, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hxu] using hw⟩⟩, hxu⟩
    rw [← hbij, Finset.card_sigma]
  have hsum_badC : ∑ y : BalVec m, (colBadSlice y).card = badC.card := by
    have hbij : (Finset.univ.sigma colBadSlice).card = badC.card := by
      refine Finset.card_bij (fun p _ => consTail hr_lt p.1 p.2) ?_ ?_ ?_
      · intro ⟨y, v⟩ hp
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      · intro ⟨y₁, v₁⟩ _ ⟨y₂, v₂⟩ _ heq
        have h : (y₁, v₁) = (y₂, v₂) := (consTail_equiv hr_lt).1 heq
        cases h; rfl
      · intro w hw
        obtain ⟨⟨y, v⟩, hyv⟩ := (consTail_equiv hr_lt).2 w
        exact ⟨⟨y, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hyv] using hw⟩⟩, hyv⟩
    rw [← hbij, Finset.card_sigma]
  let R₀ : Finset (BalVec m) := Finset.univ.filter fun x =>
    ((rowBadSlice x).card : ℝ) ≤ 10 * εr * (W : ℝ)
  let C₀ : Finset (BalVec m) := Finset.univ.filter fun y =>
    ((colBadSlice y).card : ℝ) ≤ 10 * εr * (W : ℝ)
  have hR₀_markov : 10 * (N - R₀.card) ≤ N := by
    by_cases hε0 : εr = 0
    · have hbad0 : badR.card = 0 := by
        have : (badR.card : ℝ) ≤ 0 := by rw [hε0, zero_mul] at hbadR; exact hbadR
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hR₀_univ : R₀ = Finset.univ := by
        ext x
        simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and, hε0, mul_zero, zero_mul,
          iff_true]
        have hle : (rowBadSlice x).card ≤ badR.card := by
          rw [← hsum_badR]
          exact Finset.single_le_sum (f := fun x => (rowBadSlice x).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have : (rowBadSlice x).card = 0 := by omega
        simp [this]
      rw [hR₀_univ, Finset.card_univ, card_balVec m]
      omega
    · have hε_pos : 0 < εr := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      have hcompl : (Finset.univ \ R₀).card = N - R₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R₀), Finset.card_univ, card_balVec m]
      have hsum_ge : ((N - R₀.card : ℕ) : ℝ) * (10 * εr * (W : ℝ)) ≤ (badR.card : ℝ) := by
        rw [← hcompl, ← hsum_badR]
        push_cast
        calc ((Finset.univ \ R₀).card : ℝ) * (10 * εr * (W : ℝ))
            = ∑ _x ∈ Finset.univ \ R₀, (10 * εr * (W : ℝ)) := by simp
          _ ≤ ∑ x ∈ Finset.univ \ R₀, ((rowBadSlice x).card : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hnot : x ∉ R₀ := (Finset.mem_sdiff.mp hx).2
              simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact le_of_lt hnot
          _ ≤ ∑ x : BalVec m, ((rowBadSlice x).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hbadR' : (badR.card : ℝ) ≤ εr * ((N : ℝ) * (W : ℝ)) := by
        rw [hcard_prod] at hbadR
        simpa using hbadR
      have hleR : ((10 * (N - R₀.card) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hmul : ((10 * (N - R₀.card) : ℕ) : ℝ) * (εr * (W : ℝ)) ≤
            (N : ℝ) * (εr * (W : ℝ)) := by
          push_cast
          nlinarith
        exact le_of_mul_le_mul_right hmul (mul_pos hε_pos hW_rpos)
      exact_mod_cast hleR
  have hC₀_markov : 10 * (N - C₀.card) ≤ N := by
    by_cases hε0 : εr = 0
    · have hbad0 : badC.card = 0 := by
        have : (badC.card : ℝ) ≤ 0 := by rw [hε0, zero_mul] at hbadC; exact hbadC
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hC₀_univ : C₀ = Finset.univ := by
        ext y
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, hε0, mul_zero, zero_mul,
          iff_true]
        have hle : (colBadSlice y).card ≤ badC.card := by
          rw [← hsum_badC]
          exact Finset.single_le_sum (f := fun y => (colBadSlice y).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        have : (colBadSlice y).card = 0 := by omega
        simp [this]
      rw [hC₀_univ, Finset.card_univ, card_balVec m]
      omega
    · have hε_pos : 0 < εr := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      have hcompl : (Finset.univ \ C₀).card = N - C₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀), Finset.card_univ, card_balVec m]
      have hsum_ge : ((N - C₀.card : ℕ) : ℝ) * (10 * εr * (W : ℝ)) ≤ (badC.card : ℝ) := by
        rw [← hcompl, ← hsum_badC]
        push_cast
        calc ((Finset.univ \ C₀).card : ℝ) * (10 * εr * (W : ℝ))
            = ∑ _y ∈ Finset.univ \ C₀, (10 * εr * (W : ℝ)) := by simp
          _ ≤ ∑ y ∈ Finset.univ \ C₀, ((colBadSlice y).card : ℝ) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hnot : y ∉ C₀ := (Finset.mem_sdiff.mp hy).2
              simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact le_of_lt hnot
          _ ≤ ∑ y : BalVec m, ((colBadSlice y).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hbadC' : (badC.card : ℝ) ≤ εr * ((N : ℝ) * (W : ℝ)) := by
        rw [hcard_prod] at hbadC
        simpa using hbadC
      have hleR : ((10 * (N - C₀.card) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hmul : ((10 * (N - C₀.card) : ℕ) : ℝ) * (εr * (W : ℝ)) ≤
            (N : ℝ) * (εr * (W : ℝ)) := by
          push_cast
          nlinarith
        exact le_of_mul_le_mul_right hmul (mul_pos hε_pos hW_rpos)
      exact_mod_cast hleR
  obtain ⟨_, R', C', hR'sub, hC'sub, hR'card, hC'card, hR'deg, hC'deg⟩ :=
    disj_restricted_peeling m R₀ C₀ hR₀_markov hC₀_markov
  let Ω : Finset (BalVec m × BalVec m) :=
    (R' ×ˢ C').filter fun p => disjFn (p.1.1, p.2.1) = true
  have hΩ_ge_C' : ((C'.card : ℝ) * ((3 / 8 : ℝ) * D)) ≤ (Ω.card : ℝ) := by
    have h1 : Ω.card = ∑ y ∈ C', (R'.filter fun x => disjFn (x.1, y.1) = true).card := by
      dsimp only [Ω]; rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    have hnat : C'.card * (3 * (2 * m).choose m) ≤ 8 * Ω.card := by
      rw [h1, Finset.mul_sum]
      calc C'.card * (3 * (2 * m).choose m)
          = ∑ _y ∈ C', 3 * (2 * m).choose m := by simp
        _ ≤ ∑ y ∈ C', 8 * (R'.filter fun x => disjFn (x.1, y.1) = true).card :=
            Finset.sum_le_sum fun y hy => hC'deg y hy
    have hR : ((C'.card * (3 * (2 * m).choose m) : ℕ) : ℝ) ≤ ((8 * Ω.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    change (C'.card : ℝ) * (3 * D) ≤ 8 * (Ω.card : ℝ) at hR
    linarith
  have hΩ_ge_R' : ((R'.card : ℝ) * ((3 / 8 : ℝ) * D)) ≤ (Ω.card : ℝ) := by
    have h1 : Ω.card = ∑ x ∈ R', (C'.filter fun y => disjFn (x.1, y.1) = true).card := by
      dsimp only [Ω]; rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    have hnat : R'.card * (3 * (2 * m).choose m) ≤ 8 * Ω.card := by
      rw [h1, Finset.mul_sum]
      calc R'.card * (3 * (2 * m).choose m)
          = ∑ _x ∈ R', 3 * (2 * m).choose m := by simp
        _ ≤ ∑ x ∈ R', 8 * (C'.filter fun y => disjFn (x.1, y.1) = true).card :=
            Finset.sum_le_sum fun x hx => hR'deg x hx
    have hR : ((R'.card * (3 * (2 * m).choose m) : ℕ) : ℝ) ≤ ((8 * Ω.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    change (R'.card : ℝ) * (3 * D) ≤ 8 * (Ω.card : ℝ) at hR
    linarith
  have hΩ_nonempty : Ω.Nonempty := by
    have hR'_pos : 0 < R'.card := by omega
    have hR'_rpos : (0 : ℝ) < (R'.card : ℝ) := Nat.cast_pos.mpr hR'_pos
    have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
      have h1 : (0 : ℝ) < (R'.card : ℝ) * ((3 / 8 : ℝ) * D) :=
        mul_pos hR'_rpos (mul_pos (by norm_num) hD_pos)
      linarith
    exact Finset.card_pos.mp (Nat.cast_pos.mp hΩ_pos)
  have hΩ_rpos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_nonempty)
  have hr_lt_len : r < L.layers.length := by rw [L.layers_length, hdepth]; exact hr_lt
  let lay := L.layers.get ⟨r, hr_lt_len⟩
  have hlay_mem : lay ∈ L.layers := List.get_mem L.layers ⟨r, hr_lt_len⟩
  have hlay_out : lay.1 = decide (r % 2 = 0) := by
    have h1 := L.layers_get_fst ⟨r, hr_lt_len⟩
    rw [hfirst] at h1
    simpa [lay] using h1
  have hfire_val : ∀ e ∈ lay.2,
      ∀ (x y : BalVec m) (u v : Fin (k - (r + 1)) → BalVec m),
      consTail hr_lt x u ∉ badR → consTail hr_lt y v ∉ badC →
      e.query (glueBal hr_le s (consTail hr_lt x u),
        glueBal hr_le t (consTail hr_lt y v)) = e.trigger →
      disjFn (x.1, y.1) = true := by
    intro e he x y u v hu hv hfe
    have hval1 : layeredIntFlat k (3 * m)
        (glueBal hr_le s (consTail hr_lt x u), glueBal hr_le t (consTail hr_lt y v)) = lay.1 := by
      rw [← hcomp _, ← L.trim_eval]
      have hflat : L.trim.entries = (L.layers.map Prod.snd).flatten :=
        (DecisionList.groupLayers_flatten L.trim.entries).symm
      have happ : L.layers = L.layers.take r ++ lay :: L.layers.drop (r + 1) := by
        have h1 := List.take_append_drop r L.layers
        have h2 : L.layers.drop r = lay :: L.layers.drop (r + 1) := by
          rw [List.drop_eq_getElem_cons hr_lt_len]
          simp [lay, List.get_eq_getElem]
        rw [h2] at h1
        exact h1.symm
      change DecisionList.evalList L.trim.entries L.default _ = lay.1
      rw [hflat, happ, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        DecisionList.evalList_append, DecisionList.evalList_append]
      rw [DecisionList.evalList_eq_default_of_not_firesAny]
      · exact DecisionList.evalList_eq_of_const_output
          (DecisionList.layers_mem_nonempty hlay_mem).2 ⟨e, he, hfe⟩
      · intro e' he'
        simp only [List.mem_flatten, List.mem_map] at he'
        obtain ⟨l, ⟨pair, hpair, rfl⟩, he'⟩ := he'
        obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hpair
        have hlt_r : idx < r :=
          lt_of_lt_of_le (by simpa [L.layers_length] using hlt) (Nat.min_le_left _ _)
        have hlt_len : idx < L.layers.length := lt_trans hlt_r hr_lt_len
        have hget' : L.layers.get ⟨idx, hlt_len⟩ = pair := by
          simpa [List.get_eq_getElem, List.getElem_take] using hget
        rw [← hget'] at he'
        exact huncov ⟨idx, hlt_len⟩ hlt_r e' he' _ _ hu hv
    cases hd : disjFn (x.1, y.1)
    · exfalso
      have hval2 : layeredIntFlat k (3 * m)
          (glueBal hr_le s (consTail hr_lt x u), glueBal hr_le t (consTail hr_lt y v)) =
          decide ((r + 1) % 2 = 0) :=
        layeredInt_eq_of_first_inter (i := ⟨r, hr_lt⟩)
          (fun j hj => by
            change disjFn (Function.curry (glueBal hr_le s (consTail hr_lt x u)) j,
              Function.curry (glueBal hr_le t (consTail hr_lt y v)) j) = true
            rw [glueBal_curry_lt hr_le s _ j hj, glueBal_curry_lt hr_le t _ j hj]
            exact hdisj_st ⟨j.1, hj⟩)
          (by
            change disjFn (Function.curry (glueBal hr_le s (consTail hr_lt x u)) ⟨r, hr_lt⟩,
              Function.curry (glueBal hr_le t (consTail hr_lt y v)) ⟨r, hr_lt⟩) = false
            rw [glueBal_curry_ge hr_le s _ ⟨r, hr_lt⟩ (Nat.lt_irrefl r),
              glueBal_curry_ge hr_le t _ ⟨r, hr_lt⟩ (Nat.lt_irrefl r)]
            simpa [consTail] using hd)
      rw [hval2, hlay_out] at hval1
      have hiff := eq_iff_iff.mp (by simpa [decide_eq_true_eq] using congrArg (· = true) hval1)
      omega
    · rfl
  have hentry_decomp : ∀ e ∈ lay.2,
      ∃ (eBadR : BalVec m × BalVec m → Finset (Fin (k - (r + 1)) → BalVec m))
        (eBadC : BalVec m × BalVec m → Finset (Fin (k - (r + 1)) → BalVec m)),
        (∀ (p : BalVec m × BalVec m) (u v : Fin (k - (r + 1)) → BalVec m),
          p ∈ Ω → consTail hr_lt p.1 u ∉ badR → consTail hr_lt p.2 v ∉ badC →
          u ∉ eBadR p → v ∉ eBadC p →
          e.query (glueBal hr_le s (consTail hr_lt p.1 u),
            glueBal hr_le t (consTail hr_lt p.2 v)) ≠ e.trigger) ∧
        (∑ p ∈ Ω, ((eBadR p).card : ℝ)) ≤
          (R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) ∧
        (∑ p ∈ Ω, ((eBadC p).card : ℝ)) ≤
          (C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by
    intro e he
    exact entry_bad_sets hr_lt s t badR badC R' C' Ω (Finset.filter_subset _ _) e
      (L.layers_mem_usesClass hELTF hlay_mem e he)
      (L.layers_mem_allTriggersTrue hTr hlay_mem e he) (hfire_val e he)
  let layFin := lay.2.toFinset
  have hlay_card : (layFin.card : ℝ) ≤ (L.size : ℝ) := by
    have h1 : layFin.card ≤ lay.2.length := List.toFinset_card_le lay.2
    have h2 : lay.2.length ≤ L.size :=
      (List.le_sum_of_mem (List.mem_map.mpr ⟨lay, hlay_mem, rfl⟩)).trans L.layers_sum_length_le
    exact_mod_cast h1.trans h2
  have hchoose : ∃ (getBadR getBadC :
      DecisionListEntry ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)) →
        BalVec m × BalVec m → Finset (Fin (k - (r + 1)) → BalVec m)),
      ∀ e ∈ lay.2,
        (∀ (p : BalVec m × BalVec m) (u v : Fin (k - (r + 1)) → BalVec m),
          p ∈ Ω → consTail hr_lt p.1 u ∉ badR → consTail hr_lt p.2 v ∉ badC →
          u ∉ getBadR e p → v ∉ getBadC e p →
          e.query (glueBal hr_le s (consTail hr_lt p.1 u),
            glueBal hr_le t (consTail hr_lt p.2 v)) ≠ e.trigger) ∧
        (∑ p ∈ Ω, ((getBadR e p).card : ℝ)) ≤
          (R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) ∧
        (∑ p ∈ Ω, ((getBadC e p).card : ℝ)) ≤
          (C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) := by
    refine ⟨fun e => if h : e ∈ lay.2 then (hentry_decomp e h).choose else fun _ => ∅,
      fun e => if h : e ∈ lay.2 then (hentry_decomp e h).choose_spec.choose else fun _ => ∅,
      fun e he => ?_⟩
    simp only [he, ↓reduceDIte]
    exact (hentry_decomp e he).choose_spec.choose_spec
  obtain ⟨getBadR, getBadC, hget_spec⟩ := hchoose
  let newBadR (p : BalVec m × BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    layFin.biUnion fun e => getBadR e p
  let newBadC (p : BalVec m × BalVec m) : Finset (Fin (k - (r + 1)) → BalVec m) :=
    layFin.biUnion fun e => getBadC e p
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 * m : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hsum_newR : ∑ p ∈ Ω, ((newBadR p).card : ℝ) ≤ (Ω.card : ℝ) * (μ * (W : ℝ)) := by
    have h1 : ∑ p ∈ Ω, ((newBadR p).card : ℝ) ≤
        ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadR e p).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      have hnat : (newBadR p).card ≤ ∑ e ∈ layFin, (getBadR e p).card := Finset.card_biUnion_le
      exact_mod_cast hnat
    have h2 : ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadR e p).card : ℝ) ≤
        (L.size : ℝ) * ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by
      calc ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadR e p).card : ℝ)
          ≤ ∑ _e ∈ layFin, ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            Finset.sum_le_sum fun e he => (hget_spec e (List.mem_toFinset.mp he)).2.1
        _ = (layFin.card : ℝ) * ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L.size : ℝ) * ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            mul_le_mul_of_nonneg_right hlay_card
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hpow_nn (Nat.cast_nonneg _)))
    have h3 : (L.size : ℝ) * ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) ≤
        (Ω.card : ℝ) * (μ * (W : ℝ)) := by
      have hR'le : (R'.card : ℝ) ≤ (Ω.card : ℝ) * ((8 / 3 : ℝ) / D) := by
        have : (R'.card : ℝ) * ((3 / 8 : ℝ) * D) ≤ (Ω.card : ℝ) := hΩ_ge_R'
        rw [← mul_div_assoc, le_div_iff₀ hD_pos]
        linarith
      have hnn : 0 ≤ (L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hpow_nn (Nat.cast_nonneg _))
      calc (L.size : ℝ) * ((R'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)))
          = (R'.card : ℝ) * ((L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by ring
        _ ≤ ((Ω.card : ℝ) * ((8 / 3 : ℝ) / D)) *
              ((L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            mul_le_mul_of_nonneg_right hR'le hnn
        _ = (Ω.card : ℝ) * (μ * (W : ℝ)) := by dsimp only [μ]; ring
    exact (h1.trans h2).trans h3
  have hsum_newC : ∑ p ∈ Ω, ((newBadC p).card : ℝ) ≤ (Ω.card : ℝ) * (μ * (W : ℝ)) := by
    have h1 : ∑ p ∈ Ω, ((newBadC p).card : ℝ) ≤
        ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadC e p).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      have hnat : (newBadC p).card ≤ ∑ e ∈ layFin, (getBadC e p).card := Finset.card_biUnion_le
      exact_mod_cast hnat
    have h2 : ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadC e p).card : ℝ) ≤
        (L.size : ℝ) * ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by
      calc ∑ e ∈ layFin, ∑ p ∈ Ω, ((getBadC e p).card : ℝ)
          ≤ ∑ _e ∈ layFin, ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            Finset.sum_le_sum fun e he => (hget_spec e (List.mem_toFinset.mp he)).2.2
        _ = (layFin.card : ℝ) * ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L.size : ℝ) * ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            mul_le_mul_of_nonneg_right hlay_card
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hpow_nn (Nat.cast_nonneg _)))
    have h3 : (L.size : ℝ) * ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) ≤
        (Ω.card : ℝ) * (μ * (W : ℝ)) := by
      have hC'le : (C'.card : ℝ) ≤ (Ω.card : ℝ) * ((8 / 3 : ℝ) / D) := by
        have : (C'.card : ℝ) * ((3 / 8 : ℝ) * D) ≤ (Ω.card : ℝ) := hΩ_ge_C'
        rw [← mul_div_assoc, le_div_iff₀ hD_pos]
        linarith
      have hnn : 0 ≤ (L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hpow_nn (Nat.cast_nonneg _))
      calc (L.size : ℝ) * ((C'.card : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ)))
          = (C'.card : ℝ) * ((L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) := by ring
        _ ≤ ((Ω.card : ℝ) * ((8 / 3 : ℝ) / D)) *
              ((L.size : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (W : ℝ))) :=
            mul_le_mul_of_nonneg_right hC'le hnn
        _ = (Ω.card : ℝ) * (μ * (W : ℝ)) := by dsimp only [μ]; ring
    exact (h1.trans h2).trans h3
  have hex_cell : ∃ pStar ∈ Ω,
      ((newBadR pStar).card : ℝ) + ((newBadC pStar).card : ℝ) ≤ 2 * μ * (W : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_gt : (Ω.card : ℝ) * (2 * μ * (W : ℝ)) <
        ∑ p ∈ Ω, (((newBadR p).card : ℝ) + ((newBadC p).card : ℝ)) := by
      calc (Ω.card : ℝ) * (2 * μ * (W : ℝ))
          = ∑ _p ∈ Ω, (2 * μ * (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ p ∈ Ω, (((newBadR p).card : ℝ) + ((newBadC p).card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hΩ_nonempty hall
    rw [Finset.sum_add_distrib] at hsum_gt
    linarith
  obtain ⟨⟨xStar, yStar⟩, hpStarΩ, hnew_sum⟩ := hex_cell
  have hxStar_R0 : xStar ∈ R₀ := hR'sub (Finset.mem_product.mp (Finset.mem_filter.mp hpStarΩ).1).1
  have hyStar_C0 : yStar ∈ C₀ := hC'sub (Finset.mem_product.mp (Finset.mem_filter.mp hpStarΩ).1).2
  have hdisj_star : disjFn (xStar.1, yStar.1) = true := (Finset.mem_filter.mp hpStarΩ).2
  have hprevR_le : ((rowBadSlice xStar).card : ℝ) ≤ 10 * εr * (W : ℝ) :=
    (Finset.mem_filter.mp hxStar_R0).2
  have hprevC_le : ((colBadSlice yStar).card : ℝ) ≤ 10 * εr * (W : ℝ) :=
    (Finset.mem_filter.mp hyStar_C0).2
  have hε_step : 10 * εr + 2 * μ ≤ (11 : ℝ) ^ (r + 1) * μ := by
    dsimp only [εr]
    cases r with
    | zero =>
      simp only [↓reduceIte, zero_add, pow_one]
      linarith
    | succ r' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h11 : (2 : ℝ) ≤ (11 : ℝ) ^ (r' + 1) := by
        have h1pos : 1 ≤ r' + 1 := Nat.succ_pos r'
        have hnat11 : (2 : ℕ) ≤ (11 : ℕ) ^ (r' + 1) :=
          le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1pos)
        exact_mod_cast hnat11
      have h2μ : 2 * μ ≤ (11 : ℝ) ^ (r' + 1) * μ := mul_le_mul_of_nonneg_right h11 hμ_nn
      calc 10 * ((11 : ℝ) ^ (r' + 1) * μ) + 2 * μ
          ≤ 10 * ((11 : ℝ) ^ (r' + 1) * μ) + (11 : ℝ) ^ (r' + 1) * μ := by linarith
        _ = (11 : ℝ) ^ (r' + 1 + 1) * μ := by rw [pow_succ']; ring
  refine ⟨Fin.snoc s xStar, Fin.snoc t yStar,
    rowBadSlice xStar ∪ newBadR (xStar, yStar),
    colBadSlice yStar ∪ newBadC (xStar, yStar), ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [Fin.snoc_last] using hdisj_star
    · simpa [Fin.snoc_castSucc] using hdisj_st j'
  · have hu : ((rowBadSlice xStar ∪ newBadR (xStar, yStar)).card : ℝ) ≤
        ((rowBadSlice xStar).card : ℝ) + ((newBadR (xStar, yStar)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le ..
    have hnewR_le : ((newBadR (xStar, yStar)).card : ℝ) ≤ 2 * μ * (W : ℝ) := by
      have : (0 : ℝ) ≤ ((newBadC (xStar, yStar)).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hcomb : (10 * εr + 2 * μ) * (W : ℝ) ≤ (11 : ℝ) ^ (r + 1) * μ * (W : ℝ) :=
      mul_le_mul_of_nonneg_right hε_step (Nat.cast_nonneg W)
    change ((rowBadSlice xStar ∪ newBadR (xStar, yStar)).card : ℝ) ≤
      (11 : ℝ) ^ (r + 1) * μ * (W : ℝ)
    calc ((rowBadSlice xStar ∪ newBadR (xStar, yStar)).card : ℝ)
        ≤ ((rowBadSlice xStar).card : ℝ) + ((newBadR (xStar, yStar)).card : ℝ) := hu
      _ ≤ 10 * εr * (W : ℝ) + 2 * μ * (W : ℝ) := add_le_add hprevR_le hnewR_le
      _ = (10 * εr + 2 * μ) * (W : ℝ) := by ring
      _ ≤ (11 : ℝ) ^ (r + 1) * μ * (W : ℝ) := hcomb
  · have hu : ((colBadSlice yStar ∪ newBadC (xStar, yStar)).card : ℝ) ≤
        ((colBadSlice yStar).card : ℝ) + ((newBadC (xStar, yStar)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le ..
    have hnewC_le : ((newBadC (xStar, yStar)).card : ℝ) ≤ 2 * μ * (W : ℝ) := by
      have : (0 : ℝ) ≤ ((newBadR (xStar, yStar)).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hcomb : (10 * εr + 2 * μ) * (W : ℝ) ≤ (11 : ℝ) ^ (r + 1) * μ * (W : ℝ) :=
      mul_le_mul_of_nonneg_right hε_step (Nat.cast_nonneg W)
    change ((colBadSlice yStar ∪ newBadC (xStar, yStar)).card : ℝ) ≤
      (11 : ℝ) ^ (r + 1) * μ * (W : ℝ)
    calc ((colBadSlice yStar ∪ newBadC (xStar, yStar)).card : ℝ)
        ≤ ((colBadSlice yStar).card : ℝ) + ((newBadC (xStar, yStar)).card : ℝ) := hu
      _ ≤ 10 * εr * (W : ℝ) + 2 * μ * (W : ℝ) := add_le_add hprevC_le hnewC_le
      _ = (10 * εr + 2 * μ) * (W : ℝ) := by ring
      _ ≤ (11 : ℝ) ^ (r + 1) * μ * (W : ℝ) := hcomb
  · intro j hj e he u v hu_not hv_not
    rw [← glueBal_snoc hr_lt s xStar u, ← glueBal_snoc hr_lt t yStar v]
    have hu_prev : consTail hr_lt xStar u ∉ badR := by
      intro hmem
      apply hu_not
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hv_prev : consTail hr_lt yStar v ∉ badC := by
      intro hmem
      apply hv_not
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hreq
    · exact huncov j hlt e he (consTail hr_lt xStar u) (consTail hr_lt yStar v) hu_prev hv_prev
    · have hj_eq : j = ⟨r, hr_lt_len⟩ := Fin.ext hreq
      rw [hj_eq] at he
      have hu_new : u ∉ getBadR e (xStar, yStar) := by
        intro hmem
        apply hu_not
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hmem⟩)
      have hv_new : v ∉ getBadC e (xStar, yStar) := by
        intro hmem
        apply hv_not
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hmem⟩)
      exact (hget_spec e he).1 (xStar, yStar) u v hpStarΩ hu_prev hv_prev hu_new hv_new

/-- **Lemma 48**: Fix `k, m ≥ 1`, and let `L` be an all-true-trigger `ELDL_{k, 1}` of size `S`
computing `INT_{3mk}^{(k)}`. Set `D = (2 * m).choose m`, `μ = (8 / 3) * (2 ^ (3 * m / 2) * S / D)`,
`ε 0 = 0`, and `ε i = 11 ^ i * μ` for `i ≥ 1`. Then for every `r ≤ k`, there exists a
non-monochromatic layer-`r` cell `(s, t)` (with `disjFn (s j, t j) = true` for all `j < r`)
together with bad row/column sets `badR, badC ⊆ (Fin (k - r) → BalVec m)` of fraction at most
`ε r` such that no entry in the first `r` layers of `L.trim` fires on any `(u, v)` outside
`badR` and `badC`. -/
theorem layeredInt_uncovered_cell {k m : ℕ} (_hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)))
    (hELTF : L.UsesClass IsELTF₂) (hTr : L.AllTriggersTrue)
    (hcomp : L.Computes (layeredIntFlat k (3 * m)))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    let D : ℝ := ((2 * m).choose m : ℝ)
    let μ : ℝ := (8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / D)
    let ε : ℕ → ℝ := fun r => if r = 0 then 0 else (11 : ℝ) ^ r * μ
    ∀ (r : ℕ) (hr : r ≤ k),
      ∃ (s t : Fin r → BalVec m)
        (badR badC : Finset (Fin (k - r) → BalVec m)),
        (∀ j : Fin r, disjFn ((s j).1, (t j).1) = true) ∧
        (badR.card : ℝ) ≤ ε r * (Fintype.card (Fin (k - r) → BalVec m) : ℝ) ∧
        (badC.card : ℝ) ≤ ε r * (Fintype.card (Fin (k - r) → BalVec m) : ℝ) ∧
        ∀ (j : Fin L.layers.length), j.1 < r →
          ∀ e ∈ (L.layers.get j).2,
            ∀ (u v : Fin (k - r) → BalVec m),
              u ∉ badR → v ∉ badC →
              e.query (glueBal hr s u, glueBal hr t v) ≠ e.trigger := by
  dsimp only
  intro r
  induction r with
  | zero =>
    intro hr
    refine ⟨Fin.elim0, Fin.elim0, ∅, ∅, fun j => Fin.elim0 j, ?_, ?_,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp
    · simp
  | succ r ih =>
    intro hr
    obtain ⟨s, t, badR, badC, hdisj_st, hbadR, hbadC, huncov⟩ := ih (Nat.le_of_lt hr)
    obtain ⟨s', t', badR', badC', hdisj', hbadR', hbadC', huncov'⟩ :=
      layeredInt_uncovered_step hm hr L hELTF hTr hcomp hdepth hfirst s t badR badC
        hdisj_st hbadR hbadC huncov
    refine ⟨s', t', badR', badC', hdisj', ?_, ?_, huncov'⟩
    · simpa [Nat.add_eq_zero_iff, one_ne_zero, and_false] using hbadR'
    · simpa [Nat.add_eq_zero_iff, one_ne_zero, and_false] using hbadC'

/-- **Theorem 46 (all-true-trigger form)**: Any all-true-trigger `ELDL_{k, 1}` (`k ≥ 1`, `m ≥ 1`)
computing `INT_{3mk}^{(k)}` satisfies
`(2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ)`. -/
theorem layeredInt_eldl_size_lower_bound_allTriggersTrue {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)))
    (hELTF : L.UsesClass IsELTF₂) (hTr : L.AllTriggersTrue)
    (hcomp : L.Computes (layeredIntFlat k (3 * m)))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    (2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ) := by
  let D : ℝ := ((2 * m).choose m : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- First show `1 ≤ 11 ^ k * (8 / 3) * (2 ^ (3m / 2) * L.size / D)` from Lemma 48 at `r = k`.
  have hone_le : 1 ≤ (11 : ℝ) ^ k *
      ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / D)) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨s, t, badR, badC, hdisj, hbadR, hbadC, huncov⟩ :=
      layeredInt_uncovered_cell hk hm L hELTF hTr hcomp hdepth hfirst k (le_refl k)
    have hcard0 : Fintype.card (Fin (k - k) → BalVec m) = 1 := by
      have : k - k = 0 := Nat.sub_self k
      rw [this]; simp
    have hk_ne : k ≠ 0 := by omega
    simp only [hk_ne, ↓reduceIte, hcard0, Nat.cast_one, mul_one] at hbadR hbadC
    have hbadR0 : badR = ∅ := Finset.card_eq_zero.mp (by
      have : (badR.card : ℝ) < 1 := lt_of_le_of_lt hbadR hlt
      exact Nat.lt_one_iff.mp (by exact_mod_cast this))
    have hbadC0 : badC = ∅ := Finset.card_eq_zero.mp (by
      have : (badC.card : ℝ) < 1 := lt_of_le_of_lt hbadC hlt
      exact Nat.lt_one_iff.mp (by exact_mod_cast this))
    let u0 : Fin (k - k) → BalVec m := fun j => absurd j.2 (by omega)
    have hu0 : u0 ∉ badR := by rw [hbadR0]; exact Finset.notMem_empty u0
    have hv0 : u0 ∉ badC := by rw [hbadC0]; exact Finset.notMem_empty u0
    have hnone : ∀ e ∈ L.trim.entries,
        e.query (glueBal (le_refl k) s u0, glueBal (le_refl k) t u0) ≠ e.trigger := by
      intro e he
      rw [← DecisionList.groupLayers_flatten L.trim.entries] at he
      simp only [List.mem_flatten, List.mem_map] at he
      obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpair
      rw [← hj] at he
      have hj_lt : j.1 < k := by
        have hj' : j.1 < L.layers.length := j.2
        rw [L.layers_length, hdepth] at hj'
        exact hj'
      exact huncov j hj_lt e he u0 u0 hu0 hv0
    have heval : L.eval (glueBal (le_refl k) s u0, glueBal (le_refl k) t u0) = L.default := by
      rw [← L.trim_eval]
      exact DecisionList.evalList_eq_default_of_not_firesAny hnone
    have hdef : L.default = decide (k % 2 = 0) := by
      have h1 := L.default_eq_of_altDepth_pos (by omega)
      rw [hdepth, hfirst] at h1
      simpa using h1
    have hint : layeredIntFlat k (3 * m)
        (glueBal (le_refl k) s u0, glueBal (le_refl k) t u0) = decide (k % 2 = 1) := by
      apply layeredInt_eq_of_all_disj
      intro j
      change disjFn (Function.curry (glueBal (le_refl k) s u0) j,
        Function.curry (glueBal (le_refl k) t u0) j) = true
      rw [glueBal_curry_lt (le_refl k) s u0 j j.2, glueBal_curry_lt (le_refl k) t u0 j j.2]
      exact hdisj j
    have hcontra := (hcomp _).symm.trans (heval.trans hdef)
    rw [hint] at hcontra
    have hiff := eq_iff_iff.mp (by simpa [decide_eq_true_eq] using congrArg (· = true) hcontra)
    omega
  -- Combine with `D ≥ 2 ^ (2 * m) / (2 * m + 1)`.
  have hD_ge : (2 : ℝ) ^ (2 * m) / (2 * (m : ℝ) + 1) ≤ D := by
    rw [div_le_iff₀ (by positivity)]
    have hnat := two_pow_le_mul_centralBinom m
    have hR : ((2 ^ (2 * m) : ℕ) : ℝ) ≤ (((2 * m + 1) * (2 * m).choose m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    linarith
  have hpow_div : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ ((3 * m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h1 : D ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hone_le (le_of_lt hD_pos)
    have hcancel : (11 : ℝ) ^ k *
        ((8 / 3 : ℝ) * ((2 : ℝ) ^ ((3 * m : ℝ) / 2) * (L.size : ℝ) / D)) * D =
        (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) := by
      field_simp [ne_of_gt hD_pos]
    linarith
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) ≤
      (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) := by
    calc (2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) * (2 : ℝ) ^ ((3 * m : ℝ) / 2)
        = (2 : ℝ) ^ (2 * m) / (2 * (m : ℝ) + 1) := by rw [hpow_div]; ring
      _ ≤ D := hD_ge
      _ ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L.size : ℝ) * (2 : ℝ) ^ ((3 * m : ℝ) / 2) := h1
  exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos (by norm_num) _)

/-- **Theorem 46 (general triggers)**: Any `ELDL_{k, 1}` (`k ≥ 1`, `m ≥ 1`, arbitrary triggers)
computing `INT_{3mk}^{(k)}` satisfies
`(2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) ≤ (16 / 3) * 11 ^ k * ltfToEltfBound (6 * k * m) * s`,
where `ltfToEltfBound (6 * k * m) = O((km)^2 log(km))` is polynomial in `n = 3 * k * m`, yielding
the exponential lower bound `2 ^ (Ω(n / k) - O(k))`. -/
theorem layeredInt_eldl_size_lower_bound {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin (3 * m) → Bool) × (Fin k × Fin (3 * m) → Bool)))
    (hELTF : L.UsesClass IsELTF₂) (hcomp : L.Computes (layeredIntFlat k (3 * m)))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    (2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1) ≤
      (16 / 3 : ℝ) * (11 : ℝ) ^ k * (ltfToEltfBound (6 * k * m) : ℝ) * (L.size : ℝ) := by
  obtain ⟨L', hL'E, hL'Tr, hL'comp, hL'sz, hL'depth, hL'first⟩ :=
    normalize_triggers_eltf₂ L hELTF
  have hcomp' : L'.Computes (layeredIntFlat k (3 * m)) := fun p => (hL'comp p).trans (hcomp p)
  have hbound := layeredInt_eldl_size_lower_bound_allTriggersTrue hk hm L' hL'E hL'Tr hcomp'
    (hL'depth.trans hdepth) (hL'first.trans hfirst)
  have hcard : Fintype.card (Fin k × Fin (3 * m)) + Fintype.card (Fin k × Fin (3 * m)) =
      6 * k * m := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at hL'sz
  have hszR : (L'.size : ℝ) ≤ 2 * (ltfToEltfBound (6 * k * m) : ℝ) * (L.size : ℝ) := by
    exact_mod_cast hL'sz
  have hnn : 0 ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k := by positivity
  calc (2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (m : ℝ) + 1)
      ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (L'.size : ℝ) := hbound
    _ ≤ (8 / 3 : ℝ) * (11 : ℝ) ^ k * (2 * (ltfToEltfBound (6 * k * m) : ℝ) * (L.size : ℝ)) :=
        mul_le_mul_of_nonneg_left hszR hnn
    _ = (16 / 3 : ℝ) * (11 : ℝ) ^ k * (ltfToEltfBound (6 * k * m) : ℝ) * (L.size : ℝ) := by ring

end Theorem46

end Papers.lipics_icalp_2026_148
