module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Dochtermann, Bennet Goeckner, Marta
   Pavelka, "Chordality, syzygies, and shellability for hypergraphic analogues of interval
   graphs", arXiv:2606.28610, https://arxiv.org/abs/2606.28610. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28610.Clutter
public import Mathlib.Data.Finset.Sort

/-!
# Cointerval and Underclosed Clutters

Formalization of Section 3 (and the deletion-preservation lemma of Section 4) of
Dochtermann–Goeckner–Pavelka (`arXiv:2606.28610`): `i`-layers of uniform clutters, recursively
defined cointerval clutters, underclosed clutters with respect to vertex orderings, the cardinality
constraint on circuits containing the minimum vertex, upward coordinate closure of cointerval
clutters, complementation duality between cointerval and underclosed uniform clutters, and
stability of underclosedness under vertex deletion.

## Main declarations

- `Papers.arxiv_2606_28610.orderEmbOfFin_zero_eq_min'`: identification of the `0`-th sorted
  element of a nonempty finset with `Finset.min'`.
- `Papers.arxiv_2606_28610.Clutter.IsUnderclosedWith` and
  `Papers.arxiv_2606_28610.Clutter.IsUnderclosed`: underclosed clutters with respect to a
  fixed or existential linear ordering of the vertex set.
- `Papers.arxiv_2606_28610.Clutter.IsUnderclosedWith.min_card_eq` and
  `Papers.arxiv_2606_28610.Clutter.IsUnderclosedWith.bot_mem_card_eq`: circuits sharing the
  minimum element have equal cardinality.
- `Papers.arxiv_2606_28610.layer`, `Papers.arxiv_2606_28610.IsCointervalOn`, and
  `Papers.arxiv_2606_28610.IsCointerval`: `i`-layers and cointerval uniform clutters.
- `Papers.arxiv_2606_28610.IsCointerval.le_mem`: coordinatewise downward closure preserving the
  largest vertex in cointerval clutters.
- `Papers.arxiv_2606_28610.isCointerval_iff_isUnderclosedWith_compl`: a uniform clutter is
  cointerval iff its complement is underclosed under the reverse order.
- `Papers.arxiv_2606_28610.Clutter.IsUnderclosedWith.del` and
  `Papers.arxiv_2606_28610.Clutter.IsUnderclosed.del`: vertex deletion preserves underclosedness.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 3: `layer`, `IsCointervalOn`,
    `IsCointerval`, `Clutter.IsUnderclosedWith`, `Clutter.IsUnderclosed`.
  - Section 3:
    `IsUnderclosedWith.min_card_eq`, `IsUnderclosedWith.bot_mem_card_eq`,
    `IsCointerval.le_mem`, `isCointerval_iff_isUnderclosedWith_compl`.
  - Section 4 (line 479): `IsUnderclosedWith.del`, `IsUnderclosed.del`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28610

open Finset

section SortedFinsetHelpers

variable {V : Type*} [LinearOrder V]

private theorem card_filter_fin_lt {r : ℕ} (m : ℕ) (hm : m ≤ r) :
    (Finset.univ.filter fun a : Fin r ↦ a.1 < m).card = m := by
  refine (Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ Fin.ext h)
    (fun b hb ↦ ?_)).trans (Finset.card_range m)
  · exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  · have hbm := Finset.mem_range.mp hb
    exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm⟩, rfl⟩

private theorem card_filter_fin_le {r : ℕ} (j : Fin r) :
    (Finset.univ.filter fun a : Fin r ↦ a ≤ j).card = j.1 + 1 := by
  have heq : (Finset.univ.filter fun a : Fin r ↦ a ≤ j) =
      (Finset.univ.filter fun a : Fin r ↦ a.1 < j.1 + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [heq, card_filter_fin_lt (j.1 + 1) j.2]

/-- For a finset `s` of cardinality `k`, `s.orderEmbOfFin hs i ≤ z` holds iff at least `i + 1`
elements of `s` are `≤ z`. -/
theorem orderEmbOfFin_le_iff {s : Finset V} {k : ℕ} (hs : s.card = k) (i : Fin k) (z : V) :
    s.orderEmbOfFin hs i ≤ z ↔ i.1 + 1 ≤ (s.filter (· ≤ z)).card := by
  classical
  have hbij : (Finset.univ.filter fun j : Fin k ↦ s.orderEmbOfFin hs j ≤ z).card =
      (s.filter (· ≤ z)).card := by
    refine Finset.card_bij (fun (j : Fin k) _ ↦ s.orderEmbOfFin hs j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem s hs j, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h
      exact (s.orderEmbOfFin hs).injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hmem : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx.1
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx.2⟩, rfl⟩
  rw [← hbij]
  constructor
  · intro hiz
    have hsub : (Finset.univ.filter fun j : Fin k ↦ j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin k ↦ s.orderEmbOfFin hs j ≤ z) := by
      intro j hj
      have hji : j ≤ i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        ((s.orderEmbOfFin hs).monotone hji).trans hiz⟩
    calc i.1 + 1 = (Finset.univ.filter fun j : Fin k ↦ j ≤ i).card := (card_filter_fin_le i).symm
      _ ≤ (Finset.univ.filter fun j : Fin k ↦ s.orderEmbOfFin hs j ≤ z).card :=
        Finset.card_le_card hsub
  · intro hcard
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.univ.filter fun j : Fin k ↦ s.orderEmbOfFin hs j ≤ z) ⊆
        (Finset.univ.filter fun j : Fin k ↦ j.1 < i.1) := by
      intro j hj
      have hjz : s.orderEmbOfFin hs j ≤ z := (Finset.mem_filter.mp hj).2
      have hjlt : j < i := (s.orderEmbOfFin hs).lt_iff_lt.mp (hjz.trans_lt hlt)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩
    have hle := Finset.card_le_card hsub
    rw [card_filter_fin_lt i.1 i.2.le] at hle
    omega

/-- Two finsets of equal cardinality with identical `orderEmbOfFin` functions are equal. -/
theorem eq_of_orderEmbOfFin_eq {s t : Finset V} {k : ℕ} (hs : s.card = k) (ht : t.card = k)
    (h : ∀ i : Fin k, s.orderEmbOfFin hs i = t.orderEmbOfFin ht i) : s = t := by
  ext x
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s hs, ← Finset.mem_coe,
    ← Finset.range_orderEmbOfFin t ht, Set.mem_range, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, h i ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (h i).symm ▸ hi⟩⟩

/-- The `0`-th sorted element of a nonempty finset equals its `min'`. -/
theorem orderEmbOfFin_zero_eq_min' {s : Finset V} {k : ℕ} (hs : s.card = k) (hk : 0 < k) :
    s.orderEmbOfFin hs ⟨0, hk⟩ = s.min' (Finset.card_pos.mp (hs ▸ hk)) :=
  Finset.orderEmbOfFin_zero hs hk

/-- If `e ⊆ S`, then the `i`-th sorted element of `S` (for `i < e.card`) is `≤` the `i`-th
sorted element of `e`. -/
theorem orderEmbOfFin_le_of_subset {e S : Finset V} {ke kS : ℕ} (he : e.card = ke)
    (hS : S.card = kS) (hsub : e ⊆ S) (i : Fin ke) (hiS : i.1 < kS) :
    S.orderEmbOfFin hS ⟨i.1, hiS⟩ ≤ e.orderEmbOfFin he i := by
  rw [orderEmbOfFin_le_iff]
  have hi := (orderEmbOfFin_le_iff he i (e.orderEmbOfFin he i)).mp le_rfl
  exact hi.trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Replacing an element `x ∈ s` by a smaller element `y ∉ s` (`y ≤ x`) decreases every sorted
coordinate. -/
theorem orderEmbOfFin_insert_erase_le [DecidableEq V] {s : Finset V} {k : ℕ} (hs : s.card = k)
    {x y : V} (_ : x ∈ s) (hy : y ∉ s) (hyx : y ≤ x)
    (hs' : (insert y (s.erase x)).card = k) :
    ∀ i : Fin k, (insert y (s.erase x)).orderEmbOfFin hs' i ≤ s.orderEmbOfFin hs i := by
  intro i
  rw [orderEmbOfFin_le_iff]
  have hi := (orderEmbOfFin_le_iff hs i (s.orderEmbOfFin hs i)).mp le_rfl
  refine hi.trans (Finset.card_le_card_of_injOn (fun z ↦ if z = x then y else z) ?_ ?_)
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    split_ifs with hzx
    · exact ⟨Finset.mem_insert_self y _, hyx.trans (hzx ▸ hz.2)⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz.1⟩), hz.2⟩
  · intro z₁ hz₁ z₂ hz₂ h
    dsimp only at h
    have hz₁s : z₁ ∈ s := (Finset.mem_filter.mp hz₁).1
    have hz₂s : z₂ ∈ s := (Finset.mem_filter.mp hz₂).1
    split_ifs at h with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact absurd h (fun hyz₂ ↦ hy (hyz₂ ▸ hz₂s))
    · exact absurd h.symm (fun hyz₁ ↦ hy (hyz₁ ▸ hz₁s))
    · exact h

private theorem notMem_of_between_orderEmbOfFin {s : Finset V} {k : ℕ} (hs : s.card = k)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) {y : V}
    (hprev : s.orderEmbOfFin hs ⟨r - 1, by omega⟩ < y)
    (hnext : y < s.orderEmbOfFin hs ⟨r, hrk⟩) : y ∉ s := by
  intro hy
  have hmem : y ∈ Set.range (s.orderEmbOfFin hs) := by
    rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨j, hj⟩ := hmem
  by_cases hjr : j.1 < r
  · have hjle : j ≤ ⟨r - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have := ((s.orderEmbOfFin hs).monotone hjle).trans_lt hprev
    rw [hj] at this
    exact lt_irrefl y this
  · have hjge : (⟨r, hrk⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr (by omega)
    have := hnext.trans_le ((s.orderEmbOfFin hs).monotone hjge)
    rw [hj] at this
    exact lt_irrefl y this

private theorem orderEmbOfFin_insert_erase_step [DecidableEq V] {s : Finset V} {k : ℕ}
    (hs : s.card = k) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) {y : V}
    (hprev : s.orderEmbOfFin hs ⟨r - 1, by omega⟩ < y)
    (hnext : y < s.orderEmbOfFin hs ⟨r, hrk⟩)
    (hs' : (insert y (s.erase (s.orderEmbOfFin hs ⟨r, hrk⟩))).card = k) :
    let x := s.orderEmbOfFin hs ⟨r, hrk⟩
    (∀ i : Fin k, i.1 < r → (insert y (s.erase x)).orderEmbOfFin hs' i = s.orderEmbOfFin hs i) ∧
    (insert y (s.erase x)).orderEmbOfFin hs' ⟨r, hrk⟩ = y ∧
    (∀ i : Fin k, r < i.1 → (insert y (s.erase x)).orderEmbOfFin hs' i = s.orderEmbOfFin hs i) := by
  intro x
  change (insert y (s.erase x)).card = k at hs'
  have hy : y ∉ s := notMem_of_between_orderEmbOfFin hs hr1 hrk hprev hnext
  have hxmem : x ∈ s := Finset.orderEmbOfFin_mem s hs ⟨r, hrk⟩
  have hxy : y < x := hnext
  have hle_all := orderEmbOfFin_insert_erase_le hs hxmem hy hxy.le hs'
  have hprefix : ∀ i : Fin k, i.1 < r →
      (insert y (s.erase x)).orderEmbOfFin hs' i = s.orderEmbOfFin hs i := by
    intro i hir
    apply le_antisymm (hle_all i)
    rw [orderEmbOfFin_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : (insert y (s.erase x)).orderEmbOfFin hs' i < s.orderEmbOfFin hs i := by
      rw [lt_iff_not_ge]
      intro hge
      exact not_lt.mpr ((orderEmbOfFin_le_iff hs i _).mp hge) hlt
    have hile : i ≤ ⟨r - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hlt_y : (insert y (s.erase x)).orderEmbOfFin hs' i < y :=
      (hlt'.trans_le ((s.orderEmbOfFin hs).monotone hile)).trans hprev
    have hsub : (insert y (s.erase x)).filter
        (· ≤ (insert y (s.erase x)).orderEmbOfFin hs' i) ⊆
        s.filter (· ≤ (insert y (s.erase x)).orderEmbOfFin hs' i) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      rcases Finset.mem_insert.mp hz.1 with rfl | hz'
      · exact absurd hz.2 (not_le.mpr hlt_y)
      · exact ⟨Finset.mem_of_mem_erase hz', hz.2⟩
    have hcard := Finset.card_le_card hsub
    have hcard_i :=
      (orderEmbOfFin_le_iff hs' i ((insert y (s.erase x)).orderEmbOfFin hs' i)).mp le_rfl
    omega
  have h_at_r : (insert y (s.erase x)).orderEmbOfFin hs' ⟨r, hrk⟩ = y := by
    apply le_antisymm
    · rw [orderEmbOfFin_le_iff]
      have hsub : insert (y : V) (s.filter (· ≤ s.orderEmbOfFin hs ⟨r - 1, by omega⟩)) ⊆
          (insert y (s.erase x)).filter (· ≤ y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzy | hz'
        · rw [hzy]
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self y _, le_rfl⟩
        · rw [Finset.mem_filter] at hz'
          have hzx : z ≠ x := (hz'.2.trans_lt (hprev.trans hxy)).ne
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz'.1⟩), hz'.2.trans hprev.le⟩
      have hynot : y ∉ s.filter (· ≤ s.orderEmbOfFin hs ⟨r - 1, by omega⟩) :=
        fun h ↦ hy (Finset.mem_filter.mp h).1
      have hcard_prev : r ≤ (s.filter (· ≤ s.orderEmbOfFin hs ⟨r - 1, by omega⟩)).card := by
        have h := (orderEmbOfFin_le_iff hs ⟨r - 1, by omega⟩
          (s.orderEmbOfFin hs ⟨r - 1, by omega⟩)).mp le_rfl
        dsimp only at h
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hynot] at hcard
      dsimp only
      omega
    · by_contra hlt
      rw [not_le] at hlt
      have hsub : (insert y (s.erase x)).filter
          (· ≤ (insert y (s.erase x)).orderEmbOfFin hs' ⟨r, hrk⟩) ⊆
          s.filter (· ≤ s.orderEmbOfFin hs ⟨r - 1, by omega⟩) := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        rcases Finset.mem_insert.mp hz.1 with rfl | hz'
        · exact absurd hz.2 (not_le.mpr hlt)
        · have hzs : z ∈ s := Finset.mem_of_mem_erase hz'
          have hzx : z ≠ x := Finset.ne_of_mem_erase hz'
          refine ⟨hzs, ?_⟩
          have hmem : z ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin]; exact hzs
          obtain ⟨j, rfl⟩ := hmem
          have hj_ne_r : j.1 ≠ r := fun h ↦ hzx (by congr 1; exact Fin.ext h)
          have hj_lt_r : j.1 < r := by
            by_contra hjge
            have hge : (⟨r, hrk⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr (by omega)
            have hxle := (s.orderEmbOfFin hs).monotone hge
            exact not_le.mpr (hlt.trans hxy) (hxle.trans hz.2)
          exact (s.orderEmbOfFin hs).monotone (Fin.mk_le_mk.mpr (by omega))
      have hcard := Finset.card_le_card hsub
      have hcard_r := (orderEmbOfFin_le_iff hs' ⟨r, hrk⟩
        ((insert y (s.erase x)).orderEmbOfFin hs' ⟨r, hrk⟩)).mp le_rfl
      dsimp only at hcard_r
      have hcard_prev : (s.filter (· ≤ s.orderEmbOfFin hs ⟨r - 1, by omega⟩)).card ≤ r := by
        by_contra hgt
        rw [not_le] at hgt
        have := (orderEmbOfFin_le_iff hs ⟨r, hrk⟩
          (s.orderEmbOfFin hs ⟨r - 1, by omega⟩)).mpr hgt
        exact not_lt.mpr this (hprev.trans hxy)
      omega
  have hsuffix : ∀ i : Fin k, r < i.1 →
      (insert y (s.erase x)).orderEmbOfFin hs' i = s.orderEmbOfFin hs i := by
    intro i hri
    apply le_antisymm (hle_all i)
    rw [orderEmbOfFin_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    let sy := (insert y (s.erase x)).orderEmbOfFin hs' i
    have hsub : (insert y (s.erase x)).filter (· ≤ sy) ⊆
        insert y ((s.filter (· ≤ sy)).erase x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases Finset.mem_insert.mp hz.1 with hzy | hz'
      · rw [hzy]
        exact Finset.mem_insert_self y _
      · obtain ⟨hzx, hzs⟩ := Finset.mem_erase.mp hz'
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨hzs, hz.2⟩⟩)
    have hcard := Finset.card_le_card hsub
    have hy_not_rhs : y ∉ (s.filter (· ≤ sy)).erase x :=
      fun h ↦ hy (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    rw [Finset.card_insert_of_notMem hy_not_rhs] at hcard
    have hcard_i : i.1 + 1 ≤ ((insert y (s.erase x)).filter (· ≤ sy)).card :=
      (orderEmbOfFin_le_iff hs' i sy).mp le_rfl
    change (s.filter (· ≤ sy)).card < i.1 + 1 at hlt
    by_cases hx_le : x ≤ sy
    · have hx_in : x ∈ s.filter (· ≤ sy) := Finset.mem_filter.mpr ⟨hxmem, hx_le⟩
      rw [Finset.card_erase_of_mem hx_in] at hcard
      have hx_pos : 0 < (s.filter (· ≤ sy)).card := Finset.card_pos.mpr ⟨x, hx_in⟩
      omega
    · have hle_r : (s.filter (· ≤ sy)).card ≤ r := by
        by_contra hgt
        rw [not_le] at hgt
        have hle_x := (orderEmbOfFin_le_iff hs ⟨r, hrk⟩ sy).mpr hgt
        exact hx_le hle_x
      have herase_le : ((s.filter (· ≤ sy)).erase x).card ≤ (s.filter (· ≤ sy)).card :=
        Finset.card_erase_le
      omega
  exact ⟨hprefix, h_at_r, hsuffix⟩

end SortedFinsetHelpers

section UnderclosedClutters

variable {V : Type*}

namespace Clutter

/-- A clutter `C` is **underclosed with respect to a fixed linear order** on `V` if whenever `e
∈ C.circuits` and `f` has the same cardinality as `e`,
the same minimum element as `e`, and `f_i ≤ e_i` in sorted order for every index `i`, we have
`f ∈ C.circuits`. -/
def IsUnderclosedWith [LinearOrder V] (C : Clutter V) : Prop :=
  ∀ ⦃e f : Finset V⦄, e ∈ C.circuits → ∀ (hf : f.card = e.card) (hne : e.Nonempty),
    f.orderEmbOfFin hf ⟨0, Finset.card_pos.mpr hne⟩ =
      e.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hne⟩ →
    (∀ i : Fin e.card, f.orderEmbOfFin hf i ≤ e.orderEmbOfFin rfl i) →
    f ∈ C.circuits

/-- Single-element decrease closure: in a clutter underclosed with respect to a linear order on `V`,
replacing any element `x ∈ e` of a circuit `e` by `y ∉ e` with `min' e < y ≤ x` produces another
circuit. -/
theorem IsUnderclosedWith.replace_mem [LinearOrder V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsUnderclosedWith) {e : Finset V} (he : e ∈ C.circuits) (hne : e.Nonempty)
    {x y : V} (hx : x ∈ e) (hminy : e.min' hne < y) (hyx : y ≤ x) (hy : y ∉ e) :
    insert y (e.erase x) ∈ C.circuits := by
  have hcard : (insert y (e.erase x)).card = e.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hy (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr hne
    omega
  refine hC he hcard hne ?_ (orderEmbOfFin_insert_erase_le rfl hx hy hyx hcard)
  rw [orderEmbOfFin_zero_eq_min', orderEmbOfFin_zero_eq_min']
  apply le_antisymm
  · refine Finset.min'_le _ _ ?_
    have hxmin : e.min' hne ≠ x := (hminy.trans_le hyx).ne
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxmin, Finset.min'_mem e hne⟩)
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hminy.le
    · exact Finset.min'_le e z (Finset.mem_of_mem_erase hz')

/-- Characterization of `IsUnderclosedWith` via single-element decreases `insert y (e.erase x)`. -/
theorem isUnderclosedWith_iff_replace [LinearOrder V] [DecidableEq V] (C : Clutter V) :
    C.IsUnderclosedWith ↔
      ∀ ⦃e : Finset V⦄, e ∈ C.circuits → ∀ (hne : e.Nonempty) {x y : V},
        x ∈ e → e.min' hne < y → y ≤ x → y ∉ e → insert y (e.erase x) ∈ C.circuits := by
  refine ⟨fun hC _ he hne _ _ hx hminy hyx hy ↦ hC.replace_mem he hne hx hminy hyx hy, ?_⟩
  intro hrep e f he hf hne hmin hle
  obtain ⟨k, hk⟩ : ∃ k, e.card = k := ⟨e.card, rfl⟩
  have hfk : f.card = k := hf.trans hk
  have hkpos : 0 < k := hk ▸ Finset.card_pos.mpr hne
  have hmain : ∀ (m : ℕ) (r : ℕ) (e₀ : Finset V) (he₀ : e₀ ∈ C.circuits) (he₀k : e₀.card = k),
      1 ≤ r → r + m = k →
      (∀ i : Fin k, i.1 < r → f.orderEmbOfFin hfk i = e₀.orderEmbOfFin he₀k i) →
      (∀ i : Fin k, f.orderEmbOfFin hfk i ≤ e₀.orderEmbOfFin he₀k i) →
      f ∈ C.circuits := by
    intro m
    induction m with
    | zero =>
      intro r e₀ he₀ he₀k _ hrm hagree _
      have heq : f = e₀ := eq_of_orderEmbOfFin_eq hfk he₀k fun i ↦ hagree i (by omega)
      exact heq ▸ he₀
    | succ m ih =>
      intro r e₀ he₀ he₀k hr1 hrm hagree hle₀
      have hrk : r < k := by omega
      let idx : Fin k := ⟨r, hrk⟩
      let y := f.orderEmbOfFin hfk idx
      let x := e₀.orderEmbOfFin he₀k idx
      rcases eq_or_ne y x with hyx | hyx
      · refine ih (r + 1) e₀ he₀ he₀k (by omega) (by omega) (fun i hi ↦ ?_) hle₀
        by_cases hir : i.1 < r
        · exact hagree i hir
        · have hi_lt : i.1 < r + 1 := hi
          have hidx : i = idx := Fin.ext (show i.1 = r by omega)
          exact hidx ▸ hyx
      · have hylt : y < x := lt_of_le_of_ne (hle₀ idx) hyx
        have hr1_lt_k : r - 1 < k := by omega
        have hr1_lt_r : r - 1 < r := by omega
        have hprev : e₀.orderEmbOfFin he₀k ⟨r - 1, hr1_lt_k⟩ < y := by
          rw [← hagree ⟨r - 1, hr1_lt_k⟩ hr1_lt_r]
          exact (f.orderEmbOfFin hfk).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hr1_lt_r)
        have hy_notMem : y ∉ e₀ := notMem_of_between_orderEmbOfFin he₀k hr1 hrk hprev hylt
        have he₀ne : e₀.Nonempty := Finset.card_pos.mp (he₀k ▸ hkpos)
        have hminy : e₀.min' he₀ne < y := by
          rw [← orderEmbOfFin_zero_eq_min' he₀k hkpos]
          have h0le : (⟨0, hkpos⟩ : Fin k) ≤ ⟨r - 1, hr1_lt_k⟩ := Fin.mk_le_mk.mpr (Nat.zero_le _)
          exact ((e₀.orderEmbOfFin he₀k).monotone h0le).trans_lt hprev
        have he'_mem : insert y (e₀.erase x) ∈ C.circuits :=
          hrep he₀ he₀ne (Finset.orderEmbOfFin_mem e₀ he₀k idx) hminy hylt.le hy_notMem
        have he'k : (insert y (e₀.erase x)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hy_notMem (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem e₀ he₀k idx), he₀k]
          omega
        have hstep := orderEmbOfFin_insert_erase_step he₀k hr1 hrk hprev hylt he'k
        refine ih (r + 1) (insert y (e₀.erase x)) he'_mem he'k (by omega) (by omega)
          (fun i hi ↦ ?_) (fun i ↦ ?_)
        · by_cases hir : i.1 < r
          · rw [hstep.1 i hir]
            exact hagree i hir
          · have hi_lt : i.1 < r + 1 := hi
            have hidx : i = idx := Fin.ext (show i.1 = r by omega)
            subst hidx
            exact hstep.2.1.symm
        · by_cases hir : i.1 < r
          · rw [hstep.1 i hir, ← hagree i hir]
          · by_cases hidx : i.1 = r
            · have hi_eq : i = idx := Fin.ext hidx
              subst hi_eq
              exact hstep.2.1.ge
            · rw [hstep.2.2 i (by omega)]
              exact hle₀ i
  subst hk
  refine hmain (e.card - 1) 1 e he rfl le_rfl (by omega) (fun i hi ↦ ?_) hle
  have hi_lt : i.1 < 1 := hi
  have hi0 : i = ⟨0, hkpos⟩ := Fin.ext (show i.1 = 0 by omega)
  subst hi0
  exact hmin

/-- A clutter `C` is **underclosed** if there exists a linear ordering
of `V` with respect to which `C` is underclosed. -/
def IsUnderclosed (C : Clutter V) : Prop :=
  ∃ (inst : LinearOrder V), @IsUnderclosedWith V inst C

private lemma isUnderclosedWith_min_card_le [LinearOrder V] {C : Clutter V}
    (hC : C.IsUnderclosedWith) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ C.circuits) (he₂ : e₂ ∈ C.circuits)
    (hne₁ : e₁.Nonempty) (hne₂ : e₂.Nonempty) (hmin : e₁.min' hne₁ = e₂.min' hne₂) :
    e₁.card ≤ e₂.card := by
  classical
  by_contra hlt_cards
  rw [not_le] at hlt_cards
  let m := e₁.min' hne₁
  let S := (e₁ ∪ e₂).filter fun x : V ↦ m ≤ x
  have he₁S : e₁ ⊆ S := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx, Finset.min'_le _ _ hx⟩
  have he₂S : e₂ ⊆ S := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, hmin.trans_le (Finset.min'_le _ _ hx)⟩
  obtain ⟨kS, hkS⟩ : ∃ kS, S.card = kS := ⟨S.card, rfl⟩
  have hk₁le : e₁.card ≤ kS := hkS ▸ Finset.card_le_card he₁S
  have hk₂le : e₂.card ≤ kS := hkS ▸ Finset.card_le_card he₂S
  have hk₁pos : 0 < e₁.card := Finset.card_pos.mpr hne₁
  have hk₂pos : 0 < e₂.card := Finset.card_pos.mpr hne₂
  let initSet : ℕ → Finset V := fun r ↦
    (Finset.univ.filter fun i : Fin kS ↦ i.1 < r).image (fun i ↦ S.orderEmbOfFin hkS i)
  have hinit_card : ∀ {r : ℕ} (hr : r ≤ kS), (initSet r).card = r := by
    intro r hr
    rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hkS).injective, card_filter_fin_lt r hr]
  have hinit_emb : ∀ {r : ℕ} (hr : r ≤ kS) (j : Fin r),
      (initSet r).orderEmbOfFin (hinit_card hr) j = S.orderEmbOfFin hkS ⟨j.1, by omega⟩ := by
    intro r hr j
    apply le_antisymm
    · rw [orderEmbOfFin_le_iff]
      have hsub : (Finset.univ.filter fun a : Fin r ↦ a ≤ j).image
          (fun a : Fin r ↦ S.orderEmbOfFin hkS ⟨a.1, by omega⟩) ⊆
          (initSet r).filter (· ≤ S.orderEmbOfFin hkS ⟨j.1, by omega⟩) := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        have haj : a ≤ j := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨a.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩, ?_⟩
        exact (S.orderEmbOfFin hkS).monotone (Fin.mk_le_mk.mpr haj)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        Fin.ext (Fin.mk.inj ((S.orderEmbOfFin hkS).injective h))), card_filter_fin_le j] at hcard
      omega
    · by_contra hlt
      rw [not_le] at hlt
      have hsub : (initSet r).filter
          (· ≤ (initSet r).orderEmbOfFin (hinit_card hr) j) ⊆
          (Finset.univ.filter fun a : Fin r ↦ a.1 < j.1).image
            (fun a : Fin r ↦ S.orderEmbOfFin hkS ⟨a.1, by omega⟩) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz.1
        have hir : i.1 < r := (Finset.mem_filter.mp hi).2
        have hilt : i < ⟨j.1, by omega⟩ :=
          (S.orderEmbOfFin hkS).lt_iff_lt.mp (hz.2.trans_lt hlt)
        exact Finset.mem_image.mpr ⟨⟨i.1, hir⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        Fin.ext (Fin.mk.inj ((S.orderEmbOfFin hkS).injective h))),
        card_filter_fin_lt j.1 j.2.le] at hcard
      have hcard_j := (orderEmbOfFin_le_iff (hinit_card hr) j
        ((initSet r).orderEmbOfFin (hinit_card hr) j)).mp le_rfl
      omega
  have hg₁_mem : initSet e₁.card ∈ C.circuits := by
    refine hC he₁ (hinit_card hk₁le) hne₁ ?_ (fun j ↦ ?_)
    · rw [hinit_emb hk₁le ⟨0, hk₁pos⟩, orderEmbOfFin_zero_eq_min' hkS (by omega),
        orderEmbOfFin_zero_eq_min' rfl hk₁pos]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.min'_mem e₁ hne₁), le_rfl⟩)
      · exact Finset.le_min' _ _ _ fun z hz ↦ (Finset.mem_filter.mp hz).2
    · rw [hinit_emb hk₁le j]
      exact orderEmbOfFin_le_of_subset rfl hkS he₁S j (by omega)
  have hg₂_mem : initSet e₂.card ∈ C.circuits := by
    refine hC he₂ (hinit_card hk₂le) hne₂ ?_ (fun j ↦ ?_)
    · rw [hinit_emb hk₂le ⟨0, hk₂pos⟩, orderEmbOfFin_zero_eq_min' hkS (by omega),
        orderEmbOfFin_zero_eq_min' rfl hk₂pos]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.min'_mem e₂ hne₂), hmin.le⟩)
      · exact Finset.le_min' _ _ _ fun z hz ↦ hmin ▸ (Finset.mem_filter.mp hz).2
    · rw [hinit_emb hk₂le j]
      exact orderEmbOfFin_le_of_subset rfl hkS he₂S j (by omega)
  have hsub : initSet e₂.card ⊆ initSet e₁.card := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hir : i.1 < e₂.card := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have heq := C.eq_of_subset hg₂_mem hg₁_mem hsub
  have hcards := congrArg Finset.card heq
  rw [hinit_card hk₂le, hinit_card hk₁le] at hcards
  omega

/-- **Minimum-vertex cardinality lemma**: in a clutter underclosed with
respect to a linear order on `V`, two circuits sharing the same minimum element must have the same
cardinality. -/
theorem IsUnderclosedWith.min_card_eq [LinearOrder V] {C : Clutter V}
    (hC : C.IsUnderclosedWith) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ C.circuits) (he₂ : e₂ ∈ C.circuits)
    (hne₁ : e₁.Nonempty) (hne₂ : e₂.Nonempty) (hmin : e₁.min' hne₁ = e₂.min' hne₂) :
    e₁.card = e₂.card :=
  le_antisymm (isUnderclosedWith_min_card_le hC he₁ he₂ hne₁ hne₂ hmin)
    (isUnderclosedWith_min_card_le hC he₂ he₁ hne₂ hne₁ hmin.symm)

/-- In an underclosed clutter on an `[OrderBot V]` vertex type, the minimum vertex `⊥` cannot
belong to circuits of different cardinalities. -/
theorem IsUnderclosedWith.bot_mem_card_eq [LinearOrder V] [OrderBot V] {C : Clutter V}
    (hC : C.IsUnderclosedWith) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ C.circuits) (he₂ : e₂ ∈ C.circuits)
    (hb₁ : ⊥ ∈ e₁) (hb₂ : ⊥ ∈ e₂) :
    e₁.card = e₂.card := by
  have hne₁ : e₁.Nonempty := ⟨⊥, hb₁⟩
  have hne₂ : e₂.Nonempty := ⟨⊥, hb₂⟩
  have hm₁ : e₁.min' hne₁ = ⊥ := le_antisymm (Finset.min'_le _ _ hb₁) bot_le
  have hm₂ : e₂.min' hne₂ = ⊥ := le_antisymm (Finset.min'_le _ _ hb₂) bot_le
  exact hC.min_card_eq he₁ he₂ hne₁ hne₂ (hm₁.trans hm₂.symm)

/-- A clutter `C` is **underclosed on `W : Finset V`** with respect to a fixed linear order on
`V` if whenever `e ∈ C.circuits` and `f ⊆ W` has the same
cardinality and minimum element as `e` and satisfies `f_i ≤ e_i` in sorted order for every index
`i`, we have `f ∈ C.circuits`. -/
def IsUnderclosedOn [LinearOrder V] (W : Finset V) (C : Clutter V) : Prop :=
  ∀ ⦃e f : Finset V⦄, e ∈ C.circuits → ∀ (hf : f.card = e.card) (hne : e.Nonempty),
    f.orderEmbOfFin hf ⟨0, Finset.card_pos.mpr hne⟩ =
      e.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hne⟩ →
    (∀ i : Fin e.card, f.orderEmbOfFin hf i ≤ e.orderEmbOfFin rfl i) →
    f ⊆ W → f ∈ C.circuits

/-- `IsUnderclosedWith C` is `IsUnderclosedOn Finset.univ C`. -/
theorem isUnderclosedWith_iff_isUnderclosedOn_univ [LinearOrder V] [Fintype V] (C : Clutter V) :
    C.IsUnderclosedWith ↔ C.IsUnderclosedOn Finset.univ :=
  ⟨fun hC _ _ he hf hne hmin hle _ ↦ hC he hf hne hmin hle,
   fun hC _ _ he hf hne hmin hle ↦ hC he hf hne hmin hle (Finset.subset_univ _)⟩

/-- Vertex deletion preserves `IsUnderclosedOn` on `W.erase v` (Section 4, line 479). -/
theorem IsUnderclosedOn.del [LinearOrder V] [DecidableEq V] {W : Finset V} {C : Clutter V}
    (hC : C.IsUnderclosedOn W) (v : V) : (C.del v).IsUnderclosedOn (W.erase v) := by
  intro e f he hf hne hmin hle hfW
  rw [mem_del_circuits] at he ⊢
  refine ⟨hC he.1 hf hne hmin hle (hfW.trans (Finset.erase_subset v W)), fun hvf ↦ ?_⟩
  exact Finset.notMem_erase v W (hfW hvf)

/-- Restricts `C.del v` to the compressed vertex type `{x : V // x ≠ v}` (`V \ {v}`). -/
noncomputable def delSubtype [DecidableEq V] (C : Clutter V) (v : V) :
    Clutter {x : V // x ≠ v} where
  circuits := (C.del v).circuits.preimage (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
    (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn
  antichain := by
    intro e₁ he₁ e₂ he₂ hne hsub
    simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at he₁ he₂
    have heq := C.del v |>.eq_of_subset he₁ he₂ (Finset.map_subset_map.mpr hsub)
    exact hne ((Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩) heq)

/-- Membership in `(C.delSubtype v).circuits`. -/
@[simp, grind =]
theorem mem_delSubtype_circuits [DecidableEq V] {C : Clutter V} {v : V}
    {e : Finset {x : V // x ≠ v}} :
    e ∈ (C.delSubtype v).circuits ↔ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ C.circuits := by
  simp only [delSubtype, Finset.mem_preimage, mem_del_circuits, and_iff_left_iff_imp]
  intro _ hmem
  obtain ⟨x, _, hxv⟩ := Finset.mem_map.mp hmem
  exact x.2 hxv

/-- Vertex deletion preserves `IsUnderclosedWith` under the compressed vertex ordering on
`{x : V // x ≠ v}` (Section 4, line 479). -/
theorem IsUnderclosedWith.delSubtype [LinearOrder V] [DecidableEq V] {C : Clutter V}
    (hC : C.IsUnderclosedWith) (v : V) : (C.delSubtype v).IsUnderclosedWith := by
  intro e f he hf hne hmin hle
  rw [mem_delSubtype_circuits] at he ⊢
  let emb : {x : V // x ≠ v} ↪o V :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  have hemap_card : (e.map emb.toEmbedding).card = e.card := Finset.card_map _
  have hfmap_card : (f.map emb.toEmbedding).card = e.card := by
    rw [Finset.card_map, hf]
  have hemap_ne : (e.map emb.toEmbedding).Nonempty := Finset.map_nonempty.mpr hne
  have hord_map : ∀ (s : Finset {x : V // x ≠ v}) (hs : s.card = e.card)
      (hsmap : (s.map emb.toEmbedding).card = e.card) (i : Fin e.card),
      (s.map emb.toEmbedding).orderEmbOfFin hsmap i = emb (s.orderEmbOfFin hs i) := by
    intro s hs hsmap i
    apply le_antisymm
    · rw [orderEmbOfFin_le_iff]
      have hsub : (Finset.univ.filter fun a : Fin e.card ↦ a ≤ i).image
          (fun a : Fin e.card ↦ emb (s.orderEmbOfFin hs a)) ⊆
          (s.map emb.toEmbedding).filter (· ≤ emb (s.orderEmbOfFin hs i)) := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
          ⟨s.orderEmbOfFin hs a, Finset.orderEmbOfFin_mem s hs a, rfl⟩, ?_⟩
        exact emb.monotone ((s.orderEmbOfFin hs).monotone (Finset.mem_filter.mp ha).2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        (s.orderEmbOfFin hs).injective (emb.injective h)), card_filter_fin_le i] at hcard
      omega
    · by_contra hlt
      rw [not_le] at hlt
      have hsub : (s.map emb.toEmbedding).filter
          (· ≤ (s.map emb.toEmbedding).orderEmbOfFin hsmap i) ⊆
          (Finset.univ.filter fun a : Fin e.card ↦ a.1 < i.1).image
            (fun a : Fin e.card ↦ emb (s.orderEmbOfFin hs a)) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz.1
        have hmem : y ∈ Set.range (s.orderEmbOfFin hs) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨a, rfl⟩ := hmem
        have haj : a < i := (s.orderEmbOfFin hs).lt_iff_lt.mp
          (emb.lt_iff_lt.mp (hz.2.trans_lt hlt))
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haj⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        (s.orderEmbOfFin hs).injective (emb.injective h)),
        card_filter_fin_lt i.1 i.2.le] at hcard
      have hcard_j := (orderEmbOfFin_le_iff hsmap i
        ((s.map emb.toEmbedding).orderEmbOfFin hsmap i)).mp le_rfl
      omega
  have hfmap_card' : (f.map emb.toEmbedding).card = (e.map emb.toEmbedding).card :=
    hfmap_card.trans hemap_card.symm
  refine hC he hfmap_card' hemap_ne ?_ (fun i ↦ ?_)
  · have hi0 : (⟨0, Finset.card_pos.mpr hemap_ne⟩ : Fin (e.map emb.toEmbedding).card) =
        Fin.cast hemap_card.symm ⟨0, Finset.card_pos.mpr hne⟩ := by
      ext; rfl
    rw [hi0]
    have h0f : (f.map emb.toEmbedding).orderEmbOfFin hfmap_card'
        (Fin.cast hemap_card.symm ⟨0, Finset.card_pos.mpr hne⟩) =
        (f.map emb.toEmbedding).orderEmbOfFin hfmap_card ⟨0, Finset.card_pos.mpr hne⟩ := by
      rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
    have h0e : (e.map emb.toEmbedding).orderEmbOfFin rfl
        (Fin.cast hemap_card.symm ⟨0, Finset.card_pos.mpr hne⟩) =
        (e.map emb.toEmbedding).orderEmbOfFin hemap_card ⟨0, Finset.card_pos.mpr hne⟩ := by
      rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
    rw [h0f, h0e, hord_map f hf hfmap_card ⟨0, Finset.card_pos.mpr hne⟩,
      hord_map e rfl hemap_card ⟨0, Finset.card_pos.mpr hne⟩, hmin]
  · let j : Fin e.card := Fin.cast hemap_card i
    have h1 : (f.map emb.toEmbedding).orderEmbOfFin hfmap_card' i =
        (f.map emb.toEmbedding).orderEmbOfFin hfmap_card j := by
      rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
    have h2 : (e.map emb.toEmbedding).orderEmbOfFin rfl i =
        (e.map emb.toEmbedding).orderEmbOfFin hemap_card j := by
      rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
    rw [h1, h2, hord_map f hf hfmap_card j, hord_map e rfl hemap_card j]
    exact emb.monotone (hle j)

/-- Vertex deletion preserves `IsUnderclosed` (Section 4, line 479). -/
theorem IsUnderclosed.delSubtype [DecidableEq V] {C : Clutter V}
    (hC : C.IsUnderclosed) (v : V) : (C.delSubtype v).IsUnderclosed := by
  obtain ⟨inst, hinst⟩ := hC
  exact ⟨@Subtype.instLinearOrder V inst (· ≠ v),
    @IsUnderclosedWith.delSubtype V inst _ C hinst v⟩

end Clutter

end UnderclosedClutters

section CointervalClutters

variable {V : Type*}

/-- The **`i`-layer** `\mathcal{C}^i` of a `(k + 1)`-uniform hypergraph `H` on a linearly ordered
vertex type `V`, consisting of the `k`-element sets `e \ {i}` for circuits `e ∈ H.edges` whose
minimum element is `i`. -/
def layer [LinearOrder V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph (k + 1) V) (i : V) : TauCeti.UniformHypergraph k V where
  edges :=
    (H.edges.filter fun e ↦ ∃ h : e.Nonempty, e.min' h = i).image (fun e ↦ e.erase i)
  edge_card := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨heH, hne, hmin⟩ := Finset.mem_filter.mp he
    rw [Finset.card_erase_of_mem (hmin ▸ Finset.min'_mem e hne), H.edge_card e heH]
    omega

/-- Membership characterization for `(layer H i).edges`: `e'` is a circuit of the `i`-layer iff
every element of `e'` is strictly greater than `i` and `insert i e' ∈ H.edges`. -/
@[simp, grind =]
theorem mem_layer_edges [LinearOrder V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph (k + 1) V} {i : V} {e' : Finset V} :
    e' ∈ (layer H i).edges ↔ (∀ x ∈ e', i < x) ∧ insert i e' ∈ H.edges := by
  simp only [layer, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heH, hne, hmin⟩, rfl⟩
    have himem : i ∈ e := hmin ▸ Finset.min'_mem e hne
    refine ⟨fun x hx ↦ ?_, by rwa [Finset.insert_erase himem]⟩
    have hne_xi : x ≠ i := Finset.ne_of_mem_erase hx
    have hle_ix : i ≤ x := hmin ▸ Finset.min'_le e x (Finset.mem_of_mem_erase hx)
    exact lt_of_le_of_ne hle_ix hne_xi.symm
  · rintro ⟨hgt, hins⟩
    have hnotMem : i ∉ e' := fun hi ↦ lt_irrefl i (hgt i hi)
    have hne : (insert i e').Nonempty := Finset.insert_nonempty i e'
    have hmin : (insert i e').min' hne = i := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self i e'))
      refine Finset.le_min' _ hne _ fun z hz ↦ ?_
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact le_rfl
      · exact (hgt z hz').le
    exact ⟨insert i e', ⟨hins, hne, hmin⟩, Finset.erase_insert hnotMem⟩

/-- Recursive predicate defining **cointerval** `k`-uniform clutters restricted to a vertex
subset `S : Finset V`. -/
def IsCointervalOn [LinearOrder V] [DecidableEq V] (S : Finset V) :
    ∀ {k : ℕ}, TauCeti.UniformHypergraph k V → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, H =>
    (∀ i ∈ S, IsCointervalOn (S.filter (i < ·)) (layer H i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i < j → (layer H j).edges ⊆ (layer H i).edges)

/-- A `k`-uniform clutter `H` on a finite linearly ordered vertex type `V` is **cointerval** if
it satisfies `IsCointervalOn Finset.univ H`. -/
def IsCointerval [LinearOrder V] [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) : Prop :=
  IsCointervalOn Finset.univ H

/-- Single-element downward shift characterization of `IsCointervalOn S H` for hypergraphs
supported on `S`. -/
theorem isCointervalOn_iff_shift [LinearOrder V] [DecidableEq V] {S : Finset V} {k : ℕ}
    {H : TauCeti.UniformHypergraph k V} (hsupp : ∀ e ∈ H.edges, e ⊆ S) :
    IsCointervalOn S H ↔
      ∀ ⦃e : Finset V⦄, e ∈ H.edges → ∀ (hne : e.Nonempty) {x y : V},
        x ∈ e → y ∈ S → y ≤ x → x < e.max' hne → y ∉ e →
        insert y (e.erase x) ∈ H.edges := by
  induction k generalizing S with
  | zero =>
    simp only [IsCointervalOn, true_iff]
    intro e he hne
    have := H.edge_card e he
    have := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [IsCointervalOn, true_iff]
      intro e he hne x y hx _ hyx hxmax _
      have hc := H.edge_card e he
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      have hxa : x = a := Finset.mem_singleton.mp (ha ▸ hx)
      have hmax_eq : e.max' hne = x := by
        apply le_antisymm _ (Finset.le_max' e x hx)
        refine Finset.max'_le e hne x fun z hz ↦ ?_
        rw [hxa]
        exact (Finset.mem_singleton.mp (ha ▸ hz)).le
      exact absurd (hmax_eq ▸ hxmax) (lt_irrefl x)
    | succ k =>
      rw [IsCointervalOn]
      have hsupp_layer : ∀ i : V, ∀ e' ∈ (layer H i).edges, e' ⊆ S.filter (i < ·) := by
        intro i e' he'
        rw [mem_layer_edges] at he'
        intro z hz
        exact Finset.mem_filter.mpr ⟨hsupp _ he'.2 (Finset.mem_insert_of_mem hz), he'.1 z hz⟩
      simp_rw [ih (hsupp_layer _)]
      constructor
      · rintro ⟨hrec, hsub⟩ e he hne x y hx hyS hyx hxmax hy_notMem
        let m := e.min' hne
        have hmS : m ∈ S := hsupp e he (Finset.min'_mem e hne)
        have herase_mem : e.erase m ∈ (layer H m).edges := by
          rw [mem_layer_edges]
          refine ⟨fun z hz ↦ ?_, by rwa [Finset.insert_erase (Finset.min'_mem e hne)]⟩
          exact lt_of_le_of_ne (Finset.min'_le e z (Finset.mem_of_mem_erase hz))
            (Finset.ne_of_mem_erase hz).symm
        have herase_ne : (e.erase m).Nonempty := by
          have hc := (layer H m).edge_card (e.erase m) herase_mem
          exact Finset.card_pos.mp (by omega)
        have herase_max : (e.erase m).max' herase_ne = e.max' hne := by
          apply le_antisymm
          · exact Finset.max'_le _ herase_ne _ fun z hz ↦
              Finset.le_max' e z (Finset.mem_of_mem_erase hz)
          · have hmax_ne_m : e.max' hne ≠ m :=
              ((Finset.min'_le e x hx).trans_lt hxmax).ne'
            exact Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hmax_ne_m, Finset.max'_mem e hne⟩)
        have hmx : m ≤ x := Finset.min'_le e x hx
        rcases eq_or_lt_of_le hmx with hmx_eq | hmx_lt
        · have hy_lt_m : y < m := hmx_eq ▸ lt_of_le_of_ne hyx (fun h ↦ hy_notMem (h ▸ hx))
          have hsub_ym := hsub y hyS m hmS hy_lt_m herase_mem
          rw [mem_layer_edges] at hsub_ym
          rw [hmx_eq] at hsub_ym
          exact hsub_ym.2
        · have hy_lt_x : y < x := lt_of_le_of_ne hyx (fun h ↦ hy_notMem (h ▸ hx))
          rcases lt_trichotomy y m with hy_lt_m | rfl | hm_lt_y
          · have h1 := hsub y hyS m hmS hy_lt_m herase_mem
            have h2 := hrec y hyS h1 herase_ne
              (Finset.mem_erase.mpr ⟨hmx_lt.ne', hx⟩)
              (Finset.mem_filter.mpr ⟨hmS, hy_lt_m⟩)
              hmx_lt.le (herase_max.symm ▸ hxmax) (Finset.notMem_erase m e)
            rw [mem_layer_edges] at h2
            have heq : insert y (insert m ((e.erase m).erase x)) = insert y (e.erase x) := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_erase]
              rcases eq_or_ne z m with rfl | hzm
              · exact ⟨fun _ ↦ Or.inr ⟨hmx_lt.ne, Finset.min'_mem e hne⟩,
                  fun _ ↦ Or.inr (Or.inl rfl)⟩
              · rcases eq_or_ne z x with rfl | hzx
                · simp [hzm]
                · simp [hzm, hzx]
            have h2' := h2.2
            rwa [heq] at h2'
          · exact absurd (Finset.min'_mem e hne) hy_notMem
          · have h2 := hrec m hmS herase_mem herase_ne
              (Finset.mem_erase.mpr ⟨hmx_lt.ne', hx⟩)
              (Finset.mem_filter.mpr ⟨hyS, hm_lt_y⟩)
              hy_lt_x.le (herase_max.symm ▸ hxmax)
              (fun h ↦ hy_notMem (Finset.mem_of_mem_erase h))
            rw [mem_layer_edges] at h2
            have heq : insert m (insert y ((e.erase m).erase x)) = insert y (e.erase x) := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_erase]
              rcases eq_or_ne z m with rfl | hzm
              · exact ⟨fun _ ↦ Or.inr ⟨hmx_lt.ne, Finset.min'_mem e hne⟩, fun _ ↦ Or.inl rfl⟩
              · rcases eq_or_ne z x with rfl | hzx
                · simp [hzm]
                · simp [hzm, hzx]
            have h2' := h2.2
            rwa [heq] at h2'
      · intro hshift
        refine ⟨fun i hiS e' he' hne' x y hx' hyS' hyx hxmax' hy_notMem' ↦ ?_,
          fun i hiS j hjS hij e' he' ↦ ?_⟩
        · rw [mem_layer_edges] at he' ⊢
          rw [Finset.mem_filter] at hyS'
          have hne_ins : (insert i e').Nonempty := Finset.insert_nonempty i e'
          have hmax_ins : (insert i e').max' hne_ins = e'.max' hne' := by
            apply le_antisymm
            · refine Finset.max'_le _ hne_ins _ fun z hz ↦ ?_
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact (hyS'.2.trans_le (hyx.trans (Finset.le_max' e' x hx'))).le
              · exact Finset.le_max' e' z hz'
            · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.max'_mem e' hne'))
          have h1 := hshift he'.2 hne_ins (Finset.mem_insert_of_mem hx') hyS'.1 hyx
            (hmax_ins.symm ▸ hxmax') (by
              simp only [Finset.mem_insert, not_or]
              exact ⟨hyS'.2.ne', hy_notMem'⟩)
          have hxi : x ≠ i := (he'.1 x hx').ne'
          have heq : insert y ((insert i e').erase x) = insert i (insert y (e'.erase x)) := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_erase]
            rcases eq_or_ne z i with rfl | hzi
            · simp [hxi.symm]
            · rcases eq_or_ne z x with rfl | hzx
              · simp [hzi]
              · simp [hzi, hzx]
          rw [heq] at h1
          refine ⟨fun z hz ↦ ?_, h1⟩
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hyS'.2
          · exact he'.1 z (Finset.mem_of_mem_erase hz')
        · rw [mem_layer_edges] at he' ⊢
          have hne_j : (insert j e').Nonempty := Finset.insert_nonempty j e'
          have he'_ne : e'.Nonempty := by
            have hc := (layer H j).edge_card e' (mem_layer_edges.mpr he')
            exact Finset.card_pos.mp (by omega)
          have hmax_j : j < (insert j e').max' hne_j := by
            obtain ⟨z, hz⟩ := he'_ne
            exact (he'.1 z hz).trans_le
              (Finset.le_max' _ _ (Finset.mem_insert_of_mem hz))
          have hi_notMem : i ∉ insert j e' := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hij.ne, fun hi ↦ lt_irrefl i (hij.trans (he'.1 i hi))⟩
          have h1 := hshift he'.2 hne_j (Finset.mem_insert_self j e') hiS hij.le hmax_j hi_notMem
          rw [Finset.erase_insert (fun hj ↦ lt_irrefl j (he'.1 j hj))] at h1
          exact ⟨fun z hz ↦ hij.trans (he'.1 z hz), h1⟩

/-- Order-reversing embedding `V ↪ Vᵒᵈ`. -/
def toDualEmb (V : Type*) : V ↪ Vᵒᵈ :=
  ⟨OrderDual.toDual, OrderDual.toDual.injective⟩

/-- Order-reversing embedding `Vᵒᵈ ↪ V`. -/
def ofDualEmb (V : Type*) : Vᵒᵈ ↪ V :=
  ⟨OrderDual.ofDual, OrderDual.ofDual.injective⟩

private theorem map_ofDual_toDual {V : Type*} (s : Finset V) :
    (s.map (toDualEmb V)).map (ofDualEmb V) = s := by
  ext x
  simp [toDualEmb, ofDualEmb]

private theorem map_toDual_ofDual {V : Type*} (s : Finset Vᵒᵈ) :
    (s.map (ofDualEmb V)).map (toDualEmb V) = s := by
  ext x
  simp [toDualEmb, ofDualEmb]

/-- Re-indexes the complement `compl H` of a `k`-uniform clutter onto the dual vertex type `Vᵒᵈ`
equipped with the reverse linear order. -/
def complDual [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    TauCeti.UniformHypergraph k Vᵒᵈ where
  edges := (compl H).edges.image (Finset.map (toDualEmb V))
  edge_card := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    rw [Finset.card_map, (mem_compl_edges.mp he).1]

/-- Membership characterization for `(complDual H).edges`. -/
@[simp, grind =]
theorem mem_complDual_edges [Fintype V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph k V} {g : Finset Vᵒᵈ} :
    g ∈ (complDual H).edges ↔ g.card = k ∧ g.map (ofDualEmb V) ∉ H.edges := by
  simp only [complDual, Finset.mem_image, mem_compl_edges]
  constructor
  · rintro ⟨e, ⟨hecard, henot⟩, rfl⟩
    rw [Finset.card_map, map_ofDual_toDual]
    exact ⟨hecard, henot⟩
  · rintro ⟨hgcard, hgnot⟩
    refine ⟨g.map (ofDualEmb V), ⟨(Finset.card_map _).trans hgcard, hgnot⟩, map_toDual_ofDual g⟩

/-- **Complementation duality**: a `k`-uniform clutter `H` on a finite
linearly ordered vertex type `V` is cointerval if and only if its complement `compl H` (re-indexed
onto `Vᵒᵈ`) is underclosed with respect to the reverse vertex ordering. -/
theorem isCointerval_iff_isUnderclosedWith_compl [LinearOrder V] [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    IsCointerval H ↔ @Clutter.IsUnderclosedWith Vᵒᵈ _ (toClutter (complDual H)) := by
  rw [IsCointerval, isCointervalOn_iff_shift (fun _ _ ↦ Finset.subset_univ _),
    @Clutter.isUnderclosedWith_iff_replace Vᵒᵈ _ _]
  simp only [mem_toClutter_circuits, mem_complDual_edges]
  constructor
  · intro hshift g ⟨hgcard, hgnot⟩ hgne x y hx hminy hyx hy_notMem
    let g₀ : Finset V := g.map (ofDualEmb V)
    let x₀ : V := OrderDual.ofDual x
    let y₀ : V := OrderDual.ofDual y
    have hx₀ : x₀ ∈ g₀ := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hy₀_not : y₀ ∉ g₀ := by
      intro hmem
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hmem
      exact hy_notMem ((OrderDual.ofDual.injective hzy) ▸ hz)
    have hxy₀ : x₀ ≤ y₀ := hyx
    have hcard_ins : (insert y (g.erase x)).card = k := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hy_notMem (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx, hgcard]
      have hpos : 0 < g.card := Finset.card_pos.mpr hgne
      omega
    let ins₀ : Finset V := insert y₀ (g₀.erase x₀)
    have hins₀_eq : (insert y (g.erase x)).map (ofDualEmb V) = ins₀ := by
      ext z
      simp only [ins₀, g₀, x₀, y₀, ofDualEmb, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, (rfl | ⟨hwx, hwg⟩), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h ↦ hwx (OrderDual.ofDual.injective h), w, hwg, rfl⟩
      · rintro (hzy | ⟨hzx, w, hwg, rfl⟩)
        · exact ⟨y, Or.inl rfl, hzy.symm⟩
        · exact ⟨w, Or.inr ⟨fun h ↦ hzx (congrArg OrderDual.ofDual h), hwg⟩, rfl⟩
    refine ⟨hcard_ins, fun hins ↦ hgnot ?_⟩
    rw [hins₀_eq] at hins
    have hins_ne : ins₀.Nonempty := Finset.insert_nonempty y₀ _
    have g₀ne : g₀.Nonempty := Finset.map_nonempty.mpr hgne
    have hg₀_max : y₀ < g₀.max' g₀ne := by
      have hmin_eq : @Finset.min' Vᵒᵈ _ g hgne = OrderDual.toDual (g₀.max' g₀ne) := by
        apply le_antisymm
        · refine Finset.min'_le _ _ ?_
          obtain ⟨w, hw, hwm⟩ := Finset.mem_map.mp (Finset.max'_mem g₀ g₀ne)
          have hw_eq : w = OrderDual.toDual (g₀.max' g₀ne) := OrderDual.ofDual.injective hwm
          exact hw_eq ▸ hw
        · refine Finset.le_min' _ hgne _ fun w hw ↦ ?_
          exact Finset.le_max' g₀ (OrderDual.ofDual w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
      change OrderDual.ofDual y < OrderDual.ofDual (@Finset.min' Vᵒᵈ _ g hgne) at hminy
      rw [hmin_eq, OrderDual.ofDual_toDual] at hminy
      exact hminy
    have hmax_in : g₀.max' g₀ne ∈ ins₀ := by
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.max'_mem g₀ g₀ne⟩)
      exact (hxy₀.trans_lt hg₀_max).ne'
    have hmax_lt : y₀ < ins₀.max' hins_ne :=
      hg₀_max.trans_le (Finset.le_max' _ _ hmax_in)
    have hback := hshift hins hins_ne (Finset.mem_insert_self y₀ _) (Finset.mem_univ x₀)
      hxy₀ hmax_lt (fun h ↦ by
        rcases Finset.mem_insert.mp h with hxy | hxmem
        · exact hy₀_not (hxy ▸ hx₀)
        · exact (Finset.mem_erase.mp hxmem).1 rfl)
    have hy₀_not_er : y₀ ∉ g₀.erase x₀ := fun h ↦ hy₀_not (Finset.mem_of_mem_erase h)
    have heq : insert x₀ (ins₀.erase y₀) = g₀ := by
      simp only [ins₀]
      rw [Finset.erase_insert hy₀_not_er, Finset.insert_erase hx₀]
    rwa [heq] at hback
  · intro hrep e he hne x y hx _ hyx hxmax hy_notMem
    by_contra hnot
    have hcard_ins : (insert y (e.erase x)).card = k := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hy_notMem (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx, H.edge_card e he]
      have hpos := Finset.card_pos.mpr hne
      rw [H.edge_card e he] at hpos
      omega
    have hins_ne : (insert y (e.erase x)).Nonempty := Finset.insert_nonempty y _
    have hmax_eq : (insert y (e.erase x)).max' hins_ne = e.max' hne := by
      apply le_antisymm
      · refine Finset.max'_le _ hins_ne _ fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hyx.trans (Finset.le_max' e x hx)
        · exact Finset.le_max' e z (Finset.mem_of_mem_erase hz')
      · have hmax_ne_x : e.max' hne ≠ x := hxmax.ne'
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hmax_ne_x, Finset.max'_mem e hne⟩))
    let insDual : Finset Vᵒᵈ := (insert y (e.erase x)).map (toDualEmb V)
    have hins_compl : insDual.card = k ∧ insDual.map (ofDualEmb V) ∉ H.edges := by
      rw [Finset.card_map, map_ofDual_toDual]
      exact ⟨hcard_ins, hnot⟩
    have hinsDual_ne : insDual.Nonempty := Finset.map_nonempty.mpr hins_ne
    have hmin_lt : insDual.min' hinsDual_ne < OrderDual.toDual x := by
      have hmin_eq :
          insDual.min' hinsDual_ne = OrderDual.toDual ((insert y (e.erase x)).max' hins_ne) := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_map.mpr
            ⟨(insert y (e.erase x)).max' hins_ne, Finset.max'_mem _ hins_ne, rfl⟩)
        · refine Finset.le_min' _ hinsDual_ne _ fun w hw ↦ ?_
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
          exact Finset.le_max' _ z hz
      rw [hmin_eq, hmax_eq]
      exact hxmax
    have hx_not_ins : OrderDual.toDual x ∉ insDual := by
      intro hmem
      obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hmem
      have hzeq : z = x := OrderDual.toDual.injective hzx
      subst hzeq
      rcases Finset.mem_insert.mp hz with hxy | hxmem
      · exact hy_notMem (hxy ▸ hx)
      · exact (Finset.mem_erase.mp hxmem).1 rfl
    have hback := hrep hins_compl hinsDual_ne
      (x := OrderDual.toDual y) (y := OrderDual.toDual x)
      (Finset.mem_map.mpr ⟨y, Finset.mem_insert_self y _, rfl⟩)
      hmin_lt (show OrderDual.toDual x ≤ OrderDual.toDual y from hyx) hx_not_ins
    have hback' : insert (OrderDual.toDual x) (insDual.erase (OrderDual.toDual y)) =
        e.map (toDualEmb V) := by
      ext w
      simp only [insDual, toDualEmb, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rcases eq_or_ne (OrderDual.ofDual w) y with hwy | hwy
      · have hw_eq : w = OrderDual.toDual y := OrderDual.ofDual.injective hwy
        rw [hw_eq]
        refine ⟨?_, fun ⟨z, hze, hzy⟩ ↦
          False.elim (hy_notMem ((OrderDual.toDual.injective hzy) ▸ hze))⟩
        rintro (hxy | ⟨hne_yy, _⟩)
        · exact absurd (OrderDual.toDual.injective hxy)
            (lt_of_le_of_ne hyx (fun h ↦ hy_notMem (h ▸ hx))).ne
        · exact absurd rfl hne_yy
      · rcases eq_or_ne (OrderDual.ofDual w) x with hwx | hwx
        · have hw_eq : w = OrderDual.toDual x := OrderDual.ofDual.injective hwx
          rw [hw_eq]
          exact ⟨fun _ ↦ ⟨x, hx, rfl⟩, fun _ ↦ Or.inl rfl⟩
        · constructor
          · rintro (h | ⟨_, z, (rfl | ⟨hzx, hze⟩), rfl⟩)
            · exact absurd (OrderDual.toDual.injective h) hwx
            · exact absurd rfl hwy
            · exact ⟨z, hze, rfl⟩
          · rintro ⟨z, hze, rfl⟩
            exact Or.inr ⟨fun h ↦ hwy (OrderDual.toDual.injective h), z,
              Or.inr ⟨fun h ↦ hwx h, hze⟩, rfl⟩
    rw [hback', map_ofDual_toDual] at hback
    exact hback.2 he

private theorem orderEmbOfFin_dual_eq [LinearOrder V] {s : Finset V} {k : ℕ}
    (hs : s.card = k + 1) (hsDual : (s.map (toDualEmb V)).card = k + 1) (i : Fin (k + 1)) :
    (s.map (toDualEmb V)).orderEmbOfFin hsDual i =
      OrderDual.toDual (s.orderEmbOfFin hs ⟨k - i.1, by omega⟩) := by
  classical
  apply le_antisymm
  · rw [orderEmbOfFin_le_iff]
    have hsub : (Finset.univ.filter fun j : Fin (k + 1) ↦ ⟨k - i.1, by omega⟩ ≤ j).image
        (fun j : Fin (k + 1) ↦ OrderDual.toDual (s.orderEmbOfFin hs j)) ⊆
        (s.map (toDualEmb V)).filter
          (· ≤ OrderDual.toDual (s.orderEmbOfFin hs ⟨k - i.1, by omega⟩)) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨s.orderEmbOfFin hs j, Finset.orderEmbOfFin_mem s hs j, rfl⟩, ?_⟩
      exact (s.orderEmbOfFin hs).monotone (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h ↦
      (s.orderEmbOfFin hs).injective (OrderDual.toDual.injective h))] at hcard
    have hIci :
        (Finset.univ.filter fun j : Fin (k + 1) ↦ (⟨k - i.1, by omega⟩ : Fin (k + 1)) ≤ j).card =
          i.1 + 1 := by
      have heq :
          (Finset.univ.filter fun j : Fin (k + 1) ↦ (⟨k - i.1, by omega⟩ : Fin (k + 1)) ≤ j) =
            Finset.univ \ (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < k - i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.le_def]
        omega
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, card_filter_fin_lt (k - i.1) (by omega)]
      omega
    omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub :
        (s.map (toDualEmb V)).filter (· ≤ (s.map (toDualEmb V)).orderEmbOfFin hsDual i) ⊆
          (Finset.univ.filter fun j : Fin (k + 1) ↦ k - i.1 < j.1).image
            (fun j : Fin (k + 1) ↦ OrderDual.toDual (s.orderEmbOfFin hs j)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz.1
      have hmem : w ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hw
      obtain ⟨j, rfl⟩ := hmem
      have hjgt : (⟨k - i.1, by omega⟩ : Fin (k + 1)) < j :=
        (s.orderEmbOfFin hs).lt_iff_lt.mp (lt_of_lt_of_le hlt hz.2)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjgt⟩, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h ↦
      (s.orderEmbOfFin hs).injective (OrderDual.toDual.injective h))] at hcard
    have hIoi : (Finset.univ.filter fun j : Fin (k + 1) ↦ k - i.1 < j.1).card = i.1 := by
      have heq : (Finset.univ.filter fun j : Fin (k + 1) ↦ k - i.1 < j.1) =
          Finset.univ \ (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < k + 1 - i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        omega
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, card_filter_fin_lt (k + 1 - i.1) (by omega)]
      omega
    have hcard_i := (orderEmbOfFin_le_iff hsDual i
      ((s.map (toDualEmb V)).orderEmbOfFin hsDual i)).mp le_rfl
    omega

/-- **Cointerval coordinatewise closure**: if `H` is a cointerval
`(k + 1)`-uniform clutter and `e ∈ H.edges`, then any `(k + 1)`-subset `f` having the same maximum
element as `e` and satisfying `f_i ≤ e_i` for every sorted index `i` also belongs to `H.edges`. -/
theorem IsCointerval.le_mem [LinearOrder V] [Fintype V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph (k + 1) V} (hH : IsCointerval H)
    {e f : Finset V} (he : e ∈ H.edges) (hf : f.card = k + 1)
    (hne : e.Nonempty) (hfne : f.Nonempty) (hmax : f.max' hfne = e.max' hne)
    (hle : ∀ i : Fin (k + 1),
      f.orderEmbOfFin hf i ≤ e.orderEmbOfFin (H.edge_card e he) i) :
    f ∈ H.edges := by
  by_contra hfnot
  have hcomp := (isCointerval_iff_isUnderclosedWith_compl H).mp hH
  let eDual : Finset Vᵒᵈ := e.map (toDualEmb V)
  let fDual : Finset Vᵒᵈ := f.map (toDualEmb V)
  have hf_compl : fDual ∈ (toClutter (complDual H)).circuits := by
    rw [mem_toClutter_circuits, mem_complDual_edges, Finset.card_map, map_ofDual_toDual]
    exact ⟨hf, hfnot⟩
  have heDual_card : eDual.card = k + 1 := (Finset.card_map _).trans (H.edge_card e he)
  have hfDual_card : fDual.card = k + 1 := (Finset.card_map _).trans hf
  have hcard_eq : eDual.card = fDual.card := heDual_card.trans hfDual_card.symm
  have hfDual_ne : fDual.Nonempty := Finset.map_nonempty.mpr hfne
  have heDual_ne : eDual.Nonempty := Finset.map_nonempty.mpr hne
  have hmem := hcomp hf_compl hcard_eq hfDual_ne
    (by
      rw [orderEmbOfFin_zero_eq_min' hcard_eq (Finset.card_pos.mpr hfDual_ne),
        orderEmbOfFin_zero_eq_min' rfl (Finset.card_pos.mpr hfDual_ne)]
      apply le_antisymm
      · refine Finset.min'_le _ _ (Finset.mem_map.mpr ⟨e.max' hne, Finset.max'_mem e hne, ?_⟩)
        change OrderDual.toDual (e.max' hne) = fDual.min' hfDual_ne
        rw [← hmax]
        apply le_antisymm
        · exact Finset.le_min' fDual hfDual_ne (OrderDual.toDual (f.max' hfne)) fun w hw ↦ by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
            exact Finset.le_max' f z hz
        · exact Finset.min'_le _ _ (Finset.mem_map.mpr ⟨f.max' hfne, Finset.max'_mem f hfne, rfl⟩)
      · refine Finset.le_min' _ heDual_ne _ fun w hw ↦ ?_
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
        have hmin_le : fDual.min' hfDual_ne ≤ OrderDual.toDual (f.max' hfne) :=
          Finset.min'_le _ _ (Finset.mem_map.mpr ⟨f.max' hfne, Finset.max'_mem f hfne, rfl⟩)
        exact hmin_le.trans (by rw [hmax]; exact Finset.le_max' e z hz))
    (fun i ↦ by
      have hi : i.1 < k + 1 := hfDual_card ▸ i.2
      have h1 := orderEmbOfFin_dual_eq (H.edge_card e he) heDual_card ⟨i.1, hi⟩
      have h2 := orderEmbOfFin_dual_eq hf hfDual_card ⟨i.1, hi⟩
      have he_eq : eDual.orderEmbOfFin hcard_eq i =
          eDual.orderEmbOfFin heDual_card ⟨i.1, hi⟩ := by
        rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
      have hf_eq : fDual.orderEmbOfFin rfl i =
          fDual.orderEmbOfFin hfDual_card ⟨i.1, hi⟩ := by
        rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
      rw [he_eq, hf_eq, h1, h2]
      exact hle ⟨k - i.1, by omega⟩)
  rw [mem_toClutter_circuits, mem_complDual_edges, map_ofDual_toDual] at hmem
  exact hmem.2 he

end CointervalClutters

end Papers.arxiv_2606_28610

