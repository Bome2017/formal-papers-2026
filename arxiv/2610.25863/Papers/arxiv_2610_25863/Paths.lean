module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Togni, "On Multi-label radio
   Labelings of Graphs", arXiv:2610.25863v2, https://arxiv.org/abs/2610.25863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Multi-Label Radio Labelings of Paths (Section 4)

Formalization of the path-graph results in Section 4 of Olivier Togni, *On Multi-label radio
Labelings of Graphs* (`arXiv:2610.25863v2`), on canonical `SimpleGraph.pathGraph` carriers under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_25863.pathGraph_edist_eq_natAbs`: exact extended shortest-path distance
  `(pathGraph n).edist i j = |i - j|`.
* `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_two_le`: upper bound
  `(pathGraph n).multiRadioNumber m 2 ≤ 5 * m - 1` for `n ≥ 1` and `m ≥ 1`.
* `Papers.arxiv_2610_25863.blockZero_seven_window_sum_le`: 7-window configuration bound showing
  any seven consecutive vertices carry at most `6` labels from `B_0 = {0, 1, 2, 3}`.
* `Papers.arxiv_2610_25863.pathGraph_block_card_sum_le`,
  `Papers.arxiv_2610_25863.pathGraph_block_j_card_sum_le`,
  `Papers.arxiv_2610_25863.errata_path_two_span_eight_block_excess`, and
  `Papers.arxiv_2610_25863.errata_path_four_block_excess`: repaired 5-integer block bound
  `∑ i : Fin n, (ℓ i ∩ B_j).card ≤ n + 1` together with `P_2` (exact span `5m - 2 = 8`) and `P_4`
  counterexamples to the intermediate `n_2^j ≤ n_0^j` (`≤ n`) inequality.
* `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_two_ge`,
  `Papers.arxiv_2610_25863.exists_pathGraph_multiRadioNumber_two_ge`, and
  `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_two_eq`: asymptotic lower bound and exact
  equality `(pathGraph n).multiRadioNumber m 2 = 5 * m - 1` for `n ≥ 7 * (m + 6)`.
* `Papers.arxiv_2610_25863.pathGraph_multiRadioNumber_three_le`: upper bound
  `(pathGraph n).multiRadioNumber m 3 ≤ 8 * m - 1` for `n ≥ 1` and `m ≥ 1`.

## Source correspondence

* `mlcol2.tex` (`arXiv:2610.25863v2`), Section 4:
  - Proposition `\label{pPn2}` (`mlcol2.tex:374-388`): `pathGraph_multiRadioNumber_two_le`.
  - Proposition `\label{pPinf}` (`mlcol2.tex:392-457`) and Table `\label{tb2}`
    (`mlcol2.tex:459-476`): `blockZero_seven_window_sum_le`, `pathGraph_block_card_sum_le`,
    `pathGraph_block_j_card_sum_le`, `errata_path_two_span_eight_block_excess`,
    `errata_path_four_block_excess`, `pathGraph_multiRadioNumber_two_ge`,
    `exists_pathGraph_multiRadioNumber_two_ge`, `pathGraph_multiRadioNumber_two_eq`.
  - Proposition `\label{pPn3}` (`mlcol2.tex:547-560`): `pathGraph_multiRadioNumber_three_le`.
-/

public section

namespace Papers.arxiv_2610_25863

open SimpleGraph

/-! ### 1. Path Distance Formula -/

private lemma natAbs_sub_le_walk_length {n : ℕ} :
    ∀ {i j : Fin n} (p : (pathGraph n).Walk i j),
      Int.natAbs ((i.val : ℤ) - j.val) ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have ih := natAbs_sub_le_walk_length q
    rw [pathGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

private lemma pathGraph_edist_le_of_le {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val →
      (pathGraph n).edist i j ≤ (d : ℕ∞)
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    subst hij; simp
  | d + 1, i, j, h => by
    have hi : i.val + 1 < n := by have := j.isLt; omega
    let m : Fin n := ⟨i.val + 1, hi⟩
    have him : (pathGraph n).Adj i m := pathGraph_adj.mpr (Or.inl rfl)
    have h1 : (pathGraph n).edist i m ≤ (1 : ℕ∞) := (edist_eq_one_iff_adj.mpr him).le
    have h2 : (pathGraph n).edist m j ≤ (d : ℕ∞) :=
      pathGraph_edist_le_of_le d m j (by change i.val + 1 + d = j.val; omega)
    calc (pathGraph n).edist i j ≤ (pathGraph n).edist i m + (pathGraph n).edist m j :=
          SimpleGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + (d : ℕ∞) := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Exact extended distance on `pathGraph n`: `(pathGraph n).edist i j = |i - j|`. -/
theorem pathGraph_edist_eq_natAbs {n : ℕ} (i j : Fin n) :
    (pathGraph n).edist i j = (Int.natAbs ((i.val : ℤ) - j.val) : ℕ∞) := by
  apply le_antisymm
  · rcases le_total i.val j.val with hij | hji
    · have h := pathGraph_edist_le_of_le (j.val - i.val) i j (by omega)
      have habs : Int.natAbs ((i.val : ℤ) - j.val) = j.val - i.val := by omega
      rwa [habs]
    · have h := pathGraph_edist_le_of_le (i.val - j.val) j i (by omega)
      have habs : Int.natAbs ((i.val : ℤ) - j.val) = i.val - j.val := by omega
      rw [edist_comm, habs]; exact h
  · obtain ⟨p, hp⟩ := (preconnected_pathGraph n i j).exists_walk_length_eq_edist
    rw [← hp]; exact Nat.cast_le.mpr (natAbs_sub_le_walk_length p)

/-! ### 2. Modular Upper-Bound Constructions (`k = 2` and `k = 3`) -/

private def modCycleLabeling (s d m : ℕ) {n : ℕ} (v : Fin n) : Finset ℕ :=
  (Finset.range m).image (fun i ↦ s * i + (d * v.val) % s)

private lemma modCycleLabeling_card {s d m n : ℕ} (hs : 1 ≤ s) (v : Fin n) :
    (modCycleLabeling s d m v).card = m := by
  unfold modCycleLabeling
  rw [Finset.card_image_of_injective _ (fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel h)), Finset.card_range]

private lemma modCycleLabeling_mem_le {s d m n : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    {v : Fin n} {c : ℕ} (hc : c ∈ modCycleLabeling s d m v) : c ≤ s * m - 1 := by
  unfold modCycleLabeling at hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_range] at hi
  have hmod : (d * v.val) % s < s := Nat.mod_lt _ hs
  have hmul : s * i ≤ s * (m - 1) := Nat.mul_le_mul_left s (by omega)
  have heq : s * (m - 1) + (s - 1) = s * m - 1 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Upper bound for the `(m, 2)`-radio number of paths: for all `n ≥ 1` and `m ≥ 1`,
`(pathGraph n).multiRadioNumber m 2 ≤ 5 * m - 1`. -/
theorem pathGraph_multiRadioNumber_two_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (pathGraph n).multiRadioNumber m 2 ≤ 5 * m - 1 := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ n' =>
    refine multiRadioNumber_le_iff.mpr ⟨modCycleLabeling 5 2 m, ?_, ?_⟩
    · refine isMultiRadioLabeling_iff.mpr
        ⟨fun v ↦ modCycleLabeling_card (by decide) v, fun x y cx hx cy hy hne ↦ ?_⟩
      unfold modCycleLabeling at hx hy
      obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
      rw [pathGraph_edist_eq_natAbs, ← Nat.cast_add]
      refine Nat.cast_le.mpr ?_
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ((5 * ix + (2 * x.val) % 5 : ℕ) : ℤ) -
          ((5 * iy + (2 * y.val) % 5 : ℕ) : ℤ) =
          5 * k + 2 * ((x.val : ℤ) - y.val) :=
        ⟨((ix : ℤ) - ((2 * x.val / 5 : ℕ) : ℤ)) -
          ((iy : ℤ) - ((2 * y.val / 5 : ℕ) : ℤ)), by omega⟩
      by_cases hxy : x = y
      · subst hxy
        have hixy : ix ≠ iy := fun h ↦ hne (Prod.ext rfl (by subst h; rfl))
        have hk0 : k ≠ 0 := fun h ↦ hixy (by rw [h] at hk; omega)
        omega
      · have hval : x.val ≠ y.val := Fin.val_ne_of_ne hxy
        rcases (by omega :
          (x.val : ℤ) - y.val = 1 ∨ (x.val : ℤ) - y.val = -1 ∨
          (x.val : ℤ) - y.val = 2 ∨ (x.val : ℤ) - y.val = -2 ∨
          3 ≤ Int.natAbs ((x.val : ℤ) - y.val)) with h | h | h | h | h <;> omega
    · exact fun _ _ hc ↦ modCycleLabeling_mem_le (by decide) hm hc

/-- Upper bound for the `(m, 3)`-radio number of paths: for all `n ≥ 1` and `m ≥ 1`,
`(pathGraph n).multiRadioNumber m 3 ≤ 8 * m - 1`. -/
theorem pathGraph_multiRadioNumber_three_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (pathGraph n).multiRadioNumber m 3 ≤ 8 * m - 1 := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ n' =>
    refine multiRadioNumber_le_iff.mpr ⟨modCycleLabeling 8 3 m, ?_, ?_⟩
    · refine isMultiRadioLabeling_iff.mpr
        ⟨fun v ↦ modCycleLabeling_card (by decide) v, fun x y cx hx cy hy hne ↦ ?_⟩
      unfold modCycleLabeling at hx hy
      obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
      rw [pathGraph_edist_eq_natAbs, ← Nat.cast_add]
      refine Nat.cast_le.mpr ?_
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ((8 * ix + (3 * x.val) % 8 : ℕ) : ℤ) -
          ((8 * iy + (3 * y.val) % 8 : ℕ) : ℤ) =
          8 * k + 3 * ((x.val : ℤ) - y.val) :=
        ⟨((ix : ℤ) - ((3 * x.val / 8 : ℕ) : ℤ)) -
          ((iy : ℤ) - ((3 * y.val / 8 : ℕ) : ℤ)), by omega⟩
      by_cases hxy : x = y
      · subst hxy
        have hixy : ix ≠ iy := fun h ↦ hne (Prod.ext rfl (by subst h; rfl))
        have hk0 : k ≠ 0 := fun h ↦ hixy (by rw [h] at hk; omega)
        omega
      · have hval : x.val ≠ y.val := Fin.val_ne_of_ne hxy
        omega
    · exact fun _ _ hc ↦ modCycleLabeling_mem_le (by decide) hm hc

/-! ### 3. Seven-Window Lemma on `B_0 = {0, 1, 2, 3}` -/

private lemma sep3_range4_card_le_two {X : Finset ℕ} (hsub : X ⊆ Finset.range 4)
    (hsep : Nat.IsFinsetSeparated 3 X) :
    X.card ≤ 2 ∧ (X.card = 2 → X = ({0, 3} : Finset ℕ)) := by
  by_cases h1 : 1 ∈ X
  · have hX : X = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun x hx ↦ by
      by_contra hne
      have hxlt : x < 4 := Finset.mem_range.mp (hsub hx)
      have hs := Nat.isIntSeparated_iff.mp ((Nat.isFinsetSeparated_iff.mp hsep) x hx 1 h1 hne)
      omega⟩
    subst hX; simp
  · by_cases h2 : 2 ∈ X
    · have hX : X = {2} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun x hx ↦ by
        by_contra hne
        have hxlt : x < 4 := Finset.mem_range.mp (hsub hx)
        have hs := Nat.isIntSeparated_iff.mp ((Nat.isFinsetSeparated_iff.mp hsep) x hx 2 h2 hne)
        omega⟩
      subst hX; simp
    · have hsub03 : X ⊆ ({0, 3} : Finset ℕ) := fun x hx ↦ by
        have hxlt : x < 4 := Finset.mem_range.mp (hsub hx)
        have : x = 0 ∨ x = 3 := by
          rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (h1 hx)
          · exact False.elim (h2 hx)
          · exact Or.inr rfl
        rcases this with rfl | rfl <;> simp
      have hcard : X.card ≤ 2 := (Finset.card_le_card hsub03).trans (by decide)
      refine ⟨hcard, fun h2c ↦ ?_⟩
      exact Finset.eq_of_subset_of_card_le hsub03 (by rw [h2c]; decide)

private lemma sep2_range4_zero_three_empty {Y : Finset ℕ} (hsub : Y ⊆ Finset.range 4)
    (hsep : Nat.IsFinsetPairSeparated 2 ({0, 3} : Finset ℕ) Y) : Y = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have hylt : y < 4 := Finset.mem_range.mp (hsub hy)
  have hp := Nat.isFinsetPairSeparated_iff.mp hsep
  have h0 := Nat.isIntSeparated_iff.mp (hp 0 (by decide) y hy)
  have h3 := Nat.isIntSeparated_iff.mp (hp 3 (by decide) y hy)
  omega

private lemma not_sep1_zero_three_self :
    ¬ Nat.IsFinsetPairSeparated 1 ({0, 3} : Finset ℕ) ({0, 3} : Finset ℕ) := by
  intro h
  have h0 := Nat.isIntSeparated_iff.mp
    ((Nat.isFinsetPairSeparated_iff.mp h) 0 (by decide) 0 (by decide))
  omega

private lemma not_five_tuple_sep :
    ∀ a b c d e : Fin 4, ¬ (
      2 ≤ Int.natAbs ((a.val : ℤ) - b.val) ∧
      2 ≤ Int.natAbs ((b.val : ℤ) - c.val) ∧
      2 ≤ Int.natAbs ((c.val : ℤ) - d.val) ∧
      2 ≤ Int.natAbs ((d.val : ℤ) - e.val) ∧
      1 ≤ Int.natAbs ((a.val : ℤ) - c.val) ∧
      1 ≤ Int.natAbs ((b.val : ℤ) - d.val) ∧
      1 ≤ Int.natAbs ((c.val : ℤ) - e.val)) := by
  decide

private lemma not_three_tuple_flanked_zero_three :
    ∀ b c d : Fin 4, ¬ (
      1 ≤ Int.natAbs ((0 : ℤ) - b.val) ∧ 1 ≤ Int.natAbs ((3 : ℤ) - b.val) ∧
      1 ≤ Int.natAbs ((0 : ℤ) - d.val) ∧ 1 ≤ Int.natAbs ((3 : ℤ) - d.val) ∧
      2 ≤ Int.natAbs ((b.val : ℤ) - c.val) ∧
      2 ≤ Int.natAbs ((c.val : ℤ) - d.val) ∧
      1 ≤ Int.natAbs ((b.val : ℤ) - d.val)) := by
  decide

private lemma not_five_nonempty_window (S : Fin 7 → Finset ℕ)
    (hsub : ∀ t : Fin 7, S t ⊆ Finset.range 4)
    (hadj : ∀ t : Fin 6, Nat.IsFinsetPairSeparated 2 (S t.castSucc) (S t.succ))
    (hdist2 : ∀ t : Fin 5,
      Nat.IsFinsetPairSeparated 1 (S t.castSucc.castSucc) (S t.succ.succ))
    (k : Fin 3) :
    ¬ ((S ⟨k.val, by omega⟩).Nonempty ∧ (S ⟨k.val + 1, by omega⟩).Nonempty ∧
       (S ⟨k.val + 2, by omega⟩).Nonempty ∧ (S ⟨k.val + 3, by omega⟩).Nonempty ∧
       (S ⟨k.val + 4, by omega⟩).Nonempty) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩
  have ha1 := Nat.isFinsetPairSeparated_iff.mp (hadj ⟨k.val, by omega⟩)
  have ha2 := Nat.isFinsetPairSeparated_iff.mp (hadj ⟨k.val + 1, by omega⟩)
  have ha3 := Nat.isFinsetPairSeparated_iff.mp (hadj ⟨k.val + 2, by omega⟩)
  have ha4 := Nat.isFinsetPairSeparated_iff.mp (hadj ⟨k.val + 3, by omega⟩)
  have hd1 := Nat.isFinsetPairSeparated_iff.mp (hdist2 ⟨k.val, by omega⟩)
  have hd2 := Nat.isFinsetPairSeparated_iff.mp (hdist2 ⟨k.val + 1, by omega⟩)
  have hd3 := Nat.isFinsetPairSeparated_iff.mp (hdist2 ⟨k.val + 2, by omega⟩)
  have h1 := Nat.isIntSeparated_iff.mp (ha1 a ha b hb)
  have h2 := Nat.isIntSeparated_iff.mp (ha2 b hb c hc)
  have h3 := Nat.isIntSeparated_iff.mp (ha3 c hc d hd)
  have h4 := Nat.isIntSeparated_iff.mp (ha4 d hd e he)
  have h5 := Nat.isIntSeparated_iff.mp (hd1 a ha c hc)
  have h6 := Nat.isIntSeparated_iff.mp (hd2 b hb d hd)
  have h7 := Nat.isIntSeparated_iff.mp (hd3 c hc e he)
  exact not_five_tuple_sep
    ⟨a, Finset.mem_range.mp (hsub _ ha)⟩
    ⟨b, Finset.mem_range.mp (hsub _ hb)⟩
    ⟨c, Finset.mem_range.mp (hsub _ hc)⟩
    ⟨d, Finset.mem_range.mp (hsub _ hd)⟩
    ⟨e, Finset.mem_range.mp (hsub _ he)⟩
    ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma not_flanked_mid_three_nonempty (S : Fin 7 → Finset ℕ)
    (hsub : ∀ t : Fin 7, S t ⊆ Finset.range 4)
    (hadj : ∀ t : Fin 6, Nat.IsFinsetPairSeparated 2 (S t.castSucc) (S t.succ))
    (hdist2 : ∀ t : Fin 5,
      Nat.IsFinsetPairSeparated 1 (S t.castSucc.castSucc) (S t.succ.succ))
    (h0 : S 0 = {0, 3}) (h6 : S 6 = {0, 3}) :
    ¬ ((S 2).Nonempty ∧ (S 3).Nonempty ∧ (S 4).Nonempty) := by
  rintro ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  have hS0 : S (Fin.castSucc 0).castSucc = {0, 3} := h0
  have hS6 : S (Fin.succ 4).succ = {0, 3} := h6
  have hp0 := Nat.isFinsetPairSeparated_iff.mp (hdist2 0)
  have hp4 := Nat.isFinsetPairSeparated_iff.mp (hdist2 4)
  have hp2 := Nat.isFinsetPairSeparated_iff.mp (hdist2 2)
  have ha2 := Nat.isFinsetPairSeparated_iff.mp (hadj 2)
  have ha3 := Nat.isFinsetPairSeparated_iff.mp (hadj 3)
  have hb0 : 1 ≤ Int.natAbs ((0 : ℤ) - b) :=
    Nat.isIntSeparated_iff.mp (hp0 0 (by rw [hS0]; decide) b hb)
  have hb3 : 1 ≤ Int.natAbs ((3 : ℤ) - b) :=
    Nat.isIntSeparated_iff.mp (hp0 3 (by rw [hS0]; decide) b hb)
  have hd0 : 1 ≤ Int.natAbs ((0 : ℤ) - d) :=
    Nat.isIntSeparated_iff.mp ((hp4 d hd 0 (by rw [hS6]; decide)).symm)
  have hd3 : 1 ≤ Int.natAbs ((3 : ℤ) - d) :=
    Nat.isIntSeparated_iff.mp ((hp4 d hd 3 (by rw [hS6]; decide)).symm)
  have hbc : 2 ≤ Int.natAbs ((b : ℤ) - c) := Nat.isIntSeparated_iff.mp (ha2 b hb c hc)
  have hcd : 2 ≤ Int.natAbs ((c : ℤ) - d) := Nat.isIntSeparated_iff.mp (ha3 c hc d hd)
  have hbd : 1 ≤ Int.natAbs ((b : ℤ) - d) := Nat.isIntSeparated_iff.mp (hp2 b hb d hd)
  exact not_three_tuple_flanked_zero_three
    ⟨b, Finset.mem_range.mp (hsub 2 hb)⟩
    ⟨c, Finset.mem_range.mp (hsub 3 hc)⟩
    ⟨d, Finset.mem_range.mp (hsub 4 hd)⟩
    ⟨hb0, hb3, hd0, hd3, hbc, hcd, hbd⟩

private lemma sum_five_le_one_not_all_pos {x0 x1 x2 x3 x4 : ℕ}
    (h0 : x0 ≤ 1) (h1 : x1 ≤ 1) (h2 : x2 ≤ 1) (h3 : x3 ≤ 1) (h4 : x4 ≤ 1)
    (hw : ¬ (0 < x0 ∧ 0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ 0 < x4)) :
    x0 + x1 + x2 + x3 + x4 ≤ 4 := by
  by_cases c0 : x0 = 0; · linarith
  by_cases c1 : x1 = 0; · linarith
  by_cases c2 : x2 = 0; · linarith
  by_cases c3 : x3 = 0; · linarith
  by_cases c4 : x4 = 0; · linarith
  exact False.elim (hw ⟨Nat.pos_of_ne_zero c0, Nat.pos_of_ne_zero c1,
    Nat.pos_of_ne_zero c2, Nat.pos_of_ne_zero c3, Nat.pos_of_ne_zero c4⟩)

private lemma sum_three_le_one_not_all_pos {x0 x1 x2 : ℕ}
    (h0 : x0 ≤ 1) (h1 : x1 ≤ 1) (h2 : x2 ≤ 1)
    (hw : ¬ (0 < x0 ∧ 0 < x1 ∧ 0 < x2)) :
    x0 + x1 + x2 ≤ 2 := by
  by_cases c0 : x0 = 0; · linarith
  by_cases c1 : x1 = 0; · linarith
  by_cases c2 : x2 = 0; · linarith
  exact False.elim (hw ⟨Nat.pos_of_ne_zero c0, Nat.pos_of_ne_zero c1, Nat.pos_of_ne_zero c2⟩)

private lemma le_one_of_le_two_ne_two {x : ℕ} (hle : x ≤ 2) (hne : x ≠ 2) : x ≤ 1 := by
  omega

private lemma seven_tuple_sum_le_six (a0 a1 a2 a3 a4 a5 a6 : ℕ)
    (ha0 : a0 ≤ 2) (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2) (ha3 : a3 ≤ 2)
    (ha4 : a4 ≤ 2) (ha5 : a5 ≤ 2) (ha6 : a6 ≤ 2)
    (hr0 : a0 = 2 → a1 = 0) (hr1 : a1 = 2 → a2 = 0) (hr2 : a2 = 2 → a3 = 0)
    (hr3 : a3 = 2 → a4 = 0) (hr4 : a4 = 2 → a5 = 0) (hr5 : a5 = 2 → a6 = 0)
    (hl0 : a1 = 2 → a0 = 0) (hl1 : a2 = 2 → a1 = 0) (hl2 : a3 = 2 → a2 = 0)
    (hl3 : a4 = 2 → a3 = 0) (hl4 : a5 = 2 → a4 = 0) (hl5 : a6 = 2 → a5 = 0)
    (h20 : ¬ (a0 = 2 ∧ a2 = 2)) (h21 : ¬ (a1 = 2 ∧ a3 = 2))
    (h22 : ¬ (a2 = 2 ∧ a4 = 2)) (h23 : ¬ (a3 = 2 ∧ a5 = 2)) (h24 : ¬ (a4 = 2 ∧ a6 = 2))
    (hw0 : ¬ (0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4))
    (hw1 : ¬ (0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧ 0 < a5))
    (hw2 : ¬ (0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧ 0 < a5 ∧ 0 < a6))
    (hfl : a0 = 2 → a6 = 2 → ¬ (0 < a2 ∧ 0 < a3 ∧ 0 < a4)) :
    a0 + a1 + a2 + a3 + a4 + a5 + a6 ≤ 6 := by
  by_cases c1 : a1 = 2
  · have z0 := hl0 c1; have z2 := hr1 c1
    have b3 := le_one_of_le_two_ne_two ha3 (fun h ↦ h21 ⟨c1, h⟩)
    by_cases c4 : a4 = 2
    · have z3 := hl3 c4; have z5 := hr4 c4
      have b6 := le_one_of_le_two_ne_two ha6 (fun h ↦ h24 ⟨c4, h⟩); linarith
    · have b4 := le_one_of_le_two_ne_two ha4 c4
      by_cases c5 : a5 = 2
      · have z4 := hl4 c5; have z6 := hr5 c5; linarith
      · have b5 := le_one_of_le_two_ne_two ha5 c5
        by_cases c6 : a6 = 2
        · have z5 := hl5 c6; linarith
        · have b6 := le_one_of_le_two_ne_two ha6 c6; linarith
  have b1 := le_one_of_le_two_ne_two ha1 c1
  by_cases c2 : a2 = 2
  · have z1 := hl1 c2; have z3 := hr2 c2
    have b0 := le_one_of_le_two_ne_two ha0 (fun h ↦ h20 ⟨h, c2⟩)
    have b4 := le_one_of_le_two_ne_two ha4 (fun h ↦ h22 ⟨c2, h⟩)
    by_cases c5 : a5 = 2
    · have z4 := hl4 c5; have z6 := hr5 c5; linarith
    · have b5 := le_one_of_le_two_ne_two ha5 c5
      by_cases c6 : a6 = 2
      · have z5 := hl5 c6; linarith
      · have b6 := le_one_of_le_two_ne_two ha6 c6; linarith
  have b2 := le_one_of_le_two_ne_two ha2 c2
  by_cases c3 : a3 = 2
  · have z2 := hl2 c3; have z4 := hr3 c3
    have b5 := le_one_of_le_two_ne_two ha5 (fun h ↦ h23 ⟨c3, h⟩)
    by_cases c0 : a0 = 2 <;> by_cases c6 : a6 = 2
    · have z1 := hr0 c0; have z5 := hl5 c6; linarith
    · have z1 := hr0 c0; have b6 := le_one_of_le_two_ne_two ha6 c6; linarith
    · have b0 := le_one_of_le_two_ne_two ha0 c0; have z5 := hl5 c6; linarith
    · have b0 := le_one_of_le_two_ne_two ha0 c0
      have b6 := le_one_of_le_two_ne_two ha6 c6
      linarith
  have b3 := le_one_of_le_two_ne_two ha3 c3
  by_cases c4 : a4 = 2
  · have z3 := hl3 c4; have z5 := hr4 c4
    have b6 := le_one_of_le_two_ne_two ha6 (fun h ↦ h24 ⟨c4, h⟩)
    by_cases c0 : a0 = 2
    · have z1 := hr0 c0; linarith
    · have b0 := le_one_of_le_two_ne_two ha0 c0; linarith
  have b4 := le_one_of_le_two_ne_two ha4 c4
  by_cases c5 : a5 = 2
  · have z4 := hl4 c5; have z6 := hr5 c5
    by_cases c0 : a0 = 2
    · have z1 := hr0 c0; linarith
    · have b0 := le_one_of_le_two_ne_two ha0 c0; linarith
  have b5 := le_one_of_le_two_ne_two ha5 c5
  by_cases c0 : a0 = 2 <;> by_cases c6 : a6 = 2
  · have z1 := hr0 c0; have z5 := hl5 c6
    have hm := sum_three_le_one_not_all_pos b2 b3 b4 (hfl c0 c6); linarith
  · have z1 := hr0 c0; have b6 := le_one_of_le_two_ne_two ha6 c6
    have hm := sum_five_le_one_not_all_pos b2 b3 b4 b5 b6 hw2; linarith
  · have b0 := le_one_of_le_two_ne_two ha0 c0; have z5 := hl5 c6
    have hm := sum_five_le_one_not_all_pos b0 b1 b2 b3 b4 hw0; linarith
  · have b0 := le_one_of_le_two_ne_two ha0 c0; have b6 := le_one_of_le_two_ne_two ha6 c6
    have hm := sum_five_le_one_not_all_pos b1 b2 b3 b4 b5 hw1; linarith

/-- Shared `B_0 = {0, 1, 2, 3}` 7-window lemma: any 7 consecutive vertices whose labels in
`{0, 1, 2, 3}` are 3-separated within each vertex, 2-separated at distance 1, and 1-separated
at distance 2 contain at most `6` labels from `{0, 1, 2, 3}` in total. -/
theorem blockZero_seven_window_sum_le (S : Fin 7 → Finset ℕ)
    (hsub : ∀ t : Fin 7, S t ⊆ Finset.range 4)
    (hself : ∀ t : Fin 7, Nat.IsFinsetSeparated 3 (S t))
    (hadj : ∀ t : Fin 6, Nat.IsFinsetPairSeparated 2 (S t.castSucc) (S t.succ))
    (hdist2 : ∀ t : Fin 5,
      Nat.IsFinsetPairSeparated 1 (S t.castSucc.castSucc) (S t.succ.succ)) :
    ∑ t : Fin 7, (S t).card ≤ 6 := by
  have hle2 : ∀ t : Fin 7, (S t).card ≤ 2 := fun t ↦
    (sep3_range4_card_le_two (hsub t) (hself t)).1
  have h03 : ∀ t : Fin 7, (S t).card = 2 → S t = {0, 3} := fun t ↦
    (sep3_range4_card_le_two (hsub t) (hself t)).2
  have hadj_r : ∀ t : Fin 6, (S t.castSucc).card = 2 → (S t.succ).card = 0 := fun t ht ↦ by
    have hEq := sep2_range4_zero_three_empty (hsub t.succ) (h03 t.castSucc ht ▸ hadj t)
    simp [hEq]
  have hadj_l : ∀ t : Fin 6, (S t.succ).card = 2 → (S t.castSucc).card = 0 := fun t ht ↦ by
    have hEq := sep2_range4_zero_three_empty (hsub t.castSucc) (h03 t.succ ht ▸ (hadj t).symm)
    simp [hEq]
  have hd2 : ∀ t : Fin 5, ¬ ((S t.castSucc.castSucc).card = 2 ∧ (S t.succ.succ).card = 2) :=
    fun t ⟨ht1, ht2⟩ ↦ by
      have hp := hdist2 t
      rw [h03 _ ht1, h03 _ ht2] at hp
      exact not_sep1_zero_three_self hp
  have hw5 : ∀ k : Fin 3, ¬ (0 < (S ⟨k.val, by omega⟩).card ∧
      0 < (S ⟨k.val + 1, by omega⟩).card ∧ 0 < (S ⟨k.val + 2, by omega⟩).card ∧
      0 < (S ⟨k.val + 3, by omega⟩).card ∧ 0 < (S ⟨k.val + 4, by omega⟩).card) := by
    intro k ⟨h0, h1, h2, h3, h4⟩
    exact not_five_nonempty_window S hsub hadj hdist2 k
      ⟨Finset.card_pos.mp h0, Finset.card_pos.mp h1, Finset.card_pos.mp h2,
        Finset.card_pos.mp h3, Finset.card_pos.mp h4⟩
  have hfl : (S 0).card = 2 → (S 6).card = 2 →
      ¬ (0 < (S 2).card ∧ 0 < (S 3).card ∧ 0 < (S 4).card) := by
    intro h0 h6 ⟨h2, h3, h4⟩
    exact not_flanked_mid_three_nonempty S hsub hadj hdist2 (h03 0 h0) (h03 6 h6)
      ⟨Finset.card_pos.mp h2, Finset.card_pos.mp h3, Finset.card_pos.mp h4⟩
  have hsum : ∑ t : Fin 7, (S t).card =
      (S 0).card + (S 1).card + (S 2).card + (S 3).card +
      (S 4).card + (S 5).card + (S 6).card := by
    simp [Fin.sum_univ_succ]; ring
  rw [hsum]
  exact seven_tuple_sum_le_six
    (S 0).card (S 1).card (S 2).card (S 3).card (S 4).card (S 5).card (S 6).card
    (hle2 0) (hle2 1) (hle2 2) (hle2 3) (hle2 4) (hle2 5) (hle2 6)
    (hadj_r 0) (hadj_r 1) (hadj_r 2) (hadj_r 3) (hadj_r 4) (hadj_r 5)
    (hadj_l 0) (hadj_l 1) (hadj_l 2) (hadj_l 3) (hadj_l 4) (hadj_l 5)
    (hd2 0) (hd2 1) (hd2 2) (hd2 3) (hd2 4)
    (hw5 0) (hw5 1) (hw5 2) hfl

/-! ### 4. Repaired `B_j` Block Bound, `P_4` Counterexample, and `pPinf` -/

private lemma block_card_le_two {n m b : ℕ} {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) (i : Fin n) :
    (ℓ i ∩ Finset.Icc b (b + 4)).card ≤ 2 := by
  set S := ℓ i ∩ Finset.Icc b (b + 4)
  by_cases hne : S.Nonempty
  · have hsep :=
      ((hℓ.isFinsetSeparated i).subset Finset.inter_subset_left).mul_card_sub_one_le hne
    have hmin : b ≤ S.min' hne :=
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem S hne)).2).1
    have hmax : S.max' hne ≤ b + 4 :=
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.max'_mem S hne)).2).2
    change (S.card - 1) * 3 ≤ S.max' hne - S.min' hne at hsep
    omega
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hS]

private lemma block_adj_of_card_two {n m b : ℕ} {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) {i u : Fin n}
    (hi : (ℓ i ∩ Finset.Icc b (b + 4)).card = 2) (hadj : (pathGraph n).Adj i u) :
    (ℓ u ∩ Finset.Icc b (b + 4)).card ≤ 1 ∧
      (∀ z ∈ ℓ u ∩ Finset.Icc b (b + 4),
        z = b + 2 ∧ b ∈ ℓ i ∩ Finset.Icc b (b + 4) ∧ b + 4 ∈ ℓ i ∩ Finset.Icc b (b + 4)) := by
  set Si := ℓ i ∩ Finset.Icc b (b + 4)
  set Su := ℓ u ∩ Finset.Icc b (b + 4)
  have hne : Si.Nonempty := Finset.card_pos.mp (by omega)
  let x := Si.min' hne
  let y := Si.max' hne
  have hx_mem : x ∈ Si := Finset.min'_mem Si hne
  have hy_mem : y ∈ Si := Finset.max'_mem Si hne
  have hx_lt : x < y := by
    refine lt_of_le_of_ne (Finset.min'_le Si y hy_mem) fun hEq ↦ ?_
    have hsub : Si ⊆ {x} := fun z hz ↦ Finset.mem_singleton.mpr (by
      have := Finset.min'_le Si z hz; have := Finset.le_max' Si z hz; omega)
    have := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
    omega
  have hsep_xy := Nat.isIntSeparated_iff.mp
    ((Nat.isFinsetSeparated_iff.mp (hℓ.isFinsetSeparated i)) x
      (Finset.mem_inter.mp hx_mem).1 y (Finset.mem_inter.mp hy_mem).1 hx_lt.ne)
  have hxb : b ≤ x := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx_mem).2).1
  have hyb : y ≤ b + 4 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy_mem).2).2
  have hpair := Nat.isFinsetPairSeparated_iff.mp
    (hℓ.isFinsetPairSeparated_of_edist_le (d := 1) hadj.ne
      (edist_eq_one_iff_adj.mpr hadj).le)
  have hz_eq : ∀ z ∈ Su, z = b + 2 ∧ b ∈ Si ∧ b + 4 ∈ Si := by
    intro z hz
    have hzb := Finset.mem_Icc.mp (Finset.mem_inter.mp hz).2
    have hzx := Nat.isIntSeparated_iff.mp (hpair x (Finset.mem_inter.mp hx_mem).1
      z (Finset.mem_inter.mp hz).1)
    have hzy := Nat.isIntSeparated_iff.mp (hpair y (Finset.mem_inter.mp hy_mem).1
      z (Finset.mem_inter.mp hz).1)
    have hxyz : z = b + 2 ∧ x = b ∧ y = b + 4 := by omega
    refine ⟨hxyz.1, hxyz.2.1 ▸ hx_mem, hxyz.2.2 ▸ hy_mem⟩
  have hSu_sub : Su ⊆ {b + 2} := fun z hz ↦ Finset.mem_singleton.mpr (hz_eq z hz).1
  exact ⟨(Finset.card_le_card hSu_sub).trans (Finset.card_singleton _).le, hz_eq⟩

private lemma block_dist2_empty_of_adj_nonempty {n m b : ℕ} {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) {i u v : Fin n}
    (hi : (ℓ i ∩ Finset.Icc b (b + 4)).card = 2)
    (hiu : (pathGraph n).Adj i u) (huv : (pathGraph n).Adj u v) (hiv : i ≠ v)
    (hd2 : (pathGraph n).edist i v ≤ 2)
    (hu : (ℓ u ∩ Finset.Icc b (b + 4)).card ≠ 0) :
    (ℓ v ∩ Finset.Icc b (b + 4)).card = 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu)
  obtain ⟨rfl, hb0, hb4⟩ := (block_adj_of_card_two hℓ hi hiu).2 z hz
  have huv_sep := Nat.isFinsetPairSeparated_iff.mp
    (hℓ.isFinsetPairSeparated_of_edist_le (d := 1) huv.ne
      (edist_eq_one_iff_adj.mpr huv).le)
  have hiv_sep := Nat.isFinsetPairSeparated_iff.mp
    (hℓ.isFinsetPairSeparated_of_edist_le (d := 2) hiv hd2)
  have hEmpty : ℓ v ∩ Finset.Icc b (b + 4) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    have hwb := Finset.mem_Icc.mp (Finset.mem_inter.mp hw).2
    have h1 := Nat.isIntSeparated_iff.mp (huv_sep (b + 2) (Finset.mem_inter.mp hz).1
      w (Finset.mem_inter.mp hw).1)
    have h2 := Nat.isIntSeparated_iff.mp (hiv_sep b (Finset.mem_inter.mp hb0).1
      w (Finset.mem_inter.mp hw).1)
    have h3 := Nat.isIntSeparated_iff.mp (hiv_sep (b + 4) (Finset.mem_inter.mp hb4).1
      w (Finset.mem_inter.mp hw).1)
    omega
  simp [hEmpty]

/-- Repaired block bound on `pathGraph n`: for any `(m, 2)`-radio labeling `ℓ` of `pathGraph n`
and any 5-integer block `B = [b, b + 4]`, `∑ i : Fin n, (ℓ i ∩ B).card ≤ n + 1`. -/
theorem pathGraph_block_card_sum_le {n m b : ℕ} {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) :
    ∑ i : Fin n, (ℓ i ∩ Finset.Icc b (b + 4)).card ≤ n + 1 := by
  classical
  let a : Fin n → ℕ := fun i ↦ (ℓ i ∩ Finset.Icc b (b + 4)).card
  let A₀ := Finset.univ.filter (fun i : Fin n ↦ a i = 0)
  let A₂ := Finset.univ.filter (fun i : Fin n ↦ a i = 2)
  let A₂' := Finset.univ.filter (fun i : Fin n ↦ a i = 2 ∧ i.val + 2 < n)
  let uMap : Fin n → Fin n := fun i ↦
    if a ⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩ = 0 then
      ⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩
    else ⟨min (i.val + 2) (n - 1), by have := i.isLt; omega⟩
  have huMap_mem : ∀ i ∈ A₂', uMap i ∈ A₀ := by
    intro i hi
    simp only [A₂', Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨ha2, hlt⟩
    have hm1 : (⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩ : Fin n) =
        ⟨i.val + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hm2 : (⟨min (i.val + 2) (n - 1), by have := i.isLt; omega⟩ : Fin n) =
        ⟨i.val + 2, hlt⟩ := Fin.ext (by simp; omega)
    dsimp only [uMap]
    split_ifs with h1
    · rw [hm1] at h1 ⊢
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1
    · rw [hm2]
      rw [hm1] at h1
      have hiu : (pathGraph n).Adj i ⟨i.val + 1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
      have huv : (pathGraph n).Adj ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hlt⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      have hiv : i ≠ ⟨i.val + 2, hlt⟩ := Fin.ne_of_val_ne (by simp)
      have hd2 : (pathGraph n).edist i ⟨i.val + 2, hlt⟩ ≤ 2 := by
        rw [pathGraph_edist_eq_natAbs]; exact Nat.cast_le.mpr (by simp)
      have h0 := block_dist2_empty_of_adj_nonempty hℓ ha2 hiu huv hiv hd2 h1
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, a]
      exact h0
  have huMap_inj : Set.InjOn uMap (A₂' : Set (Fin n)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    simp only [Finset.mem_coe, A₂', Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hu1 : (uMap i₁).val = i₁.val + 1 ∨ (uMap i₁).val = i₁.val + 2 := by
      dsimp only [uMap]; split_ifs <;> simp <;> omega
    have hu2 : (uMap i₂).val = i₂.val + 1 ∨ (uMap i₂).val = i₂.val + 2 := by
      dsimp only [uMap]; split_ifs <;> simp <;> omega
    have hval := congrArg Fin.val heq
    have hadj : (pathGraph n).Adj i₁ i₂ := by
      rw [pathGraph_adj]
      have hne' : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hne
      omega
    have hle1 := (block_adj_of_card_two hℓ hi₁.1 hadj).1
    change a i₂ ≤ 1 at hle1
    omega
  have hA2'_le : A₂'.card ≤ A₀.card :=
    Finset.card_le_card_of_injOn uMap huMap_mem huMap_inj
  have hA2'_sub : A₂' ⊆ A₂ := fun i hi ↦ by
    simp only [A₂', A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  have hdiff_le : (A₂ \ A₂').card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    simp only [Finset.mem_sdiff, A₂, A₂', Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_lt] at hi₁ hi₂
    have hge1 : n ≤ i₁.val + 2 := hi₁.2 hi₁.1
    have hge2 : n ≤ i₂.val + 2 := hi₂.2 hi₂.1
    by_contra hne
    have hadj : (pathGraph n).Adj i₁ i₂ := by
      rw [pathGraph_adj]
      have hne' : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hne
      omega
    have hle1 := (block_adj_of_card_two hℓ hi₁.1 hadj).1
    change a i₂ ≤ 1 at hle1
    omega
  have hA2_le : A₂.card ≤ A₀.card + 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card hA2'_sub
    omega
  have hpt : ∀ i : Fin n,
      a i + (if a i = 0 then 1 else 0) = 1 + (if a i = 2 then 1 else 0) := by
    intro i
    have hle2 : a i ≤ 2 := block_card_le_two hℓ i
    split_ifs <;> omega
  have hsum_eq : (∑ i : Fin n, a i) + A₀.card = n + A₂.card := by
    have h0 : A₀.card = ∑ i : Fin n, (if a i = 0 then 1 else 0) := by
      dsimp only [A₀]; rw [Finset.card_filter]
    have h2 : A₂.card = ∑ i : Fin n, (if a i = 2 then 1 else 0) := by
      dsimp only [A₂]; rw [Finset.card_filter]
    rw [h0, h2, ← Finset.sum_add_distrib]
    trans ∑ _ : Fin n, 1 + ∑ i : Fin n, (if a i = 2 then 1 else 0)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    · simp
  change (∑ i : Fin n, a i) ≤ n + 1
  omega

/-- Specialization of `pathGraph_block_card_sum_le` to the 5-integer block
`B_j = {5j - 1, ..., 5j + 3}` for `1 ≤ j`. -/
theorem pathGraph_block_j_card_sum_le {n m j : ℕ} (hj : 1 ≤ j) {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) :
    ∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j - 1) (5 * j + 3)).card ≤ n + 1 := by
  have heq : 5 * j - 1 + 4 = 5 * j + 3 := by omega
  simpa only [heq] using pathGraph_block_card_sum_le (b := 5 * j - 1) hℓ

/-- Explicit `P_2` counterexample with exact span `5 * 2 - 2 = 8` and all labels in `{0, ..., 8}`
refuting the intermediate block inequality `n_2^1 ≤ n_0^1` (`∑ |ℓ(v_i) ∩ B_1| ≤ n`) under the
span-`5m - 2` hypothesis: `ℓ(0) = {0, 6}`, `ℓ(1) = {4, 8}` is a `(2, 2)`-radio labeling of `P_2`
with `radioSpan ℓ = 8`, `n_2^1 = 1 > 0 = n_0^1`, and `∑ |ℓ(v_i) ∩ B_1| = 3 = 2 + 1`. -/
theorem errata_path_two_span_eight_block_excess :
    ∃ ℓ : Fin 2 → Finset ℕ,
      (pathGraph 2).IsMultiRadioLabeling 2 2 ℓ ∧
      radioSpan ℓ = 5 * 2 - 2 ∧
      (∀ i : Fin 2, ∀ c ∈ ℓ i, c ≤ 5 * 2 - 2) ∧
      (Finset.univ.filter (fun i : Fin 2 ↦ (ℓ i ∩ Finset.Icc 4 8).card = 0)).card <
        (Finset.univ.filter (fun i : Fin 2 ↦ (ℓ i ∩ Finset.Icc 4 8).card = 2)).card ∧
      ∑ i : Fin 2, (ℓ i ∩ Finset.Icc 4 8).card = 3 := by
  let ℓ : Fin 2 → Finset ℕ := ![({0, 6} : Finset ℕ), {4, 8}]
  have hsep : ∀ x y : Fin 2, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y, (x, cx) ≠ (y, cy) →
      3 ≤ Int.natAbs ((x.val : ℤ) - y.val) + Int.natAbs ((cx : ℤ) - cy) := by
    decide
  have hspan : radioSpan ℓ = 8 := le_antisymm
    (radioSpan_le_of_mem_le (by decide : ∀ v c, c ∈ ℓ v → c ≤ 8))
    (by
      simpa using (sub_le_radioSpan_of_mem (ℓ := ℓ) (v := 0) (w := 1) (a := 0) (b := 8)
        (by decide) (by decide)))
  refine ⟨ℓ, isMultiRadioLabeling_iff.mpr ⟨by decide, fun x y cx hx cy hy hne ↦ ?_⟩,
    hspan, by decide, by decide, by decide⟩
  rw [pathGraph_edist_eq_natAbs, ← Nat.cast_add]
  exact Nat.cast_le.mpr (hsep x y cx hx cy hy hne)

/-- Explicit `P_4` counterexample to the intermediate block inequality `n_2^j ≤ n_0^j` and
`∑ |ℓ(v_i) ∩ B_j| ≤ n`: extending `{4,8}, {6}, ∅, {4,7}` in `B_1 = {4, 5, 6, 7, 8}` to
`ℓ(0)={4,8}, ℓ(1)={1,6}, ℓ(2)={9,12}, ℓ(3)={4,7}` gives a valid `(2, 2)`-radio labeling of
`P_4` with `n_2^1 = 2 > 1 = n_0^1` and block sum `5 = 4 + 1`. -/
theorem errata_path_four_block_excess :
    ∃ ℓ : Fin 4 → Finset ℕ,
      (pathGraph 4).IsMultiRadioLabeling 2 2 ℓ ∧
      (∀ i : Fin 4, (ℓ i ∩ Finset.Icc 4 8).card ≤ 2) ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ (ℓ i ∩ Finset.Icc 4 8).card = 0)).card <
        (Finset.univ.filter (fun i : Fin 4 ↦ (ℓ i ∩ Finset.Icc 4 8).card = 2)).card ∧
      ∑ i : Fin 4, (ℓ i ∩ Finset.Icc 4 8).card = 5 := by
  let ℓ : Fin 4 → Finset ℕ := ![({4, 8} : Finset ℕ), {1, 6}, {9, 12}, {4, 7}]
  have hsep : ∀ x y : Fin 4, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y, (x, cx) ≠ (y, cy) →
      3 ≤ Int.natAbs ((x.val : ℤ) - y.val) + Int.natAbs ((cx : ℤ) - cy) := by
    decide
  refine ⟨ℓ, isMultiRadioLabeling_iff.mpr ⟨by decide, fun x y cx hx cy hy hne ↦ ?_⟩,
    by decide, by decide, by decide⟩
  rw [pathGraph_edist_eq_natAbs, ← Nat.cast_add]
  exact Nat.cast_le.mpr (hsep x y cx hx cy hy hne)

private lemma sum_range_seven_mul (a : ℕ → ℕ) (q : ℕ) :
    ∑ k ∈ Finset.range (7 * q), a k =
      ∑ j ∈ Finset.range q, ∑ t : Fin 7, a (7 * j + t.val) := by
  induction q with
  | zero => simp
  | succ q' ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ a (7 * q' + t)) 7]
    conv_rhs => rw [Finset.sum_range_succ]

private lemma seven_window_range_four_sum_le {n m : ℕ} {ℓ : Fin n → Finset ℕ}
    (hℓ : (pathGraph n).IsMultiRadioLabeling m 2 ℓ) :
    ∑ i : Fin n, (ℓ i ∩ Finset.range 4).card ≤ 6 * (n / 7) + 2 * (n % 7) := by
  let a : ℕ → ℕ := fun k ↦ if hk : k < n then (ℓ ⟨k, hk⟩ ∩ Finset.range 4).card else 0
  have hsum_range : ∑ i : Fin n, (ℓ i ∩ Finset.range 4).card = ∑ k ∈ Finset.range n, a k := by
    symm
    refine Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩)
      (fun k hk ↦ by simp [a, Finset.mem_range.mp hk])
  rw [hsum_range]
  let q := n / 7
  let r := n % 7
  have hsplit : n = 7 * q + r := (Nat.div_add_mod n 7).symm
  have hrange_eq : ∑ k ∈ Finset.range n, a k =
      ∑ j ∈ Finset.range q, (∑ t : Fin 7, a (7 * j + t.val)) +
      ∑ s ∈ Finset.range r, a (7 * q + s) := by
    conv_lhs => rw [hsplit, Finset.sum_range_add, sum_range_seven_mul]
  rw [hrange_eq]
  have hwin : ∀ j ∈ Finset.range q, ∑ t : Fin 7, a (7 * j + t.val) ≤ 6 := by
    intro j hj
    have hjlt : j < q := Finset.mem_range.mp hj
    let S : Fin 7 → Finset ℕ := fun t ↦
      ℓ ⟨7 * j + t.val, by have := t.isLt; omega⟩ ∩ Finset.range 4
    have ha_eq : ∀ t : Fin 7, a (7 * j + t.val) = (S t).card := fun t ↦ by
      have ht : 7 * j + t.val < n := by have := t.isLt; omega
      dsimp only [a]
      split_ifs
      rfl
    simp_rw [ha_eq]
    refine blockZero_seven_window_sum_le S (fun _ ↦ Finset.inter_subset_right) ?_ ?_ ?_
    · intro t
      exact (hℓ.isFinsetSeparated _).subset Finset.inter_subset_left
    · intro t
      have hadj : (pathGraph n).Adj ⟨7 * j + t.castSucc.val, by have := t.isLt; omega⟩
          ⟨7 * j + t.succ.val, by have := t.isLt; omega⟩ :=
        pathGraph_adj.mpr (Or.inl (by dsimp; omega))
      have hpair := Nat.isFinsetPairSeparated_iff.mp
        (hℓ.isFinsetPairSeparated_of_edist_le (d := 1) hadj.ne
          (edist_eq_one_iff_adj.mpr hadj).le)
      exact Nat.isFinsetPairSeparated_iff.mpr fun x hx y hy ↦
        hpair x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
    · intro t
      let u : Fin n := ⟨7 * j + t.castSucc.castSucc.val, by have := t.isLt; omega⟩
      let v : Fin n := ⟨7 * j + t.succ.succ.val, by have := t.isLt; omega⟩
      have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; simp; omega)
      have hd2 : (pathGraph n).edist u v ≤ 2 := by
        rw [pathGraph_edist_eq_natAbs]; exact Nat.cast_le.mpr (by dsimp [u, v]; simp; omega)
      have hpair := Nat.isFinsetPairSeparated_iff.mp
        (hℓ.isFinsetPairSeparated_of_edist_le (d := 2) huv hd2)
      exact Nat.isFinsetPairSeparated_iff.mpr fun x hx y hy ↦
        hpair x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hrem : ∀ s ∈ Finset.range r, a (7 * q + s) ≤ 2 := by
    intro s _
    dsimp only [a]
    split_ifs with hs
    · have hsub : Finset.range 4 ⊆ Finset.Icc 0 (0 + 4) := by decide
      exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hsub)).trans
        (block_card_le_two (b := 0) hℓ ⟨7 * q + s, hs⟩)
    · exact Nat.zero_le _
  have hsum1 : ∑ j ∈ Finset.range q, (∑ t : Fin 7, a (7 * j + t.val)) ≤ 6 * q := by
    calc ∑ j ∈ Finset.range q, (∑ t : Fin 7, a (7 * j + t.val))
        ≤ ∑ _ ∈ Finset.range q, 6 := Finset.sum_le_sum hwin
      _ = 6 * q := by simp [Nat.mul_comm]
  have hsum2 : ∑ s ∈ Finset.range r, a (7 * q + s) ≤ 2 * r := by
    calc ∑ s ∈ Finset.range r, a (7 * q + s)
        ≤ ∑ _ ∈ Finset.range r, 2 := Finset.sum_le_sum hrem
      _ = 2 * r := by simp [Nat.mul_comm]
  exact Nat.add_le_add hsum1 hsum2

/-- Asymptotic lower bound for the `(m, 2)`-radio number of paths: for all `m ≥ 1` and all
`n ≥ 7 * (m + 6)`, `5 * m - 1 ≤ (pathGraph n).multiRadioNumber m 2`. -/
theorem pathGraph_multiRadioNumber_two_ge {n m : ℕ} (hm : 1 ≤ m) (hn : 7 * (m + 6) ≤ n) :
    5 * m - 1 ≤ (pathGraph n).multiRadioNumber m 2 := by
  by_contra hlt
  have hle : (pathGraph n).multiRadioNumber m 2 ≤ 5 * m - 2 := by omega
  obtain ⟨ℓ, hℓ, hbound⟩ := multiRadioNumber_le_iff.mp hle
  have hsub_range : ∀ i : Fin n, ℓ i ⊆ Finset.range (5 * m - 1) := fun i c hc ↦
    Finset.mem_range.mpr (by have := hbound i c hc; omega)
  have hpart : ∀ i : Fin n, (ℓ i).card =
      (ℓ i ∩ Finset.range 4).card +
      ∑ j ∈ Finset.range (m - 1), (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card := by
    intro i
    have hcov : ℓ i = (ℓ i ∩ Finset.range 4) ∪
        (Finset.range (m - 1)).biUnion (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_Icc]
      refine ⟨fun hc ↦ ?_, ?_⟩
      · have hclt := Finset.mem_range.mp (hsub_range i hc)
        by_cases hc4 : c < 4
        · exact Or.inl ⟨hc, hc4⟩
        · refine Or.inr ⟨(c - 4) / 5, by omega, hc, by omega, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨j, _, hc, _, _⟩) <;> exact hc
    have hdisj0 : Disjoint (ℓ i ∩ Finset.range 4)
        ((Finset.range (m - 1)).biUnion
          (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8))) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_inter, Finset.mem_range] at hc1
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_Icc] at hc2
      rcases hc2 with ⟨j, _, _, hc_lo, _⟩
      omega
    have hpw : ((Finset.range (m - 1)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hc1).2
      have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp hc2).2
      omega
    conv_lhs => rw [hcov]
    rw [Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hpw]
  have hsum_all : m * n = (∑ i : Fin n, (ℓ i ∩ Finset.range 4).card) +
      ∑ j ∈ Finset.range (m - 1),
        (∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card) := by
    calc m * n = ∑ _ : Fin n, m := by simp [Nat.mul_comm]
      _ = ∑ i : Fin n, (ℓ i).card := Finset.sum_congr rfl fun i _ ↦ (hℓ.card_eq i).symm
      _ = ∑ i : Fin n, ((ℓ i ∩ Finset.range 4).card +
            ∑ j ∈ Finset.range (m - 1), (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card) :=
          Finset.sum_congr rfl fun i _ ↦ hpart i
      _ = (∑ i : Fin n, (ℓ i ∩ Finset.range 4).card) +
            ∑ i : Fin n, ∑ j ∈ Finset.range (m - 1),
              (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_comm]
  have hB0 := seven_window_range_four_sum_le hℓ
  have hBj : ∑ j ∈ Finset.range (m - 1),
      (∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card) ≤
      (m - 1) * (n + 1) := by
    calc ∑ j ∈ Finset.range (m - 1),
          (∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card)
        ≤ ∑ _ ∈ Finset.range (m - 1), (n + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have heq : 5 * j + 4 + 4 = 5 * j + 8 := by omega
          simpa only [heq] using pathGraph_block_card_sum_le (b := 5 * j + 4) hℓ
      _ = (m - 1) * (n + 1) := by simp
  have hdiv : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  have hmod : n % 7 < 7 := Nat.mod_lt n (by decide)
  have hq : m + 6 ≤ n / 7 := by omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmul : (m' + 1) * n = m' * n + n := by ring
  have hmul' : (m' + 1 - 1) * (n + 1) = m' * n + m' := by simp [Nat.mul_add]
  omega

/-- Existential asymptotic lower bound for the `(m, 2)`-radio number of paths: for any
`m ≥ 1`, there exists `n₀` such that `5 * m - 1 ≤ (pathGraph n).multiRadioNumber m 2` for all
`n ≥ n₀`. -/
theorem exists_pathGraph_multiRadioNumber_two_ge {m : ℕ} (hm : 1 ≤ m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 5 * m - 1 ≤ (pathGraph n).multiRadioNumber m 2 :=
  ⟨7 * (m + 6), fun _ hn ↦ pathGraph_multiRadioNumber_two_ge hm hn⟩

/-- Exact evaluation of `(pathGraph n).multiRadioNumber m 2` for all `m ≥ 1` and
`n ≥ 7 * (m + 6)`: `(pathGraph n).multiRadioNumber m 2 = 5 * m - 1`. -/
theorem pathGraph_multiRadioNumber_two_eq {n m : ℕ} (hm : 1 ≤ m) (hn : 7 * (m + 6) ≤ n) :
    (pathGraph n).multiRadioNumber m 2 = 5 * m - 1 :=
  le_antisymm (pathGraph_multiRadioNumber_two_le (by omega) hm)
    (pathGraph_multiRadioNumber_two_ge hm hn)

end Papers.arxiv_2610_25863
