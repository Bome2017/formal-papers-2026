module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.Defs
public import Papers.arxiv_2607_24738.EvenAnticycle

/-!
# Blow-up Internal Segments and Alternating Splicing Builders

Reusable 1-indexed segment extractors `midSeg` and `midSegRev` on the internal vertex sequence
`v : Fin (2 * ℓ) → V` of a two-end antipath blow-up, together with parity-clean alternating
concatenation lemmas and builders producing even anticycles and new two-end antipath blow-ups
from spliced alternating vertex lists.

In Gao–Lo (`arXiv:2607.24738v1`), the internal vertices of a two-end antipath blow-up are
1-indexed as `v_1, …, v_{2ℓ}`, so paper vertex `v_a` (`1 ≤ a ≤ 2 * ℓ`) corresponds to
`v ⟨a - 1, _⟩`. Both the forward segment `midSeg v a b` (`v_a … v_b` for `a ≤ b`) and the
reversed segment `midSegRev v b a` (`v_b … v_a` for `a ≤ b`) form alternating vertex lists in `D`
whose initial arc direction is `decide (firstIndex % 2 = 0)`.

## Main declarations

- `Papers.arxiv_2607_24738.midSeg`, `Papers.arxiv_2607_24738.midSegRev`:
  1-indexed forward and reversed internal vertex segments of `v : Fin (2 * ℓ) → V`.
- `Papers.arxiv_2607_24738.isAlternatingList_midSeg`,
  `Papers.arxiv_2607_24738.isAlternatingList_midSegRev`:
  alternating-list structure and starting-arc parity of forward and reversed segments.
- `Papers.arxiv_2607_24738.isAlternatingList_append_of_even_length`,
  `Papers.arxiv_2607_24738.isAlternatingList_append_of_odd_length`:
  parity-specialized concatenation of disjoint alternating lists.
- `Papers.arxiv_2607_24738.containsAnticycle_of_isAlternatingList`:
  closing an even-length alternating vertex list `L` by `D.Adj L.head L.getLast` yields an
  even anticycle of length `L.length`.
- `Papers.arxiv_2607_24738.isTwoEndAntipathBlowup_of_alternatingList`,
  `Papers.arxiv_2607_24738.isTwoEndAntipathBlowup_left_of_alternatingList`,
  `Papers.arxiv_2607_24738.isTwoEndAntipathBlowup_right_of_alternatingList`:
  two-end antipath blow-up constructors from spliced alternating vertex lists.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Sections 2 and 3 (segment-rotation and anticycle/blow-up splicing infrastructure supporting
    Lemma 2.3, Claim 2.5, Lemma 3.1, Claim 3.4, Claim 3.5, and Lemma 2.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: 1-Indexed Internal Vertex Segments `midSeg` and `midSegRev` -/

section Segments

variable {V : Type*} {ℓ : ℕ}

/-- The 1-indexed forward internal segment `[v_a, v_{a+1}, …, v_b]` extracted from
`v : Fin (2 * ℓ) → V` as `((List.ofFn v).take b).drop (a - 1)`. -/
def midSeg (v : Fin (2 * ℓ) → V) (a b : ℕ) : List V :=
  ((List.ofFn v).take b).drop (a - 1)

/-- Definitional unfolding of `midSeg`. -/
lemma midSeg_def (v : Fin (2 * ℓ) → V) (a b : ℕ) :
    midSeg v a b = ((List.ofFn v).take b).drop (a - 1) :=
  (rfl)

/-- The 1-indexed reversed internal segment `[v_b, v_{b-1}, …, v_a]` (`a ≤ b`), matching paper
segment notation `v_b … v_a` when traversing indices downward from `b` to `a`. -/
def midSegRev (v : Fin (2 * ℓ) → V) (b a : ℕ) : List V :=
  (midSeg v a b).reverse

/-- Definitional unfolding of `midSegRev`. -/
lemma midSegRev_def (v : Fin (2 * ℓ) → V) (b a : ℕ) :
    midSegRev v b a = (midSeg v a b).reverse :=
  (rfl)

@[simp] theorem reverse_midSeg (v : Fin (2 * ℓ) → V) (a b : ℕ) :
    (midSeg v a b).reverse = midSegRev v b a :=
  (midSegRev_def v b a).symm

@[simp] theorem reverse_midSegRev (v : Fin (2 * ℓ) → V) (b a : ℕ) :
    (midSegRev v b a).reverse = midSeg v a b := by
  rw [midSegRev_def, List.reverse_reverse]

@[simp] theorem length_midSeg {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ 2 * ℓ) :
    (midSeg v a b).length = b + 1 - a := by
  rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn]
  omega

@[simp] theorem length_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ 2 * ℓ) :
    (midSegRev v b a).length = b + 1 - a := by
  rw [midSegRev_def, List.length_reverse, length_midSeg ha hb]

theorem midSeg_ne_nil {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    midSeg v a b ≠ [] := by
  rw [← List.length_pos_iff, length_midSeg ha hb]
  omega

theorem midSegRev_ne_nil {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    midSegRev v b a ≠ [] := by
  rw [midSegRev_def, ne_eq, List.reverse_eq_nil_iff]
  exact midSeg_ne_nil ha hab hb

@[simp] theorem getElem_midSeg {v : Fin (2 * ℓ) → V} {a b : ℕ} (k : ℕ)
    (hk : k < (midSeg v a b).length) :
    (midSeg v a b)[k] = v ⟨a - 1 + k, by
      rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn] at hk; omega⟩ := by
  simp only [midSeg_def, List.getElem_drop, List.getElem_take, List.getElem_ofFn]

@[simp] theorem getElem_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ} (hb : b ≤ 2 * ℓ) (k : ℕ)
    (hk : k < (midSegRev v b a).length) :
    (midSegRev v b a)[k] = v ⟨b - 1 - k, by
      rw [midSegRev_def, List.length_reverse, midSeg_def, List.length_drop, List.length_take,
        List.length_ofFn] at hk
      omega⟩ := by
  have hk' : k < (midSeg v a b).length := by rwa [midSegRev_def, List.length_reverse] at hk
  have hlen : (midSeg v a b).length = b - (a - 1) := by
    rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn]; omega
  simp only [midSegRev_def, List.getElem_reverse, getElem_midSeg]
  congr 1
  apply Fin.ext
  simp [hlen]
  omega

@[simp] theorem head_midSeg {v : Fin (2 * ℓ) → V} {a b : ℕ} (hne : midSeg v a b ≠ []) :
    (midSeg v a b).head hne = v ⟨a - 1, by
      have hk := List.length_pos_iff.mpr hne
      rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn] at hk; omega⟩ := by
  rw [List.head_eq_getElem, getElem_midSeg]
  rfl

@[simp] theorem getLast_midSeg {v : Fin (2 * ℓ) → V} {a b : ℕ} (hb : b ≤ 2 * ℓ)
    (hne : midSeg v a b ≠ []) :
    (midSeg v a b).getLast hne = v ⟨b - 1, by
      have hk := List.length_pos_iff.mpr hne
      rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn] at hk; omega⟩ := by
  have hpos := List.length_pos_iff.mpr hne
  have hlen : (midSeg v a b).length = b - (a - 1) := by
    rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn]; omega
  rw [List.getLast_eq_getElem, getElem_midSeg]
  congr 1
  apply Fin.ext
  simp [hlen]
  omega

@[simp] theorem head_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ} (hb : b ≤ 2 * ℓ)
    (hne : midSegRev v b a ≠ []) :
    (midSegRev v b a).head hne = v ⟨b - 1, by
      have hk := List.length_pos_iff.mpr hne
      rw [midSegRev_def, List.length_reverse, midSeg_def, List.length_drop, List.length_take,
        List.length_ofFn] at hk
      omega⟩ := by
  have hne' : midSeg v a b ≠ [] := by
    rwa [midSegRev_def, ne_eq, List.reverse_eq_nil_iff] at hne
  simp only [midSegRev_def, List.head_reverse, getLast_midSeg hb hne']

@[simp] theorem getLast_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ} (hne : midSegRev v b a ≠ []) :
    (midSegRev v b a).getLast hne = v ⟨a - 1, by
      have hk := List.length_pos_iff.mpr hne
      rw [midSegRev_def, List.length_reverse, midSeg_def, List.length_drop, List.length_take,
        List.length_ofFn] at hk
      omega⟩ := by
  have hne' : midSeg v a b ≠ [] := by
    rwa [midSegRev_def, ne_eq, List.reverse_eq_nil_iff] at hne
  simp only [midSegRev_def, List.getLast_reverse, head_midSeg hne']

theorem midSeg_singleton {v : Fin (2 * ℓ) → V} {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2 * ℓ) :
    midSeg v a a = [v ⟨a - 1, by omega⟩] := by
  apply List.ext_getElem
  · simp [length_midSeg ha hb]
  · intro i hi _
    rw [length_midSeg ha hb] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp

theorem midSegRev_singleton {v : Fin (2 * ℓ) → V} {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2 * ℓ) :
    midSegRev v a a = [v ⟨a - 1, by omega⟩] := by
  rw [midSegRev_def, midSeg_singleton ha hb, List.reverse_singleton]

@[simp] theorem mem_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ} {z : V} :
    z ∈ midSegRev v b a ↔ z ∈ midSeg v a b := by
  rw [midSegRev_def, List.mem_reverse]

private lemma mem_midSeg_imp_fin {v : Fin (2 * ℓ) → V} {a b : ℕ} {z : V}
    (hz : z ∈ midSeg v a b) :
    ∃ i : Fin (2 * ℓ), a - 1 ≤ i.val ∧ i.val < b ∧ v i = z := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [getElem_midSeg]
  rw [midSeg_def, List.length_drop, List.length_take, List.length_ofFn] at hk
  exact ⟨⟨a - 1 + k, by omega⟩, by simp, by simp; omega, rfl⟩

theorem mem_midSeg_iff {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ 2 * ℓ) {z : V} :
    z ∈ midSeg v a b ↔ ∃ t : ℕ, ∃ _ : a ≤ t ∧ t ≤ b, v ⟨t - 1, by omega⟩ = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, ht, hvt⟩ ↦ ?_⟩
  · obtain ⟨i, hi1, hi2, rfl⟩ := mem_midSeg_imp_fin hz
    refine ⟨i.val + 1, ⟨by omega, by omega⟩, ?_⟩
    congr 1
  · subst hvt
    rw [List.mem_iff_getElem]
    refine ⟨t - a, by rw [length_midSeg ha hb]; omega, ?_⟩
    rw [getElem_midSeg]
    congr 1
    exact Fin.ext (by simp; omega)

theorem mem_midSegRev_iff {v : Fin (2 * ℓ) → V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ 2 * ℓ) {z : V} :
    z ∈ midSegRev v b a ↔ ∃ t : ℕ, ∃ _ : a ≤ t ∧ t ≤ b, v ⟨t - 1, by omega⟩ = z := by
  rw [mem_midSegRev, mem_midSeg_iff ha hb]

theorem mem_blowupMidFinset_of_mem_midSeg {v : Fin (2 * ℓ) → V} {a b : ℕ} {z : V}
    (hz : z ∈ midSeg v a b) :
    z ∈ blowupMidFinset v := by
  obtain ⟨i, _, _, rfl⟩ := mem_midSeg_imp_fin hz
  exact mem_blowupMidFinset.mpr ⟨i, rfl⟩

theorem mem_blowupMidFinset_of_mem_midSegRev {v : Fin (2 * ℓ) → V} {a b : ℕ} {z : V}
    (hz : z ∈ midSegRev v b a) :
    z ∈ blowupMidFinset v :=
  mem_blowupMidFinset_of_mem_midSeg (mem_midSegRev.mp hz)

theorem notMem_midSeg_of_notMem_blowupMidFinset {v : Fin (2 * ℓ) → V} {a b : ℕ} {x : V}
    (hx : x ∉ blowupMidFinset v) :
    x ∉ midSeg v a b :=
  fun hz ↦ hx (mem_blowupMidFinset_of_mem_midSeg hz)

theorem notMem_midSegRev_of_notMem_blowupMidFinset {v : Fin (2 * ℓ) → V} {a b : ℕ} {x : V}
    (hx : x ∉ blowupMidFinset v) :
    x ∉ midSegRev v b a :=
  fun hz ↦ hx (mem_blowupMidFinset_of_mem_midSegRev hz)

theorem nodup_midSeg {v : Fin (2 * ℓ) → V} (hv : Injective v) (a b : ℕ) :
    (midSeg v a b).Nodup := by
  rw [midSeg_def]
  exact ((List.drop_sublist _ _).trans (List.take_sublist _ _)).nodup (List.nodup_ofFn.mpr hv)

theorem nodup_midSegRev {v : Fin (2 * ℓ) → V} (hv : Injective v) (b a : ℕ) :
    (midSegRev v b a).Nodup := by
  rw [midSegRev_def, List.nodup_reverse]
  exact nodup_midSeg hv a b

theorem notMem_midSeg_of_not_interval {v : Fin (2 * ℓ) → V} (hv : Injective v) {a b c : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 * ℓ) (hout : c < a ∨ b < c) :
    v ⟨c - 1, by omega⟩ ∉ midSeg v a b := by
  intro hz
  obtain ⟨i, hi1, hi2, heq⟩ := mem_midSeg_imp_fin hz
  have hi_eq := congrArg Fin.val (hv heq)
  simp only at hi_eq
  omega

theorem notMem_midSegRev_of_not_interval {v : Fin (2 * ℓ) → V} (hv : Injective v) {a b c : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 * ℓ) (hout : c < a ∨ b < c) :
    v ⟨c - 1, by omega⟩ ∉ midSegRev v b a := by
  rw [mem_midSegRev]
  exact notMem_midSeg_of_not_interval hv hc1 hc2 hout

theorem disjoint_midSeg_of_lt {v : Fin (2 * ℓ) → V} (hv : Injective v) {a₁ b₁ a₂ b₂ : ℕ}
    (hlt : b₁ < a₂) :
    List.Disjoint (midSeg v a₁ b₁) (midSeg v a₂ b₂) := by
  intro z hz1 hz2
  obtain ⟨i₁, _, hi₁_lt, rfl⟩ := mem_midSeg_imp_fin hz1
  obtain ⟨i₂, hi₂_ge, _, heq⟩ := mem_midSeg_imp_fin hz2
  have := congrArg Fin.val (hv heq)
  omega

theorem disjoint_midSeg_midSeg {v : Fin (2 * ℓ) → V} (hv : Injective v) {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ < a₂ ∨ b₂ < a₁) :
    List.Disjoint (midSeg v a₁ b₁) (midSeg v a₂ b₂) :=
  h.elim (disjoint_midSeg_of_lt hv) fun hlt ↦ (disjoint_midSeg_of_lt hv hlt).symm

theorem disjoint_midSeg_midSegRev {v : Fin (2 * ℓ) → V} (hv : Injective v) {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ < a₂ ∨ b₂ < a₁) :
    List.Disjoint (midSeg v a₁ b₁) (midSegRev v b₂ a₂) := by
  rw [midSegRev_def, List.disjoint_reverse_right]
  exact disjoint_midSeg_midSeg hv h

theorem disjoint_midSegRev_midSeg {v : Fin (2 * ℓ) → V} (hv : Injective v) {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ < a₂ ∨ b₂ < a₁) :
    List.Disjoint (midSegRev v b₁ a₁) (midSeg v a₂ b₂) := by
  rw [midSegRev_def, List.disjoint_reverse_left]
  exact disjoint_midSeg_midSeg hv h

theorem disjoint_midSegRev_midSegRev {v : Fin (2 * ℓ) → V} (hv : Injective v) {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ < a₂ ∨ b₂ < a₁) :
    List.Disjoint (midSegRev v b₁ a₁) (midSegRev v b₂ a₂) := by
  rw [midSegRev_def, midSegRev_def, List.disjoint_reverse_left, List.disjoint_reverse_right]
  exact disjoint_midSeg_midSeg hv h

end Segments

/-! ### Section 2: Alternating List Properties of Segments and Parity-Clean Splicing -/

section AlternatingSegmentsAndSplicing

variable {V : Type*} {D : Digraph V} {ℓ : ℕ}

/-- Every forward segment `midSeg v a b` (`1 ≤ a ≤ b ≤ 2 * ℓ`) of an internal blow-up chain is an
alternating vertex list starting in direction `decide (a % 2 = 0)`. -/
theorem isAlternatingList_midSeg {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList (decide (a % 2 = 0)) (midSeg v a b) := by
  refine ⟨midSeg_ne_nil ha hab hb, nodup_midSeg hv a b, ?_⟩
  have hchain := (hc.take b).drop (a - 1)
  have hdir : (if (a - 1) % 2 = 0 then false else !false) = decide (a % 2 = 0) := by
    by_cases ha2 : a % 2 = 0
    · simp [ha2, show (a - 1) % 2 ≠ 0 by omega]
    · simp [ha2, show (a - 1) % 2 = 0 by omega]
  rwa [hdir, ← midSeg_def] at hchain

theorem isAlternatingList_midSeg_odd {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha_odd : a % 2 = 1) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList false (midSeg v a b) := by
  simpa [show a % 2 ≠ 0 by omega] using
    isAlternatingList_midSeg hv hc (by omega) hab hb

theorem isAlternatingList_midSeg_even {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha : 1 ≤ a) (ha_even : a % 2 = 0) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList true (midSeg v a b) := by
  simpa [ha_even] using isAlternatingList_midSeg hv hc ha hab hb

/-- Every reversed segment `midSegRev v b a` (`1 ≤ a ≤ b ≤ 2 * ℓ`) of an internal blow-up chain
is an alternating vertex list starting in direction `decide (b % 2 = 0)`. -/
theorem isAlternatingList_midSegRev {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList (decide (b % 2 = 0)) (midSegRev v b a) := by
  have hrev := isAlternatingList_reverseList (isAlternatingList_midSeg hv hc ha hab hb)
  rw [length_midSeg ha hb, reverse_midSeg] at hrev
  have hdir :
      (if (b + 1 - a - 1) % 2 = 0 then decide (a % 2 = 0) else !decide (a % 2 = 0)) =
        decide (b % 2 = 0) := by
    by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
    · simp [ha2, hb2, show (b + 1 - a - 1) % 2 = 0 by omega]
    · simp [ha2, hb2, show (b + 1 - a - 1) % 2 ≠ 0 by omega]
    · simp [ha2, hb2, show (b + 1 - a - 1) % 2 ≠ 0 by omega]
    · simp [ha2, hb2, show (b + 1 - a - 1) % 2 = 0 by omega]
  rwa [hdir] at hrev

theorem isAlternatingList_midSegRev_even {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) (hb_even : b % 2 = 0) :
    D.IsAlternatingList true (midSegRev v b a) := by
  simpa [hb_even] using isAlternatingList_midSegRev hv hc ha hab hb

theorem isAlternatingList_midSegRev_odd {v : Fin (2 * ℓ) → V} (hv : Injective v)
    (hc : D.IsAlternatingChain false (List.ofFn v)) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) (hb_odd : b % 2 = 1) :
    D.IsAlternatingList false (midSegRev v b a) := by
  simpa [show b % 2 ≠ 0 by omega] using isAlternatingList_midSegRev hv hc ha hab hb

namespace IsTwoEndAntipathBlowup

theorem notMem_midSeg_of_mem_left {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {x : V} (hx : x ∈ V₀) (a b : ℕ) :
    x ∉ midSeg v a b :=
  notMem_midSeg_of_notMem_blowupMidFinset (Finset.disjoint_left.mp h.disjoint_left_mid hx)

theorem notMem_midSegRev_of_mem_left {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {x : V} (hx : x ∈ V₀) (b a : ℕ) :
    x ∉ midSegRev v b a :=
  notMem_midSegRev_of_notMem_blowupMidFinset (Finset.disjoint_left.mp h.disjoint_left_mid hx)

theorem notMem_midSeg_of_mem_right {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {y : V} (hy : y ∈ V_last) (a b : ℕ) :
    y ∉ midSeg v a b :=
  notMem_midSeg_of_notMem_blowupMidFinset (Finset.disjoint_left.mp h.disjoint_right_mid hy)

theorem notMem_midSegRev_of_mem_right {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {y : V} (hy : y ∈ V_last) (b a : ℕ) :
    y ∉ midSegRev v b a :=
  notMem_midSegRev_of_notMem_blowupMidFinset (Finset.disjoint_left.mp h.disjoint_right_mid hy)

theorem isAlternatingList_midSeg {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList (decide (a % 2 = 0)) (midSeg v a b) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSeg h.injective_mid h.isAlternatingChain_mid
    ha hab hb

theorem isAlternatingList_midSeg_odd {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha_odd : a % 2 = 1) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList false (midSeg v a b) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSeg_odd h.injective_mid h.isAlternatingChain_mid
    ha_odd hab hb

theorem isAlternatingList_midSeg_even {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha : 1 ≤ a) (ha_even : a % 2 = 0) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList true (midSeg v a b) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSeg_even h.injective_mid h.isAlternatingChain_mid
    ha ha_even hab hb

theorem isAlternatingList_midSegRev {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList (decide (b % 2 = 0)) (midSegRev v b a) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSegRev h.injective_mid h.isAlternatingChain_mid
    ha hab hb

theorem isAlternatingList_midSegRev_even {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {V_last : Finset V} (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) (hb_even : b % 2 = 0) :
    D.IsAlternatingList true (midSegRev v b a) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSegRev_even h.injective_mid
    h.isAlternatingChain_mid ha hab hb hb_even

theorem isAlternatingList_midSegRev_odd {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (h : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ℓ) (hb_odd : b % 2 = 1) :
    D.IsAlternatingList false (midSegRev v b a) :=
  Papers.arxiv_2607_24738.isAlternatingList_midSegRev_odd h.injective_mid
    h.isAlternatingChain_mid ha hab hb hb_odd

end IsTwoEndAntipathBlowup

/-- Concatenating two disjoint alternating vertex lists of the same starting direction `b` when
`L₁.length` is even. -/
theorem isAlternatingList_append_of_even_length {b : Bool} {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList b L₁) (h₂ : D.IsAlternatingList b L₂)
    (heven : L₁.length % 2 = 0) (hdisj : List.Disjoint L₁ L₂)
    (harc : if b then D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil)
      else D.Adj (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)) :
    D.IsAlternatingList b (L₁ ++ L₂) := by
  have hpos := h₁.length_pos
  have hpred : (L₁.length - 1) % 2 ≠ 0 := by omega
  exact isAlternatingList_append h₁ h₂ hdisj
    (by cases b <;> simpa [hpred] using harc) (by simp [heven])

theorem isAlternatingList_append_true_of_even {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList true L₁) (h₂ : D.IsAlternatingList true L₂)
    (heven : L₁.length % 2 = 0) (hdisj : List.Disjoint L₁ L₂)
    (harc : D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil)) :
    D.IsAlternatingList true (L₁ ++ L₂) :=
  isAlternatingList_append_of_even_length h₁ h₂ heven hdisj harc

theorem isAlternatingList_append_false_of_even {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList false L₁) (h₂ : D.IsAlternatingList false L₂)
    (heven : L₁.length % 2 = 0) (hdisj : List.Disjoint L₁ L₂)
    (harc : D.Adj (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)) :
    D.IsAlternatingList false (L₁ ++ L₂) :=
  isAlternatingList_append_of_even_length h₁ h₂ heven hdisj harc

/-- Concatenating two disjoint alternating vertex lists of opposite starting directions `b` and
`!b` when `L₁.length` is odd. -/
theorem isAlternatingList_append_of_odd_length {b : Bool} {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList b L₁) (h₂ : D.IsAlternatingList (!b) L₂)
    (hodd : L₁.length % 2 = 1) (hdisj : List.Disjoint L₁ L₂)
    (harc : if b then D.Adj (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)
      else D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil)) :
    D.IsAlternatingList b (L₁ ++ L₂) := by
  have hpred : (L₁.length - 1) % 2 = 0 := by omega
  exact isAlternatingList_append h₁ h₂ hdisj
    (by cases b <;> simpa [hpred] using harc) (by simp [show L₁.length % 2 ≠ 0 by omega])

theorem isAlternatingList_append_true_of_odd {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList true L₁) (h₂ : D.IsAlternatingList false L₂)
    (hodd : L₁.length % 2 = 1) (hdisj : List.Disjoint L₁ L₂)
    (harc : D.Adj (L₁.getLast h₁.ne_nil) (L₂.head h₂.ne_nil)) :
    D.IsAlternatingList true (L₁ ++ L₂) :=
  isAlternatingList_append_of_odd_length h₁ h₂ hodd hdisj harc

theorem isAlternatingList_append_false_of_odd {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList false L₁) (h₂ : D.IsAlternatingList true L₂)
    (hodd : L₁.length % 2 = 1) (hdisj : List.Disjoint L₁ L₂)
    (harc : D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil)) :
    D.IsAlternatingList false (L₁ ++ L₂) :=
  isAlternatingList_append_of_odd_length h₁ h₂ hodd hdisj harc

theorem isAlternatingList_append_singleton_of_even {b : Bool} {L : List V} {u : V}
    (hL : D.IsAlternatingList b L) (heven : L.length % 2 = 0) (hu : u ∉ L)
    (harc : if b then D.Adj u (L.getLast hL.ne_nil) else D.Adj (L.getLast hL.ne_nil) u) :
    D.IsAlternatingList b (L ++ [u]) :=
  isAlternatingList_append_of_even_length hL (isAlternatingList_singleton D b u) heven
    (List.disjoint_singleton.mpr hu) (by cases b <;> simpa using harc)

theorem isAlternatingList_append_singleton_of_odd {b : Bool} {L : List V} {u : V}
    (hL : D.IsAlternatingList b L) (hodd : L.length % 2 = 1) (hu : u ∉ L)
    (harc : if b then D.Adj (L.getLast hL.ne_nil) u else D.Adj u (L.getLast hL.ne_nil)) :
    D.IsAlternatingList b (L ++ [u]) :=
  isAlternatingList_append_of_odd_length hL (isAlternatingList_singleton D (!b) u) hodd
    (List.disjoint_singleton.mpr hu) (by cases b <;> simpa using harc)

end AlternatingSegmentsAndSplicing

/-! ### Section 3: Anticycle and Two-End Antipath Blow-up Builders -/

section Builders

variable {V : Type*} {D : Digraph V}

/-- Any forward-starting alternating vertex list `L` of even length `2 * m` (`2 ≤ m`) with closing
arc `D.Adj L.head L.getLast` witnesses a `(2 * m)`-anticycle in `D`. -/
theorem containsAnticycle_of_isAlternatingList {m : ℕ} (hm : 2 ≤ m) {L : List V}
    (hL : D.IsAlternatingList true L) (hlen : L.length = 2 * m)
    (hclose : D.Adj (L.head hL.ne_nil) (L.getLast hL.ne_nil)) :
    D.ContainsAnticycle (2 * m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [containsAnticycle_iff, show (2 * m) / 2 = m by omega]
  refine ⟨⟨m, by ring⟩, by omega, ⟨?_⟩⟩
  refine
    { toHom :=
        { toFun := fun x : ZMod (2 * m) ↦ L[x.val]'(by have := ZMod.val_lt x; omega)
          map_rel' := fun {x y} hadj ↦ ?_ }
      injective' := fun {x y} hxy ↦ ZMod.val_injective _ (hL.nodup.getElem_inj_iff.mp hxy) }
  have hchain := isAlternatingChain_iff_forall_getElem.mp hL.isAlternatingChain
  have hx_lt := ZMod.val_lt x
  have hy_lt := ZMod.val_lt y
  rcases (anticycle_adj m x y).mp hadj with ⟨rfl, hx_even⟩ | ⟨rfl, hy_odd⟩
  · have hx1_lt : x.val + 1 < 2 * m := by omega
    have hval1 : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
        Nat.mod_eq_of_lt hx1_lt]
    have hstep := hchain x.val (by omega)
    simp only [hx_even, ↓reduceIte] at hstep
    simpa [hval1] using hstep
  · by_cases hy1_lt : y.val + 1 < 2 * m
    · have hval1 : (y + 1).val = y.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
          Nat.mod_eq_of_lt hy1_lt]
      have hstep := hchain y.val (by omega)
      simp only [show y.val % 2 ≠ 0 by omega, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true] at hstep
      simpa [hval1] using hstep
    · have hy_eq : y.val = 2 * m - 1 := by omega
      have hval1 : (y + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
          show y.val + 1 = 2 * m by omega, Nat.mod_self]
      have hhead : L[0]'(by omega) = L.head hL.ne_nil := (List.head_eq_getElem hL.ne_nil).symm
      have hlast : L[2 * m - 1]'(by omega) = L.getLast hL.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      simpa [hval1, hy_eq, hhead, hlast] using hclose

/-- Any backward-starting alternating vertex list `L` of even length `2 * m` (`2 ≤ m`) with
closing arc `D.Adj L.getLast L.head` witnesses a `(2 * m)`-anticycle in `D`. -/
theorem containsAnticycle_of_isAlternatingList_false {m : ℕ} (hm : 2 ≤ m) {L : List V}
    (hL : D.IsAlternatingList false L) (hlen : L.length = 2 * m)
    (hclose : D.Adj (L.getLast hL.ne_nil) (L.head hL.ne_nil)) :
    D.ContainsAnticycle (2 * m) :=
  (containsAnticycle_reverse_iff D (2 * m)).mp
    (containsAnticycle_of_isAlternatingList hm
      (isAlternatingList_reverse_iff.mpr (by simpa using hL)) hlen hclose)

/-- Construct a two-end antipath blow-up with two end sets `V₀` and `V_last` from a
backward-starting alternating list `M` of length `2 * ℓ` (`1 ≤ ℓ`). -/
theorem isTwoEndAntipathBlowup_of_alternatingList {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {V₀ V_last : Finset V} (hV₀ : V₀.Nonempty) (hV_last : V_last.Nonempty)
    (hdisj_ends : Disjoint V₀ V_last) {M : List V} (hM : D.IsAlternatingList false M)
    (hlen : M.length = 2 * ℓ) (hdisj_left : ∀ x ∈ V₀, x ∉ M)
    (hdisj_right : ∀ y ∈ V_last, y ∉ M)
    (hadj_left : ∀ x ∈ V₀, D.Adj x (M.head hM.ne_nil))
    (hadj_right : ∀ y ∈ V_last, D.Adj (M.getLast hM.ne_nil) y) :
    IsTwoEndAntipathBlowup D ℓ V₀ (fun i : Fin (2 * ℓ) ↦ M[i.val]'(by omega)) V_last := by
  refine IsTwoEndAntipathBlowup.ofList hℓ hV₀ hV_last hdisj_ends hlen hM.nodup
    hM.isAlternatingChain hdisj_left hdisj_right (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rw [← List.head_eq_getElem hM.ne_nil]
    exact hadj_left x hx
  · have hlast : M[2 * ℓ - 1]'(by omega) = M.getLast hM.ne_nil := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast]
    exact hadj_right y hy

/-- Construct a two-end antipath blow-up with left end set `W` and singleton right end
`{M.getLast}` from a backward-starting alternating list `M` of length `2 * ℓ + 1` (`1 ≤ ℓ`). -/
theorem isTwoEndAntipathBlowup_left_of_alternatingList {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : Finset V} (hW : W.Nonempty) {M : List V} (hM : D.IsAlternatingList false M)
    (hlen : M.length = 2 * ℓ + 1) (hdisj : ∀ x ∈ W, x ∉ M)
    (hadj : ∀ x ∈ W, D.Adj x (M.head hM.ne_nil)) :
    IsTwoEndAntipathBlowup D ℓ W
      (fun i : Fin (2 * ℓ) ↦ M.dropLast[i.val]'(by rw [List.length_dropLast, hlen]; omega))
      {M.getLast hM.ne_nil} := by
  have hdisj_ends : Disjoint W {M.getLast hM.ne_nil} :=
    Finset.disjoint_singleton_right.mpr fun hmem ↦ hdisj _ hmem (List.getLast_mem hM.ne_nil)
  have hdrop_eq : M.dropLast = M.take (2 * ℓ) := by rw [List.dropLast_eq_take, hlen]; simp
  have hdrop_list : D.IsAlternatingList false M.dropLast := by
    rw [hdrop_eq]; exact hM.take (by omega)
  have hdrop_len : M.dropLast.length = 2 * ℓ := by rw [List.length_dropLast, hlen]; simp
  have hdisj_left : ∀ x ∈ W, x ∉ M.dropLast := fun x hx hm ↦
    hdisj x hx ((List.dropLast_sublist M).mem hm)
  have hdisj_right : ∀ y ∈ ({M.getLast hM.ne_nil} : Finset V), y ∉ M.dropLast := by
    intro y hy hm; rw [Finset.mem_singleton] at hy; subst hy
    have hnodup_app : (M.dropLast ++ [M.getLast hM.ne_nil]).Nodup := by
      rw [List.dropLast_append_getLast hM.ne_nil]; exact hM.nodup
    exact (List.nodup_append.mp hnodup_app).2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl
  have hadj_left : ∀ x ∈ W, D.Adj x (M.dropLast.head hdrop_list.ne_nil) := by
    intro x hx
    have hhead : M.dropLast.head hdrop_list.ne_nil = M.head hM.ne_nil := by
      rw [List.head_eq_getElem, List.getElem_of_eq hdrop_eq, List.getElem_take,
        List.head_eq_getElem]
    rw [hhead]; exact hadj x hx
  have hadj_right : ∀ y ∈ ({M.getLast hM.ne_nil} : Finset V),
      D.Adj (M.dropLast.getLast hdrop_list.ne_nil) y := by
    intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    have hchain := (isAlternatingList_iff_forall_getElem.mp hM).2.2 (2 * ℓ - 1) (by omega)
    simp only [show (2 * ℓ - 1) % 2 ≠ 0 by omega, ↓reduceIte, Bool.not_false] at hchain
    have h1 : M.dropLast.getLast hdrop_list.ne_nil = M[2 * ℓ - 1]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_of_eq hdrop_eq, List.getElem_take]
      congr 1; omega
    have h2 : M.getLast hM.ne_nil = M[2 * ℓ]'(by omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [h1, h2]
    simpa [show 2 * ℓ - 1 + 1 = 2 * ℓ by omega] using hchain
  exact isTwoEndAntipathBlowup_of_alternatingList hℓ hW (Finset.singleton_nonempty _) hdisj_ends
    hdrop_list hdrop_len hdisj_left hdisj_right hadj_left hadj_right

/-- Construct a two-end antipath blow-up with singleton left end `{M.head}` and right end set `W`
from a forward-starting alternating list `M` of length `2 * ℓ + 1` (`1 ≤ ℓ`). -/
theorem isTwoEndAntipathBlowup_right_of_alternatingList {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : Finset V} (hW : W.Nonempty) {M : List V} (hM : D.IsAlternatingList true M)
    (hlen : M.length = 2 * ℓ + 1) (hdisj : ∀ y ∈ W, y ∉ M)
    (hadj : ∀ y ∈ W, D.Adj (M.getLast hM.ne_nil) y) :
    IsTwoEndAntipathBlowup D ℓ {M.head hM.ne_nil}
      (fun i : Fin (2 * ℓ) ↦ (M.drop 1)[i.val]'(by rw [List.length_drop, hlen]; omega)) W := by
  have hdisj_ends : Disjoint {M.head hM.ne_nil} W :=
    Finset.disjoint_singleton_left.mpr fun hmem ↦ hdisj _ hmem (List.head_mem hM.ne_nil)
  have hdrop_list : D.IsAlternatingList false (M.drop 1) := by
    simpa using hM.drop (m := 1) (by omega)
  have hdrop_len : (M.drop 1).length = 2 * ℓ := by rw [List.length_drop, hlen]; simp
  have hdisj_left : ∀ x ∈ ({M.head hM.ne_nil} : Finset V), x ∉ M.drop 1 := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    cases M with
    | nil => exact absurd rfl hM.ne_nil
    | cons a as => simpa using (List.nodup_cons.mp hM.nodup).1
  have hdisj_right : ∀ y ∈ W, y ∉ M.drop 1 := fun y hy hm ↦
    hdisj y hy ((List.drop_sublist 1 M).mem hm)
  have hadj_left : ∀ x ∈ ({M.head hM.ne_nil} : Finset V),
      D.Adj x ((M.drop 1).head hdrop_list.ne_nil) := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    have hchain := (isAlternatingList_iff_forall_getElem.mp hM).2.2 0 (by omega)
    simp only [Nat.zero_mod, ↓reduceIte] at hchain
    rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_drop]
    simpa using hchain
  have hadj_right : ∀ y ∈ W, D.Adj ((M.drop 1).getLast hdrop_list.ne_nil) y := by
    intro y hy
    have hlast : (M.drop 1).getLast hdrop_list.ne_nil = M.getLast hM.ne_nil := by
      rw [List.getLast_eq_getElem, List.getElem_drop, List.getLast_eq_getElem]
      congr 1; omega
    rw [hlast]; exact hadj y hy
  exact isTwoEndAntipathBlowup_of_alternatingList hℓ (Finset.singleton_nonempty _) hW hdisj_ends
    hdrop_list hdrop_len hdisj_left hdisj_right hadj_left hadj_right

theorem mem_blowupMidFinset_getElem {ℓ : ℕ} {M : List V} (hlen : M.length = 2 * ℓ) {z : V} :
    z ∈ blowupMidFinset (fun i : Fin (2 * ℓ) ↦ M[i.val]'(by omega)) ↔ z ∈ M := by
  rw [mem_blowupMidFinset, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, by omega, hi⟩, fun ⟨k, hk, hzk⟩ ↦ ⟨⟨k, by omega⟩, hzk⟩⟩

end Builders

end Papers.arxiv_2607_24738
