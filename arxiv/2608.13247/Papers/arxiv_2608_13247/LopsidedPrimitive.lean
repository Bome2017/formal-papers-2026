module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import PaperLib.Algebra.Polynomial.GammaPositivity
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2608_13247.LopsidedDiagram

/-!
# Primitive Lopsided Diagrams and Fiber Generating-Polynomial Identity

This module formalizes primitive dot-circle-box diagrams and the primitive fiber retraction from
Section 3 of Krishna Menon, *"Gamma-positivity for octopuses: a bijective
proof"*, `arXiv:2608.13247v1`:

1. **Primitive lopsided diagrams** (`LopsidedDiagram.IsPrimitive`, `LopsidedDiagram.toPrimitive`):
   a diagram is primitive when every black-circled dot lies inside a box and no vertical line
   carries two red circles (`Disjoint O.redDots O.redLabels`). Deleting black circles outside
   boxes and vertical red pairs gives the idempotent retraction `LopsidedDiagram.toPrimitive`.
2. **Fiber bijection and fiber polynomial** (`lopsidedPrimitiveFiberEquiv`,
   `circledDotCount_lopsidedPrimitiveFiberEquiv_symm`, `sum_fiber_lopsidedToPrimitive`): each
   fiber `{O | O.toPrimitive = P}` is bijectively indexed by subsets `M` disjoint from
   `P.boxedDots ∪ P.redDots ∪ P.redLabels` and sums to
   `Polynomial.gammaBasis R n P.circledDotCount`.

## Main declarations

- `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive.card_blackDots`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive.boxes_card_le_circledDotCount`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive.card_redDots`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive.card_redLabels`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.IsPrimitive.two_mul_circledDotCount_le`
- `Papers.arxiv_2608_13247.LopsidedDiagram.toPrimitive`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.isPrimitive_toPrimitive`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.toPrimitive_eq_self_iff_isPrimitive`
- `Papers.arxiv_2608_13247.lopsidedPrimitiveFiberEquiv`,
  `Papers.arxiv_2608_13247.circledDotCount_lopsidedPrimitiveFiberEquiv_symm`,
  `Papers.arxiv_2608_13247.sum_fiber_lopsidedToPrimitive`

## Source correspondence

- `arXiv:2608.13247v1`, Section 3 (`\label{lopsec}`, primitive lopsided objects, retraction,
  and fiber polynomial $t^{|P|} (1 + t)^{n - 2 |P|}$): `LopsidedDiagram.IsPrimitive`,
  `LopsidedDiagram.toPrimitive`, `lopsidedPrimitiveFiberEquiv`,
  `circledDotCount_lopsidedPrimitiveFiberEquiv_symm`, `sum_fiber_lopsidedToPrimitive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Primitive lopsided diagrams and retraction -/

namespace LopsidedDiagram

section Primitive

variable {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}

/-- A diagram `O : LopsidedDiagram n k₁ k₂ hk` is *primitive* if every black-circled dot lies
inside a box (`O.blackDots ⊆ O.boxedDots`) and `Disjoint O.redDots O.redLabels`. -/
def IsPrimitive (O : LopsidedDiagram n k₁ k₂ hk) : Prop :=
  O.blackDots ⊆ O.boxedDots ∧ Disjoint O.redDots O.redLabels

/-- Definitional expansion of `LopsidedDiagram.IsPrimitive`. -/
theorem isPrimitive_def (O : LopsidedDiagram n k₁ k₂ hk) :
    O.IsPrimitive = (O.blackDots ⊆ O.boxedDots ∧ Disjoint O.redDots O.redLabels) := rfl

@[simp, grind =]
theorem isPrimitive_iff {O : LopsidedDiagram n k₁ k₂ hk} :
    O.IsPrimitive ↔ O.blackDots ⊆ O.boxedDots ∧ Disjoint O.redDots O.redLabels := Iff.rfl

/-- Decidable predicate instance for `LopsidedDiagram.IsPrimitive`. -/
instance instDecidablePredIsPrimitive : DecidablePred (@IsPrimitive n k₁ k₂ hk) := fun O ↦
  inferInstanceAs (Decidable (O.blackDots ⊆ O.boxedDots ∧ Disjoint O.redDots O.redLabels))

/-- In a primitive diagram, `P.blackDots.card = P.boxes.card`. -/
theorem IsPrimitive.card_blackDots {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive) :
    P.blackDots.card = P.boxes.card := by
  rw [← P.card_blackDots_inter_boxedDots, Finset.inter_eq_left.mpr hP.1]

/-- In a primitive diagram, `P.boxes.card ≤ P.circledDotCount`. -/
theorem IsPrimitive.boxes_card_le_circledDotCount {P : LopsidedDiagram n k₁ k₂ hk}
    (hP : P.IsPrimitive) : P.boxes.card ≤ P.circledDotCount := by
  rw [P.circledDotCount_eq_add, hP.card_blackDots]; exact Nat.le_add_right _ _

/-- In a primitive diagram, `P.redDots.card = P.circledDotCount - P.boxes.card`. -/
theorem IsPrimitive.card_redDots {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive) :
    P.redDots.card = P.circledDotCount - P.boxes.card := by
  have := P.circledDotCount_eq_add; have := hP.card_blackDots; omega

/-- In a primitive diagram, `P.redLabels.card = P.circledDotCount - P.boxes.card`. -/
theorem IsPrimitive.card_redLabels {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive) :
    P.redLabels.card = P.circledDotCount - P.boxes.card := by
  rw [P.card_redLabels, hP.card_redDots]

/-- In a primitive diagram, `(P.boxedDots ∪ P.redDots ∪ P.redLabels).card = 2 * P.circledDotCount`.
-/
theorem IsPrimitive.card_boxedDots_union_redDots_union_redLabels {P : LopsidedDiagram n k₁ k₂ hk}
    (hP : P.IsPrimitive) :
    (P.boxedDots ∪ P.redDots ∪ P.redLabels).card = 2 * P.circledDotCount := by
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨P.disjoint_boxedDots_redLabels, hP.2⟩),
    Finset.card_union_of_disjoint P.disjoint_boxedDots_redDots,
    P.card_boxedDots, P.card_redLabels, P.circledDotCount_eq_add, hP.card_blackDots]
  omega

/-- Every primitive diagram on `Fin n` has `2 * P.circledDotCount ≤ n`. -/
theorem IsPrimitive.two_mul_circledDotCount_le {P : LopsidedDiagram n k₁ k₂ hk}
    (hP : P.IsPrimitive) : 2 * P.circledDotCount ≤ n := by
  rw [← hP.card_boxedDots_union_redDots_union_redLabels]
  simpa using Finset.card_le_univ (P.boxedDots ∪ P.redDots ∪ P.redLabels)

/-- The primitive diagram associated to `O`, obtained by deleting all black circles outside boxes
and deleting all vertical pairs of red-circled dots and labels. -/
def toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) : LopsidedDiagram n k₁ k₂ hk where
  blackDots := O.blackDots ∩ O.boxedDots
  redDots := O.redDots \ O.redLabels
  redLabels := O.redLabels \ O.redDots
  boxes := O.boxes
  disjoint_dots := O.disjoint_dots.mono Finset.inter_subset_left Finset.sdiff_subset
  blackDots_lt d hd := O.blackDots_lt d (Finset.inter_subset_left hd)
  le_redLabels i hi := O.le_redLabels i (Finset.sdiff_subset hi)
  card_redLabels := by
    have h1 := Finset.card_sdiff_add_card_inter O.redLabels O.redDots
    have h2 := Finset.card_sdiff_add_card_inter O.redDots O.redLabels
    rw [Finset.inter_comm] at h1; have := O.card_redLabels; omega
  box_spec j hj := by
    rcases O.box_spec j hj with ⟨hl, hr, hr_red⟩ | ⟨hr, hl, hl_red⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hl, lopsidedPairLeft_mem_boxedDots.mpr hj⟩,
        fun h ↦ hr (Finset.mem_inter.mp h).1, fun h ↦ hr_red (Finset.sdiff_subset h)⟩
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hr, lopsidedPairRight_mem_boxedDots.mpr hj⟩,
        fun h ↦ hl (Finset.mem_inter.mp h).1, fun h ↦ hl_red (Finset.sdiff_subset h)⟩

@[simp] theorem blackDots_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.blackDots = O.blackDots ∩ O.boxedDots := rfl
@[simp] theorem redDots_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.redDots = O.redDots \ O.redLabels := rfl
@[simp] theorem redLabels_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.redLabels = O.redLabels \ O.redDots := rfl
@[simp] theorem boxes_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.boxes = O.boxes := rfl
@[simp] theorem boxedDots_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.boxedDots = O.boxedDots := rfl

/-- `O.toPrimitive` is always primitive. -/
theorem isPrimitive_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) : O.toPrimitive.IsPrimitive :=
  ⟨Finset.inter_subset_right, Finset.disjoint_left.mpr fun _ hd hl ↦
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_sdiff.mp hl).1⟩

/-- `O.toPrimitive = O` if and only if `O` is primitive. -/
@[simp]
theorem toPrimitive_eq_self_iff_isPrimitive {O : LopsidedDiagram n k₁ k₂ hk} :
    O.toPrimitive = O ↔ O.IsPrimitive :=
  ⟨fun h ↦ h ▸ O.isPrimitive_toPrimitive, fun ⟨hb, hr⟩ ↦ LopsidedDiagram.ext
    (Finset.inter_eq_left.mpr hb) (Finset.sdiff_eq_self_of_disjoint hr)
    (Finset.sdiff_eq_self_of_disjoint hr.symm) rfl⟩

/-- `LopsidedDiagram.toPrimitive` is idempotent. -/
@[simp]
theorem toPrimitive_toPrimitive (O : LopsidedDiagram n k₁ k₂ hk) :
    O.toPrimitive.toPrimitive = O.toPrimitive :=
  toPrimitive_eq_self_iff_isPrimitive.mpr O.isPrimitive_toPrimitive

end Primitive

end LopsidedDiagram

/-! ### 2. Primitive fiber bijection and generating-polynomial identity -/

section FiberBijection

private lemma lop_fiber_toFun_disjoint {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P O : LopsidedDiagram n k₁ k₂ hk} (hO : O.toPrimitive = P) :
    Disjoint ((O.blackDots \ O.boxedDots) ∪ (O.redDots ∩ O.redLabels))
      (P.boxedDots ∪ P.redDots ∪ P.redLabels) := by
  subst hO; rw [Finset.disjoint_left]; intro d hd hp
  simp only [LopsidedDiagram.boxedDots_toPrimitive, LopsidedDiagram.redDots_toPrimitive,
    LopsidedDiagram.redLabels_toPrimitive, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter] at hd hp
  rcases hd with ⟨hblk, hnbx⟩ | ⟨hred, hrl⟩ <;> rcases hp with (hbx | ⟨hr', hnrl⟩) | ⟨hl', hnred⟩
  · exact hnbx hbx
  · exact Finset.disjoint_left.mp O.disjoint_dots hblk hr'
  · exact Finset.disjoint_left.mp O.disjoint_blackDots_redLabels hblk hl'
  · exact Finset.disjoint_left.mp O.disjoint_boxedDots_redDots hbx hred
  · exact hnrl hrl
  · exact hnred hred

private lemma lop_fiber_inv_disjoint_dots {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P : LopsidedDiagram n k₁ k₂ hk} {M : Finset (Fin n)}
    (hM : Disjoint M (P.boxedDots ∪ P.redDots ∪ P.redLabels)) :
    Disjoint (P.blackDots ∪ M.filter (fun d ↦ d.1 < k₁ + 2 * k₂))
      (P.redDots ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) := by
  have hdD := hM.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  rw [Finset.disjoint_left]; intro d h1 h2
  simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
  rcases h1 with hb | ⟨hm1, hlt⟩ <;> rcases h2 with hr | ⟨_, hge⟩
  · exact Finset.disjoint_left.mp P.disjoint_dots hb hr
  · exact not_lt_of_ge hge (P.blackDots_lt d hb)
  · exact Finset.disjoint_left.mp hdD hm1 hr
  · omega

private lemma lop_fiber_inv_card_redLabels {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P : LopsidedDiagram n k₁ k₂ hk} {M : Finset (Fin n)}
    (hM : Disjoint M (P.boxedDots ∪ P.redDots ∪ P.redLabels)) :
    (P.redLabels ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)).card =
      (P.redDots ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)).card := by
  rw [Finset.card_union_of_disjoint
      ((hM.mono_right Finset.subset_union_right).symm.mono_right (Finset.filter_subset _ M)),
    Finset.card_union_of_disjoint ((hM.mono_right
      (Finset.subset_union_right.trans Finset.subset_union_left)).symm.mono_right
      (Finset.filter_subset _ M)), P.card_redLabels]

private lemma lop_fiber_inv_box_spec {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P : LopsidedDiagram n k₁ k₂ hk} {M : Finset (Fin n)}
    (hM : Disjoint M (P.boxedDots ∪ P.redDots ∪ P.redLabels)) :
    ∀ j ∈ P.boxes,
      (lopsidedPairLeft hk j ∈ P.blackDots ∪ M.filter (fun d ↦ d.1 < k₁ + 2 * k₂) ∧
        lopsidedPairRight hk j ∉ P.blackDots ∪ M.filter (fun d ↦ d.1 < k₁ + 2 * k₂) ∧
        lopsidedPairRight hk j ∉ P.redDots ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) ∨
      (lopsidedPairRight hk j ∈ P.blackDots ∪ M.filter (fun d ↦ d.1 < k₁ + 2 * k₂) ∧
        lopsidedPairLeft hk j ∉ P.blackDots ∪ M.filter (fun d ↦ d.1 < k₁ + 2 * k₂) ∧
        lopsidedPairLeft hk j ∉ P.redDots ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) := by
  have hdB := hM.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  intro j hj
  have hlM : lopsidedPairLeft hk j ∉ M := fun hm ↦
    Finset.disjoint_left.mp hdB hm (LopsidedDiagram.lopsidedPairLeft_mem_boxedDots.mpr hj)
  have hrM : lopsidedPairRight hk j ∉ M := fun hm ↦
    Finset.disjoint_left.mp hdB hm (LopsidedDiagram.lopsidedPairRight_mem_boxedDots.mpr hj)
  rcases P.box_spec j hj with ⟨hl, hr, hr_red⟩ | ⟨hr, hl, hl_red⟩
  · exact Or.inl ⟨Finset.mem_union.mpr (Or.inl hl), by simp [hr, hrM], by simp [hr_red, hrM]⟩
  · exact Or.inr ⟨Finset.mem_union.mpr (Or.inl hr), by simp [hl, hlM], by simp [hl_red, hlM]⟩

/-- Computable fiber bijection between diagrams `O : LopsidedDiagram n k₁ k₂ hk` with
`O.toPrimitive = P` (for a primitive diagram `P`) and subsets `M ⊆ Fin n` disjoint from
`P.boxedDots ∪ P.redDots ∪ P.redLabels`. -/
def lopsidedPrimitiveFiberEquiv {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive) :
    {O : LopsidedDiagram n k₁ k₂ hk // O.toPrimitive = P} ≃
      {M : Finset (Fin n) // Disjoint M (P.boxedDots ∪ P.redDots ∪ P.redLabels)} where
  toFun O := ⟨(O.1.blackDots \ O.1.boxedDots) ∪ (O.1.redDots ∩ O.1.redLabels),
    by exact lop_fiber_toFun_disjoint O.2⟩
  invFun M :=
    ⟨{ blackDots := P.blackDots ∪ M.1.filter (fun d ↦ d.1 < k₁ + 2 * k₂)
       redDots := P.redDots ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)
       redLabels := P.redLabels ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)
       boxes := P.boxes
       disjoint_dots := by exact lop_fiber_inv_disjoint_dots M.2
       blackDots_lt := fun d hd ↦ (Finset.mem_union.mp hd).elim (P.blackDots_lt d)
         fun hm ↦ (Finset.mem_filter.mp hm).2
       le_redLabels := fun i hi ↦ (Finset.mem_union.mp hi).elim (P.le_redLabels i)
         fun hm ↦ (Finset.mem_filter.mp hm).2
       card_redLabels := by exact lop_fiber_inv_card_redLabels M.2
       box_spec := by exact lop_fiber_inv_box_spec M.2 },
     by
       have hdB := M.2.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
       have hdD := M.2.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
       have hdL := M.2.mono_right Finset.subset_union_right
       ext d
       · change d ∈ (P.blackDots ∪ M.1.filter (fun x ↦ x.1 < k₁ + 2 * k₂)) ∩ P.boxedDots ↔ _
         simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
         exact ⟨fun ⟨h, hbx⟩ ↦ h.elim id fun ⟨hm, _⟩ ↦ absurd hbx (Finset.disjoint_left.mp hdB hm),
           fun hb ↦ ⟨Or.inl hb, hP.1 hb⟩⟩
       · change d ∈ (P.redDots ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) \
             (P.redLabels ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) ↔ d ∈ P.redDots
         simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
         exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hm ↦ absurd (Or.inr hm) h2, fun hd ↦ ⟨Or.inl hd,
           fun h ↦ h.elim (Finset.disjoint_left.mp hP.2 hd)
             fun ⟨hm, _⟩ ↦ Finset.disjoint_left.mp hdD hm hd⟩⟩
       · change d ∈ (P.redLabels ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) \
             (P.redDots ∪ M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) ↔ d ∈ P.redLabels
         simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
         exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hm ↦ absurd (Or.inr hm) h2, fun hl ↦ ⟨Or.inl hl,
           fun h ↦ h.elim (fun hd ↦ Finset.disjoint_left.mp hP.2 hd hl)
             fun ⟨hm, _⟩ ↦ Finset.disjoint_left.mp hdL hm hl⟩⟩
       · rfl⟩
  left_inv := by
    rintro ⟨O, rfl⟩; apply Subtype.ext; ext d
    · change d ∈ (O.blackDots ∩ O.boxedDots) ∪
          ((O.blackDots \ O.boxedDots) ∪ (O.redDots ∩ O.redLabels)).filter
            (fun x ↦ x.1 < k₁ + 2 * k₂) ↔ d ∈ O.blackDots
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left fun ⟨h', hlt⟩ ↦ h'.elim And.left
          fun ⟨_, hrl⟩ ↦ absurd hlt (not_lt.mpr (O.le_redLabels d hrl)),
        fun hb ↦ if hbx : d ∈ O.boxedDots then Or.inl ⟨hb, hbx⟩
          else Or.inr ⟨Or.inl ⟨hb, hbx⟩, O.blackDots_lt d hb⟩⟩
    · change d ∈ (O.redDots \ O.redLabels) ∪
          ((O.blackDots \ O.boxedDots) ∪ (O.redDots ∩ O.redLabels)).filter
            (fun i ↦ k₁ + 2 * k₂ ≤ i.1) ↔ d ∈ O.redDots
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left fun ⟨h', hge⟩ ↦ h'.elim
          (fun ⟨hb, _⟩ ↦ absurd (O.blackDots_lt d hb) (not_lt.mpr hge)) And.left,
        fun hr ↦ if hrl : d ∈ O.redLabels then Or.inr ⟨Or.inr ⟨hr, hrl⟩, O.le_redLabels d hrl⟩
          else Or.inl ⟨hr, hrl⟩⟩
    · change d ∈ (O.redLabels \ O.redDots) ∪
          ((O.blackDots \ O.boxedDots) ∪ (O.redDots ∩ O.redLabels)).filter
            (fun i ↦ k₁ + 2 * k₂ ≤ i.1) ↔ d ∈ O.redLabels
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left fun ⟨h', hge⟩ ↦ h'.elim
          (fun ⟨hb, _⟩ ↦ absurd (O.blackDots_lt d hb) (not_lt.mpr hge)) And.right,
        fun hl ↦ if hr : d ∈ O.redDots then Or.inr ⟨Or.inr ⟨hr, hl⟩, O.le_redLabels d hl⟩
          else Or.inl ⟨hl, hr⟩⟩
    · rfl
  right_inv := by
    rintro ⟨M, hM⟩
    have hdB := hM.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    apply Subtype.ext; ext d
    change d ∈ ((P.blackDots ∪ M.filter (fun x ↦ x.1 < k₁ + 2 * k₂)) \ P.boxedDots) ∪
        ((P.redDots ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)) ∩
          (P.redLabels ∪ M.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1))) ↔ d ∈ M
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, hnbx⟩ ↦ h1.elim (fun hb ↦ absurd (hP.1 hb) hnbx) And.left)
        fun ⟨h1, h2⟩ ↦ h1.elim
          (fun hr ↦ h2.elim (fun hl ↦ absurd hl (Finset.disjoint_left.mp hP.2 hr)) And.left)
          And.left,
      fun hm ↦ if hlt : d.1 < k₁ + 2 * k₂ then Or.inl ⟨Or.inr ⟨hm, hlt⟩,
          Finset.disjoint_left.mp hdB hm⟩
        else Or.inr ⟨Or.inr ⟨hm, not_lt.mp hlt⟩, Or.inr ⟨hm, not_lt.mp hlt⟩⟩⟩

/-- Under `(lopsidedPrimitiveFiberEquiv hP).symm`, inserting `M` increases `P.circledDotCount` by
`M.1.card`. -/
@[simp]
theorem circledDotCount_lopsidedPrimitiveFiberEquiv_symm {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive)
    (M : {M : Finset (Fin n) // Disjoint M (P.boxedDots ∪ P.redDots ∪ P.redLabels)}) :
    ((lopsidedPrimitiveFiberEquiv hP).symm M).1.circledDotCount =
      P.circledDotCount + M.1.card := by
  have hdB :=
    ((M.2.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)).mono_right
      hP.1).symm.mono_right (Finset.filter_subset (fun d : Fin n ↦ d.1 < k₁ + 2 * k₂) M.1)
  have hdR := (M.2.mono_right (Finset.subset_union_right.trans
    Finset.subset_union_left)).symm.mono_right
    (Finset.filter_subset (fun i : Fin n ↦ k₁ + 2 * k₂ ≤ i.1) M.1)
  have hMpart : (M.1.filter (fun d ↦ d.1 < k₁ + 2 * k₂)).card +
      (M.1.filter (fun i ↦ k₁ + 2 * k₂ ≤ i.1)).card = M.1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; by_cases hlt : d.1 < k₁ + 2 * k₂ <;> simp [hlt, not_lt.mp]
    · rw [Finset.disjoint_left]; intro d h1 h2; simp at h1 h2; omega
  rw [LopsidedDiagram.circledDotCount_eq_add, P.circledDotCount_eq_add]
  simp only [lopsidedPrimitiveFiberEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.card_union_of_disjoint hdB, Finset.card_union_of_disjoint hdR]; omega

private lemma lop_sum_powerset_X_pow (R : Type*) [Semiring R] {n : ℕ} (U : Finset (Fin n)) :
    (∑ M ∈ U.powerset, (X : R[X]) ^ M.card) = (1 + X) ^ U.card := by
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hmul : (∑ t ∈ s.powerset, (X : R[X]) ^ (insert a t).card) =
          X * ∑ t ∈ s.powerset, (X : R[X]) ^ t.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp ht h)), pow_succ']
      rw [hmul, ih, Finset.card_insert_of_notMem ha, pow_succ', one_add_mul]
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
      have h2 : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) heq
    · rw [Finset.disjoint_left]; intro t ht₁ ht₂
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht₂
      exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

/-- Fiber generating-polynomial identity: summing `X ^ O.circledDotCount` over `O.toPrimitive = P`
for a primitive diagram `P` yields `Polynomial.gammaBasis R n P.circledDotCount`. -/
theorem sum_fiber_lopsidedToPrimitive (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    {hk : k₁ + 2 * k₂ ≤ n} {P : LopsidedDiagram n k₁ k₂ hk} (hP : P.IsPrimitive) :
    (∑ O : LopsidedDiagram n k₁ k₂ hk with O.toPrimitive = P, (X : R[X]) ^ O.circledDotCount) =
      Polynomial.gammaBasis R n P.circledDotCount := by
  let B := P.boxedDots ∪ P.redDots ∪ P.redLabels
  let U := Finset.univ \ B
  let e₁ : {O : LopsidedDiagram n k₁ k₂ hk //
      O ∈ Finset.univ.filter (fun O ↦ O.toPrimitive = P)} ≃
      {O : LopsidedDiagram n k₁ k₂ hk // O.toPrimitive = P} :=
    ⟨fun O ↦ ⟨O.1, (Finset.mem_filter.mp O.2).2⟩,
      fun O ↦ ⟨O.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {M : Finset (Fin n) // Disjoint M B} ≃ {M : Finset (Fin n) // M ∈ U.powerset} :=
    ⟨fun M ↦ ⟨M.1, Finset.mem_powerset.mpr (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, M.2⟩)⟩,
      fun M ↦ ⟨M.1, (Finset.subset_sdiff.mp (Finset.mem_powerset.mp M.2)).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Finset.sum_attach, show (∑ x ∈ (Finset.univ.filter (fun O : LopsidedDiagram n k₁ k₂ hk ↦
        O.toPrimitive = P)).attach, (X : R[X]) ^ x.1.circledDotCount) =
      ∑ y ∈ U.powerset.attach, (X : R[X]) ^ (P.circledDotCount + y.1.card) by
    rw [← Finset.univ_eq_attach, ← Finset.univ_eq_attach]
    refine Fintype.sum_equiv ((e₁.trans (lopsidedPrimitiveFiberEquiv hP)).trans e₂) _ _ fun x ↦ ?_
    have hs := circledDotCount_lopsidedPrimitiveFiberEquiv_symm hP
      (lopsidedPrimitiveFiberEquiv hP (e₁ x))
    rw [Equiv.symm_apply_apply] at hs; exact congrArg ((X : R[X]) ^ ·) hs,
    Finset.sum_attach U.powerset (fun M ↦ (X : R[X]) ^ (P.circledDotCount + M.card)),
    show (∑ M ∈ U.powerset, (X : R[X]) ^ (P.circledDotCount + M.card)) =
      (X : R[X]) ^ P.circledDotCount * ∑ M ∈ U.powerset, (X : R[X]) ^ M.card by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _,
    lop_sum_powerset_X_pow, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
    Fintype.card_fin, hP.card_boxedDots_union_redDots_union_redLabels, Polynomial.gammaBasis_def]

end FiberBijection

end Papers.arxiv_2608_13247
