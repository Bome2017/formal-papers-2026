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

public import Papers.arxiv_2608_13247.Defs
public import Papers.arxiv_2608_13247.TailBijection

/-!
# Lopsided Dot-Circle-Box Diagrams and Weight-Preserving Bijection

This module formalizes Definition 3.3 and the weight-preserving bijection (Example 3.2) from
Section 3 of Krishna Menon, *"Gamma-positivity for octopuses: a bijective
proof"*, `arXiv:2608.13247v1`:

1. **Dot-circle-box diagrams $\mathcal{O}_{n, k_1, k_2}$** (Definition 3.3):
   `Papers.arxiv_2608_13247.LopsidedDiagram` models diagrams on `Fin n` with black circles below
   $k_1 + 2 k_2$, equinumerous red-circled dots and red-circled tail labels in
   $\{k_1 + 2 k_2, \dots, n - 1\}$, and boxes around pairs $\{k_1 + 2 j, k_1 + 2 j + 1\}$
   (`j : Fin k₂`) containing one black-circled dot and one uncircled dot, together with structural
   disjointness and intersection cardinality lemmas for `LopsidedDiagram.boxedDots`.
2. **Weight-preserving bijection $\mathcal{T}_{n, k_1, k_2} \simeq \mathcal{O}_{n, k_1, k_2}$**
   (Section 3 and Example 3.2): `Papers.arxiv_2608_13247.lopsidedTupleEquivDiagram` combines
   black-dot and box encoding below $k_1 + 2 k_2$ with
   `Papers.arxiv_2608_13247.tailTupleEquivRedPairs` on uncircled unboxed dots, transfers
   generating polynomials to `LopsidedDiagram`, and is verified on
   $(1, 0, 0, 2, 0, 1, 0, 2, 0, 3) \in \mathcal{T}_{10, 3, 2}$ (`example32Diagram`).

## Main declarations

- `Papers.arxiv_2608_13247.LopsidedDiagram`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.circledDots`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.circledDotCount`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.boxedDots`,
  `Papers.arxiv_2608_13247.LopsidedDiagram.card_blackDots_inter_boxedDots`
- `Papers.arxiv_2608_13247.lopsidedTupleEquivDiagram`,
  `Papers.arxiv_2608_13247.circledDotCount_lopsidedTupleEquivDiagram`,
  `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedDiagram`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor_hPoly_eq_sum_lopsidedDiagram`,
  `Papers.arxiv_2608_13247.example32Diagram`,
  `Papers.arxiv_2608_13247.lopsidedTupleEquivDiagram_example32`

## Source correspondence

- `arXiv:2608.13247v1`, Section 3 (`\label{lopsec}`, Definition 3.3): `LopsidedDiagram`,
  `LopsidedDiagram.circledDots`, `LopsidedDiagram.circledDotCount`, `LopsidedDiagram.boxedDots`,
  `LopsidedDiagram.card_blackDots_inter_boxedDots`, `LopsidedDiagram.boxes_card_le_blackDots_card`,
  `LopsidedDiagram.card_blackDots_union_boxedDots`.
- `arXiv:2608.13247v1`, Section 3 (`\label{lopsec}`, bijection and Example 3.2):
  `lopsidedTupleEquivDiagram`, `circledDotCount_lopsidedTupleEquivDiagram`,
  `lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedDiagram`,
  `lopsidedOctopusArbor_hPoly_eq_sum_lopsidedDiagram`, `example32Diagram`,
  `lopsidedTupleEquivDiagram_example32`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Lopsided dot-circle-box diagrams $\mathcal{O}_{n, k_1, k_2}$ -/

/-- A combinatorial dot-circle-box diagram in $\mathcal{O}_{n, k_1, k_2}$ on `Fin n` for
$k_1 + 2 k_2 \le n$: disjoint sets `blackDots` and `redDots` of circled dots with all black-circled
dots strictly below $k_1 + 2 k_2$, a set `redLabels` of red-circled labels in
$\{k_1 + 2 k_2, \dots, n - 1\}$ equinumerous with `redDots`, and a set `boxes` of pair indices
`j : Fin k₂` whose adjacent pair `{lopsidedPairLeft hk j, lopsidedPairRight hk j}` contains one
black-circled dot and one uncircled dot. -/
@[ext]
structure LopsidedDiagram (n k₁ k₂ : ℕ) (hk : k₁ + 2 * k₂ ≤ n) where
  /-- Dots circled in black, all strictly below `k₁ + 2 * k₂`. -/
  blackDots : Finset (Fin n)
  /-- Dots circled in red. -/
  redDots : Finset (Fin n)
  /-- Labels circled in red, all at least `k₁ + 2 * k₂`. -/
  redLabels : Finset (Fin n)
  /-- Pair indices `j : Fin k₂` whose doubleton `{k₁ + 2 j, k₁ + 2 j + 1}` is enclosed in a box. -/
  boxes : Finset (Fin k₂)
  /-- No dot is circled both black and red. -/
  disjoint_dots : Disjoint blackDots redDots
  /-- Every black-circled dot has index strictly less than `k₁ + 2 * k₂`. -/
  blackDots_lt : ∀ d ∈ blackDots, d.1 < k₁ + 2 * k₂
  /-- Every red-circled label has index at least `k₁ + 2 * k₂`. -/
  le_redLabels : ∀ i ∈ redLabels, k₁ + 2 * k₂ ≤ i.1
  /-- The number of red-circled labels equals the number of red-circled dots. -/
  card_redLabels : redLabels.card = redDots.card
  /-- Each boxed pair contains one black-circled dot and one uncircled dot. -/
  box_spec : ∀ j ∈ boxes,
    (lopsidedPairLeft hk j ∈ blackDots ∧
      lopsidedPairRight hk j ∉ blackDots ∧ lopsidedPairRight hk j ∉ redDots) ∨
    (lopsidedPairRight hk j ∈ blackDots ∧
      lopsidedPairLeft hk j ∉ blackDots ∧ lopsidedPairLeft hk j ∉ redDots)

namespace LopsidedDiagram

section Basic

variable {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}

/-- Decidable equality on `LopsidedDiagram`. -/
instance instDecidableEq : DecidableEq (LopsidedDiagram n k₁ k₂ hk) := fun a b ↦
  decidable_of_iff
    (a.blackDots = b.blackDots ∧ a.redDots = b.redDots ∧
      a.redLabels = b.redLabels ∧ a.boxes = b.boxes)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ LopsidedDiagram.ext h1 h2 h3 h4, fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Computable `Fintype` instance on `LopsidedDiagram`. -/
instance instFintype : Fintype (LopsidedDiagram n k₁ k₂ hk) :=
  Fintype.ofEquiv
    {t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin k₂) //
      Disjoint t.1 t.2.1 ∧ (∀ d ∈ t.1, d.1 < k₁ + 2 * k₂) ∧
      (∀ i ∈ t.2.2.1, k₁ + 2 * k₂ ≤ i.1) ∧ t.2.2.1.card = t.2.1.card ∧
      ∀ j ∈ t.2.2.2,
        (lopsidedPairLeft hk j ∈ t.1 ∧
          lopsidedPairRight hk j ∉ t.1 ∧ lopsidedPairRight hk j ∉ t.2.1) ∨
        (lopsidedPairRight hk j ∈ t.1 ∧
          lopsidedPairLeft hk j ∉ t.1 ∧ lopsidedPairLeft hk j ∉ t.2.1)}
    { toFun := fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2,
        t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
      invFun := fun O ↦ ⟨(O.blackDots, O.redDots, O.redLabels, O.boxes),
        O.disjoint_dots, O.blackDots_lt, O.le_redLabels, O.card_redLabels, O.box_spec⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The set of all circled dots (black or red) in `O`. -/
def circledDots (O : LopsidedDiagram n k₁ k₂ hk) : Finset (Fin n) := O.blackDots ∪ O.redDots

/-- Definitional expansion of `LopsidedDiagram.circledDots`. -/
theorem circledDots_def (O : LopsidedDiagram n k₁ k₂ hk) :
    O.circledDots = O.blackDots ∪ O.redDots := rfl

@[simp, grind =]
theorem mem_circledDots {O : LopsidedDiagram n k₁ k₂ hk} {d : Fin n} :
    d ∈ O.circledDots ↔ d ∈ O.blackDots ∨ d ∈ O.redDots := Finset.mem_union

/-- Total number of circled dots in `O`. -/
def circledDotCount (O : LopsidedDiagram n k₁ k₂ hk) : ℕ := O.circledDots.card

/-- Definitional expansion of `LopsidedDiagram.circledDotCount`. -/
theorem circledDotCount_def (O : LopsidedDiagram n k₁ k₂ hk) :
    O.circledDotCount = O.circledDots.card := rfl

/-- `O.circledDotCount = O.blackDots.card + O.redDots.card`. -/
theorem circledDotCount_eq_add (O : LopsidedDiagram n k₁ k₂ hk) :
    O.circledDotCount = O.blackDots.card + O.redDots.card :=
  Finset.card_union_of_disjoint O.disjoint_dots

/-- `O.circledDotCount = O.blackDots.card + O.redLabels.card`. -/
theorem circledDotCount_eq_blackDots_add_redLabels (O : LopsidedDiagram n k₁ k₂ hk) :
    O.circledDotCount = O.blackDots.card + O.redLabels.card := by
  rw [O.circledDotCount_eq_add, O.card_redLabels]

/-- The set of all dots enclosed inside a box in `O`. -/
def boxedDots (O : LopsidedDiagram n k₁ k₂ hk) : Finset (Fin n) :=
  O.boxes.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j}

/-- Definitional expansion of `LopsidedDiagram.boxedDots`. -/
theorem boxedDots_def (O : LopsidedDiagram n k₁ k₂ hk) :
    O.boxedDots = O.boxes.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j} := rfl

@[simp, grind =]
theorem mem_boxedDots {O : LopsidedDiagram n k₁ k₂ hk} {d : Fin n} :
    d ∈ O.boxedDots ↔
      ∃ j ∈ O.boxes, d = lopsidedPairLeft hk j ∨ d = lopsidedPairRight hk j := by
  simp [boxedDots]

theorem lopsidedPairLeft_mem_boxedDots {O : LopsidedDiagram n k₁ k₂ hk} {j : Fin k₂} :
    lopsidedPairLeft hk j ∈ O.boxedDots ↔ j ∈ O.boxes := by simp

theorem lopsidedPairRight_mem_boxedDots {O : LopsidedDiagram n k₁ k₂ hk} {j : Fin k₂} :
    lopsidedPairRight hk j ∈ O.boxedDots ↔ j ∈ O.boxes := by simp

/-- Every boxed dot has index in `[k₁, k₁ + 2 * k₂)`. -/
theorem le_and_lt_of_mem_boxedDots {O : LopsidedDiagram n k₁ k₂ hk} {d : Fin n}
    (hd : d ∈ O.boxedDots) : k₁ ≤ d.1 ∧ d.1 < k₁ + 2 * k₂ := by
  obtain ⟨j, -, rfl | rfl⟩ := mem_boxedDots.mp hd
  · exact ⟨le_val_lopsidedPairLeft hk j, val_lopsidedPairLeft_lt hk j⟩
  · exact ⟨le_val_lopsidedPairRight hk j, val_lopsidedPairRight_lt hk j⟩

/-- The number of boxed dots is twice the number of boxes. -/
@[simp]
theorem card_boxedDots (O : LopsidedDiagram n k₁ k₂ hk) :
    O.boxedDots.card = 2 * O.boxes.card := by
  rw [boxedDots, Finset.card_biUnion (fun _ _ _ _ ↦ disjoint_lopsidedPair hk)]
  simp [Finset.card_pair (lopsidedPairLeft_ne_right hk _), Nat.mul_comm]

/-- No boxed dot is circled red. -/
theorem disjoint_boxedDots_redDots (O : LopsidedDiagram n k₁ k₂ hk) :
    Disjoint O.boxedDots O.redDots := by
  rw [Finset.disjoint_left]
  intro d hd hred
  obtain ⟨j, hj, rfl | rfl⟩ := mem_boxedDots.mp hd <;> rcases O.box_spec j hj with h | h
  · exact Finset.disjoint_left.mp O.disjoint_dots h.1 hred
  · exact h.2.2 hred
  · exact h.2.2 hred
  · exact Finset.disjoint_left.mp O.disjoint_dots h.1 hred

/-- Boxed dots and red-circled labels are disjoint. -/
theorem disjoint_boxedDots_redLabels (O : LopsidedDiagram n k₁ k₂ hk) :
    Disjoint O.boxedDots O.redLabels :=
  Finset.disjoint_left.mpr fun d hd hl ↦
    not_lt_of_ge (O.le_redLabels d hl) (O.le_and_lt_of_mem_boxedDots hd).2

/-- Black-circled dots and red-circled labels are disjoint. -/
theorem disjoint_blackDots_redLabels (O : LopsidedDiagram n k₁ k₂ hk) :
    Disjoint O.blackDots O.redLabels :=
  Finset.disjoint_left.mpr fun d hd hl ↦ not_lt_of_ge (O.le_redLabels d hl) (O.blackDots_lt d hd)

/-- `(O.blackDots ∩ O.boxedDots).card = O.boxes.card`. -/
theorem card_blackDots_inter_boxedDots (O : LopsidedDiagram n k₁ k₂ hk) :
    (O.blackDots ∩ O.boxedDots).card = O.boxes.card := by
  rw [boxedDots, Finset.inter_biUnion, Finset.card_biUnion (fun _ _ _ _ hne ↦
    (disjoint_lopsidedPair hk hne).mono Finset.inter_subset_right Finset.inter_subset_right)]
  have h1 : ∀ j ∈ O.boxes,
      (O.blackDots ∩ {lopsidedPairLeft hk j, lopsidedPairRight hk j}).card = 1 := fun j hj ↦ by
    rcases O.box_spec j hj with ⟨hl, hr, -⟩ | ⟨hr, hl, -⟩
    · rw [show O.blackDots ∩ {lopsidedPairLeft hk j, lopsidedPairRight hk j} =
          {lopsidedPairLeft hk j} by
        ext d; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hb, hp⟩ ↦ hp.elim id fun h ↦ absurd (h ▸ hb) hr, fun h ↦ ⟨h ▸ hl, Or.inl h⟩⟩]
      exact Finset.card_singleton _
    · rw [show O.blackDots ∩ {lopsidedPairLeft hk j, lopsidedPairRight hk j} =
          {lopsidedPairRight hk j} by
        ext d; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hb, hp⟩ ↦ hp.elim (fun h ↦ absurd (h ▸ hb) hl) id,
          fun h ↦ ⟨h ▸ hr, Or.inr h⟩⟩]
      exact Finset.card_singleton _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Every box contains a black-circled dot, so `O.boxes.card ≤ O.blackDots.card`. -/
theorem boxes_card_le_blackDots_card (O : LopsidedDiagram n k₁ k₂ hk) :
    O.boxes.card ≤ O.blackDots.card :=
  O.card_blackDots_inter_boxedDots ▸ Finset.card_le_card Finset.inter_subset_left

/-- `(O.blackDots ∪ O.boxedDots).card = O.blackDots.card + O.boxes.card`. -/
theorem card_blackDots_union_boxedDots (O : LopsidedDiagram n k₁ k₂ hk) :
    (O.blackDots ∪ O.boxedDots).card = O.blackDots.card + O.boxes.card := by
  have h := Finset.card_union_add_card_inter O.blackDots O.boxedDots
  rw [O.card_boxedDots, O.card_blackDots_inter_boxedDots] at h; omega

end Basic

end LopsidedDiagram

/-! ### 2. Bijection $\mathcal{T}_{n, k_1, k_2} \simeq \mathcal{O}_{n, k_1, k_2}$ and Ex. 3.2 -/

section TupleBijection

private def lop_boxedDotsOf {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (B : Finset (Fin k₂)) :
    Finset (Fin n) :=
  B.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j}

private lemma lop_mem_boxedDotsOf {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n} {B : Finset (Fin k₂)}
    {d : Fin n} :
    d ∈ lop_boxedDotsOf hk B ↔
      ∃ j ∈ B, d = lopsidedPairLeft hk j ∨ d = lopsidedPairRight hk j := by simp [lop_boxedDotsOf]

@[simp] private lemma lop_left_mem_boxedDotsOf {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {B : Finset (Fin k₂)} {j : Fin k₂} :
    lopsidedPairLeft hk j ∈ lop_boxedDotsOf hk B ↔ j ∈ B := by simp [lop_boxedDotsOf]

@[simp] private lemma lop_right_mem_boxedDotsOf {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {B : Finset (Fin k₂)} {j : Fin k₂} :
    lopsidedPairRight hk j ∈ lop_boxedDotsOf hk B ↔ j ∈ B := by simp [lop_boxedDotsOf]

private lemma lop_notMem_boxedDotsOf_of_lt {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {B : Finset (Fin k₂)} {d : Fin n} (hd : d.1 < k₁) : d ∉ lop_boxedDotsOf hk B := fun hbx ↦ by
  obtain ⟨j, -, rfl | rfl⟩ := lop_mem_boxedDotsOf.mp hbx
  · exact not_lt_of_ge (le_val_lopsidedPairLeft hk j) hd
  · exact not_lt_of_ge (le_val_lopsidedPairRight hk j) hd

private lemma lop_sum_split_lt_ge {M : Type*} [AddCommMonoid M] {n k : ℕ} (F : Fin n → M) :
    (∑ d : Fin n with d.1 < k, F d) + (∑ d : Fin n with k ≤ d.1, F d) = ∑ d : Fin n, F d := by
  rw [← Finset.sum_union]
  · congr 1; ext d; simp; omega
  · rw [Finset.disjoint_left]; intro d h1 h2; simp at h1 h2; omega

private lemma lop_sum_lt_k_eq {M : Type*} [AddCommMonoid M] {n k₁ k₂ : ℕ}
    (hk : k₁ + 2 * k₂ ≤ n) (F : Fin n → M) :
    (∑ d : Fin n with d.1 < k₁ + 2 * k₂, F d) =
      (∑ d : Fin n with d.1 < k₁, F d) +
        ∑ j : Fin k₂, (F (lopsidedPairLeft hk j) + F (lopsidedPairRight hk j)) := by
  have hunion : Finset.univ.filter (fun d : Fin n ↦ d.1 < k₁ + 2 * k₂) =
      Finset.univ.filter (fun d : Fin n ↦ d.1 < k₁) ∪ lop_boxedDotsOf hk Finset.univ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      lop_mem_boxedDotsOf]
    exact ⟨fun hlt ↦ if h1 : d.1 < k₁ then Or.inl h1 else
        Or.inr (exists_lopsidedPair_of_bounds hk (by omega) hlt),
      fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨j, hp⟩ ↦
        hp.elim (· ▸ val_lopsidedPairLeft_lt hk j) (· ▸ val_lopsidedPairRight_lt hk j)⟩
  rw [hunion, Finset.sum_union]
  · congr 1; rw [lop_boxedDotsOf, Finset.sum_biUnion (fun _ _ _ _ ↦ disjoint_lopsidedPair hk)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_pair (lopsidedPairLeft_ne_right hk j)
  · exact Finset.disjoint_left.mpr fun _ hd hbx ↦
      lop_notMem_boxedDotsOf_of_lt (Finset.mem_filter.mp hd).2 hbx

private lemma lop_tail_sum_le_avail {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {g : Fin n → ℤ} (hmem : g ∈ lopsidedOctopusTupleFinset n k₁ k₂ hk) :
    (∑ i : Fin n, if k₁ + 2 * k₂ ≤ i.1 then (g i).toNat else 0) ≤
      (Finset.univ \
        ((Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ g d ≠ 0) ∪
          (Finset.univ.filter fun j : Fin k₂ ↦
            g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2).biUnion
            fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j})).card := by
  obtain ⟨hnn, hk1, hsum, hk2⟩ := (mem_lopsidedOctopusTupleFinset hk).mp hmem
  set black : Finset (Fin n) := Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ g d ≠ 0
  set B : Finset (Fin k₂) := Finset.univ.filter fun j : Fin k₂ ↦
    g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2
  set S : Finset (Fin n) := black ∪ lop_boxedDotsOf hk B
  change (∑ i : Fin n, if k₁ + 2 * k₂ ≤ i.1 then (g i).toNat else 0) ≤ (Finset.univ \ S).card
  have hS_sub : S ⊆ Finset.univ.filter (fun d : Fin n ↦ d.1 < k₁ + 2 * k₂) := fun d hd ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_union.mp hd).elim
      (fun hb ↦ (Finset.mem_filter.mp hb).2.1) fun hbx ↦ by
        obtain ⟨j, -, rfl | rfl⟩ := lop_mem_boxedDotsOf.mp hbx
        · exact val_lopsidedPairLeft_lt hk j
        · exact val_lopsidedPairRight_lt hk j⟩
  have hS_card : S.card = ∑ d : Fin n with d.1 < k₁ + 2 * k₂, (g d).toNat := by
    rw [show S.card = ∑ d : Fin n with d.1 < k₁ + 2 * k₂, if d ∈ S then 1 else 0 by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
        Nat.cast_id], lop_sum_lt_k_eq hk, lop_sum_lt_k_eq hk]
    congr 1
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 := (Finset.mem_filter.mp hd).2
      have hmS : d ∈ S ↔ g d ≠ 0 := by
        simp only [S, Finset.mem_union, lop_notMem_boxedDotsOf_of_lt hd1, or_false, black,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩
      have := hnn d; have := hk1 d hd1
      rw [if_congr hmS rfl rfl]; split_ifs <;> omega
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlb : lopsidedPairLeft hk j ∈ S ↔ g (lopsidedPairLeft hk j) ≠ 0 ∨
          (g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2) := by
        simp only [S, Finset.mem_union, lop_left_mem_boxedDotsOf, black, B, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨(·.imp_left And.right), (·.imp_left (⟨val_lopsidedPairLeft_lt hk j, ·⟩))⟩
      have hrb : lopsidedPairRight hk j ∈ S ↔ g (lopsidedPairRight hk j) ≠ 0 ∨
          (g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2) := by
        simp only [S, Finset.mem_union, lop_right_mem_boxedDotsOf, black, B, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨(·.imp_left And.right), (·.imp_left (⟨val_lopsidedPairRight_lt hk j, ·⟩))⟩
      have := hnn (lopsidedPairLeft hk j); have := hnn (lopsidedPairRight hk j); have := hk2 j
      rw [if_congr hlb rfl rfl, if_congr hrb rfl rfl]; split_ifs <;> omega
  have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hsdiff : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hpart := lop_sum_split_lt_ge (k := k₁ + 2 * k₂) (fun i : Fin n ↦ (g i).toNat)
  have hcast : ((∑ i : Fin n, (g i).toNat : ℕ) : ℤ) = ∑ i : Fin n, g i := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn i)
  rw [hsdiff, hS_card, show (∑ i : Fin n, if k₁ + 2 * k₂ ≤ i.1 then (g i).toNat else 0) =
    ∑ i : Fin n with k₁ + 2 * k₂ ≤ i.1, (g i).toNat by simp [Finset.sum_ite]]
  omega

private lemma lop_redDots_subset_avail {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    (O : LopsidedDiagram n k₁ k₂ hk) :
    O.redDots ⊆ Finset.univ \ (O.blackDots ∪ O.boxedDots) := fun d hd ↦
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, fun h ↦ (Finset.mem_union.mp h).elim
    (fun hb ↦ Finset.disjoint_left.mp O.disjoint_dots hb hd)
    (fun hbx ↦ Finset.disjoint_left.mp O.disjoint_boxedDots_redDots hbx hd)⟩

private def lop_diagramToFun {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (O : LopsidedDiagram n k₁ k₂ hk) (i : Fin n) : ℤ :=
  if i.1 < k₁ + 2 * k₂ then
    if i ∈ O.blackDots then (if i ∈ O.boxedDots then 2 else 1) else 0
  else
    (((tailTupleEquivRedPairs n (k₁ + 2 * k₂) (Finset.univ \ (O.blackDots ∪ O.boxedDots))).symm
      ⟨(O.redDots, O.redLabels), lop_redDots_subset_avail O, O.le_redLabels,
        O.card_redLabels⟩).1 i : ℤ)

private lemma lop_diagramToFun_mem {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (O : LopsidedDiagram n k₁ k₂ hk) :
    lop_diagramToFun hk O ∈ lopsidedOctopusTupleFinset n k₁ k₂ hk := by
  rw [mem_lopsidedOctopusTupleFinset]
  let A := Finset.univ \ (O.blackDots ∪ O.boxedDots)
  let f := (tailTupleEquivRedPairs n (k₁ + 2 * k₂) A).symm
    ⟨(O.redDots, O.redLabels), lop_redDots_subset_avail O, O.le_redLabels, O.card_redLabels⟩
  refine ⟨fun i ↦ by simp only [lop_diagramToFun]; split_ifs <;> omega, fun i hi ↦ ?_, ?_,
    fun j ↦ ?_⟩
  · have hilt : i.1 < k₁ + 2 * k₂ := by omega
    have hnbx : i ∉ O.boxedDots := fun hbx ↦ not_lt_of_ge (O.le_and_lt_of_mem_boxedDots hbx).1 hi
    simp only [lop_diagramToFun, hilt, ↓reduceIte, hnbx]; split_ifs <;> omega
  · have hhead : (∑ i : Fin n with i.1 < k₁ + 2 * k₂, lop_diagramToFun hk O i) =
        ((O.blackDots ∪ O.boxedDots).card : ℤ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₁ + 2 * k₂),
          lop_diagramToFun hk O i = (if i ∈ O.blackDots then 1 else 0) +
            (if i ∈ O.blackDots ∩ O.boxedDots then 1 else 0) := fun i hi ↦ by
        simp only [lop_diagramToFun, (Finset.mem_filter.mp hi).2, ↓reduceIte, Finset.mem_inter]
        by_cases hb : i ∈ O.blackDots <;> by_cases hbx : i ∈ O.boxedDots <;> simp [hb, hbx]
      have hb_sub : O.blackDots ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₁ + 2 * k₂) :=
        fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ d, O.blackDots_lt d hd⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hb_sub, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans hb_sub),
        O.card_blackDots_inter_boxedDots, O.card_blackDots_union_boxedDots, Nat.cast_add]
    have htail : (∑ i : Fin n with k₁ + 2 * k₂ ≤ i.1, lop_diagramToFun hk O i) ≤ (A.card : ℤ) := by
      have heq : (∑ i : Fin n with k₁ + 2 * k₂ ≤ i.1, lop_diagramToFun hk O i) =
          ((∑ i : Fin n, f.1 i : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ _)]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            simp [lop_diagramToFun, not_lt.mpr (Finset.mem_filter.mp hi).2, f, A]
        · intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          exact_mod_cast f.2.1 i hi
      exact heq ▸ Nat.cast_le.mpr f.2.2
    have hpart := (lop_sum_split_lt_ge (k := k₁ + 2 * k₂) (lop_diagramToFun hk O)).symm
    have hAcard : (O.blackDots ∪ O.boxedDots).card + A.card = n := by
      simpa [A, Nat.add_comm] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (O.blackDots ∪ O.boxedDots))
    omega
  · simp only [lop_diagramToFun, val_lopsidedPairLeft_lt hk j, val_lopsidedPairRight_lt hk j,
      ↓reduceIte, LopsidedDiagram.lopsidedPairLeft_mem_boxedDots,
      LopsidedDiagram.lopsidedPairRight_mem_boxedDots]
    by_cases hj : j ∈ O.boxes
    · rcases O.box_spec j hj with ⟨hl, hr, -⟩ | ⟨hr, hl, -⟩ <;> simp [hj, hl, hr]
    · simp only [hj, ↓reduceIte]; split_ifs <;> omega

private lemma lop_tailTupleEquivRedPairs_eq_of_eq {n k : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hA : A₁ = A₂) (f₁ : TailTuple n k A₁.card) (f₂ : TailTuple n k A₂.card)
    (hf : ∀ i : Fin n, f₁.1 i = f₂.1 i) :
    (tailTupleEquivRedPairs n k A₁ f₁).1 = (tailTupleEquivRedPairs n k A₂ f₂).1 := by
  subst hA; rw [TailTuple.ext hf]

/-- Explicit computable bijection $\mathcal{T}_{n, k_1, k_2} \simeq \mathcal{O}_{n, k_1, k_2}$
between integer lattice tuples of the lopsided octopus $\tau_{n, k_1, k_2}$ and dot-circle-box
diagrams: nonzero entries below $k_1 + 2 k_2$ become black circles, entries equal to $2$ place a
box around their doubleton leaf pair, and nonzero tail entries at indices $\ge k_1 + 2 k_2$ become
equinumerous red-circled dots and labels via `tailTupleEquivRedPairs` on the remaining uncircled
and unboxed dots. -/
def lopsidedTupleEquivDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    lopsidedOctopusTupleFinset n k₁ k₂ hk ≃ LopsidedDiagram n k₁ k₂ hk where
  toFun x :=
    let black : Finset (Fin n) := Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ x.1 d ≠ 0
    let B : Finset (Fin k₂) := Finset.univ.filter fun j : Fin k₂ ↦
      x.1 (lopsidedPairLeft hk j) = 2 ∨ x.1 (lopsidedPairRight hk j) = 2
    let boxed : Finset (Fin n) := B.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j}
    let A : Finset (Fin n) := Finset.univ \ (black ∪ boxed)
    let f : TailTuple n (k₁ + 2 * k₂) A.card :=
      ⟨fun i ↦ if k₁ + 2 * k₂ ≤ i.1 then (x.1 i).toNat else 0,
        fun i hi ↦ by simp [not_le.mpr hi], by exact lop_tail_sum_le_avail hk x.2⟩
    let p := tailTupleEquivRedPairs n (k₁ + 2 * k₂) A f
    { blackDots := black, redDots := p.1.1, redLabels := p.1.2, boxes := B
      disjoint_dots := Finset.disjoint_left.mpr fun _ hblk hred ↦
        (Finset.mem_sdiff.mp (p.2.1 hred)).2 (Finset.mem_union.mpr (Or.inl hblk))
      blackDots_lt := fun _ hd ↦ (Finset.mem_filter.mp hd).2.1
      le_redLabels := p.2.2.1
      card_redLabels := p.2.2.2
      box_spec := by
        obtain ⟨hnn, -, -, hk2⟩ := (mem_lopsidedOctopusTupleFinset hk).mp x.2
        intro j hj
        have hl_nred : lopsidedPairLeft hk j ∉ p.1.1 := fun hr ↦
          (Finset.mem_sdiff.mp (p.2.1 hr)).2
            (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)))
        have hr_nred : lopsidedPairRight hk j ∉ p.1.1 := fun hr ↦
          (Finset.mem_sdiff.mp (p.2.1 hr)).2
            (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)))
        have := hk2 j; have := hnn (lopsidedPairLeft hk j); have := hnn (lopsidedPairRight hk j)
        rcases (Finset.mem_filter.mp hj).2 with hl2 | hr2
        · have hr0 : x.1 (lopsidedPairRight hk j) = 0 := by omega
          exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, val_lopsidedPairLeft_lt hk j,
            by omega⟩, fun h ↦ (Finset.mem_filter.mp h).2.2 hr0, hr_nred⟩
        · have hl0 : x.1 (lopsidedPairLeft hk j) = 0 := by omega
          exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, val_lopsidedPairRight_lt hk j,
            by omega⟩, fun h ↦ (Finset.mem_filter.mp h).2.2 hl0, hl_nred⟩ }
  invFun O :=
    ⟨fun i ↦
        if i.1 < k₁ + 2 * k₂ then
          if i ∈ O.blackDots then (if i ∈ O.boxedDots then 2 else 1) else 0
        else
          (((tailTupleEquivRedPairs n (k₁ + 2 * k₂)
              (Finset.univ \ (O.blackDots ∪ O.boxedDots))).symm
              ⟨(O.redDots, O.redLabels), by exact lop_redDots_subset_avail O, O.le_redLabels,
                O.card_redLabels⟩).1 i : ℤ),
      by exact lop_diagramToFun_mem hk O⟩
  left_inv x := by
    obtain ⟨hnn, hk1, -, hk2⟩ := (mem_lopsidedOctopusTupleFinset hk).mp x.2
    apply Subtype.ext; ext i
    set black : Finset (Fin n) := Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ x.1 d ≠ 0
    set B : Finset (Fin k₂) := Finset.univ.filter fun j : Fin k₂ ↦
      x.1 (lopsidedPairLeft hk j) = 2 ∨ x.1 (lopsidedPairRight hk j) = 2
    set boxed : Finset (Fin n) := B.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j}
    set A : Finset (Fin n) := Finset.univ \ (black ∪ boxed)
    set f : TailTuple n (k₁ + 2 * k₂) A.card :=
      ⟨fun d ↦ if k₁ + 2 * k₂ ≤ d.1 then (x.1 d).toNat else 0,
        fun d hd ↦ by simp [not_le.mpr hd], lop_tail_sum_le_avail hk x.2⟩
    change (if i.1 < k₁ + 2 * k₂ then if i ∈ black then (if i ∈ boxed then (2 : ℤ) else 1) else 0
      else (((tailTupleEquivRedPairs n (k₁ + 2 * k₂) A).symm
        (tailTupleEquivRedPairs n (k₁ + 2 * k₂) A f)).1 i : ℤ)) = x.1 i
    by_cases hilt : i.1 < k₁ + 2 * k₂
    · rw [ite_eq_left hilt]
      have hblk : i ∈ black ↔ x.1 i ≠ 0 := by simp [black, hilt]
      by_cases hi1 : i.1 < k₁
      · have := hnn i; have := hk1 i hi1
        rw [if_congr hblk rfl rfl,
          ite_eq_right (show i ∉ boxed from lop_notMem_boxedDotsOf_of_lt hi1)]
        split_ifs <;> omega
      · obtain ⟨j, rfl | rfl⟩ := exists_lopsidedPair_of_bounds hk (by omega) hilt <;>
        · have hbx_l : lopsidedPairLeft hk j ∈ boxed ↔
              x.1 (lopsidedPairLeft hk j) = 2 ∨ x.1 (lopsidedPairRight hk j) = 2 := by
            simp [boxed, B]
          have hbx_r : lopsidedPairRight hk j ∈ boxed ↔
              x.1 (lopsidedPairLeft hk j) = 2 ∨ x.1 (lopsidedPairRight hk j) = 2 := by
            simp [boxed, B]
          have := hnn (lopsidedPairLeft hk j); have := hnn (lopsidedPairRight hk j); have := hk2 j
          rw [if_congr hblk rfl rfl]; try rw [if_congr hbx_l rfl rfl]
          try rw [if_congr hbx_r rfl rfl]
          split_ifs <;> omega
    · rw [ite_eq_right hilt, (tailTupleEquivRedPairs n (k₁ + 2 * k₂) A).symm_apply_apply f]
      simp only [f, not_lt.mp hilt, ↓reduceIte, Int.toNat_of_nonneg (hnn i)]
  right_inv O := by
    let g := lop_diagramToFun hk O
    have hg_mem := lop_diagramToFun_mem hk O
    have hblk : (Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ g d ≠ 0) =
        O.blackDots := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, lop_diagramToFun]
      exact ⟨fun ⟨hdlt, hne⟩ ↦ by rw [ite_eq_left hdlt] at hne; by_contra hnb; simp [hnb] at hne,
        fun hdb ↦ ⟨O.blackDots_lt d hdb, by
          rw [ite_eq_left (O.blackDots_lt d hdb), ite_eq_left hdb]; split_ifs <;> decide⟩⟩
    have hboxes : (Finset.univ.filter fun j : Fin k₂ ↦
        g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2) = O.boxes := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, lop_diagramToFun,
        val_lopsidedPairLeft_lt hk j, val_lopsidedPairRight_lt hk j, ↓reduceIte,
        LopsidedDiagram.lopsidedPairLeft_mem_boxedDots,
        LopsidedDiagram.lopsidedPairRight_mem_boxedDots]
      refine ⟨fun h2 ↦ ?_, fun hj ↦ ?_⟩
      · by_contra hnj; simp only [hnj, ↓reduceIte] at h2
        rcases h2 with h2 | h2 <;> split_ifs at h2 <;> omega
      · rcases O.box_spec j hj with ⟨hl, hr, -⟩ | ⟨hr, hl, -⟩ <;> simp [hj, hl, hr]
    let A₁ := Finset.univ \
      ((Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ g d ≠ 0) ∪
        (Finset.univ.filter fun j : Fin k₂ ↦
          g (lopsidedPairLeft hk j) = 2 ∨ g (lopsidedPairRight hk j) = 2).biUnion
          fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j})
    let A₂ := Finset.univ \ (O.blackDots ∪ O.boxedDots)
    have hA : A₁ = A₂ := by simp only [A₁, A₂, hblk, hboxes, LopsidedDiagram.boxedDots]
    let p : RedCirclePair n (k₁ + 2 * k₂) A₂ :=
      ⟨(O.redDots, O.redLabels), lop_redDots_subset_avail O, O.le_redLabels, O.card_redLabels⟩
    let f₂ := (tailTupleEquivRedPairs n (k₁ + 2 * k₂) A₂).symm p
    let f₁ : TailTuple n (k₁ + 2 * k₂) A₁.card :=
      ⟨fun i ↦ if k₁ + 2 * k₂ ≤ i.1 then (g i).toNat else 0,
        fun i hi ↦ by simp [not_le.mpr hi], lop_tail_sum_le_avail hk hg_mem⟩
    have hf : ∀ i : Fin n, f₁.1 i = f₂.1 i := fun i ↦ by
      by_cases hge : k₁ + 2 * k₂ ≤ i.1
      · simp [f₁, g, lop_diagramToFun, hge, not_lt.mpr hge, f₂, A₂, p]
      · simp [f₁, hge, f₂.2.1 i (not_le.mp hge)]
    have hpair : (tailTupleEquivRedPairs n (k₁ + 2 * k₂) A₁ f₁).1 = (O.redDots, O.redLabels) :=
      (lop_tailTupleEquivRedPairs_eq_of_eq hA f₁ f₂ hf).trans
        (congrArg Subtype.val ((tailTupleEquivRedPairs n (k₁ + 2 * k₂) A₂).apply_symm_apply p))
    exact LopsidedDiagram.ext hblk (congrArg Prod.fst hpair) (congrArg Prod.snd hpair) hboxes

/-- The black-circled dots of `lopsidedTupleEquivDiagram hk x` are the nonzero indices below
`k₁ + 2 * k₂`. -/
@[simp]
theorem blackDots_lopsidedTupleEquivDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (x : lopsidedOctopusTupleFinset n k₁ k₂ hk) :
    (lopsidedTupleEquivDiagram hk x).blackDots =
      Finset.univ.filter fun d : Fin n ↦ d.1 < k₁ + 2 * k₂ ∧ x.1 d ≠ 0 := rfl

/-- The boxes of `lopsidedTupleEquivDiagram hk x` are the pair indices `j : Fin k₂` where either
`x.1 (lopsidedPairLeft hk j) = 2` or `x.1 (lopsidedPairRight hk j) = 2`. -/
@[simp]
theorem boxes_lopsidedTupleEquivDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (x : lopsidedOctopusTupleFinset n k₁ k₂ hk) :
    (lopsidedTupleEquivDiagram hk x).boxes =
      Finset.univ.filter fun j : Fin k₂ ↦
        x.1 (lopsidedPairLeft hk j) = 2 ∨ x.1 (lopsidedPairRight hk j) = 2 := rfl

/-- The red-circled labels of `lopsidedTupleEquivDiagram hk x` are the nonzero tail indices at
least `k₁ + 2 * k₂`. -/
@[simp]
theorem redLabels_lopsidedTupleEquivDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (x : lopsidedOctopusTupleFinset n k₁ k₂ hk) :
    (lopsidedTupleEquivDiagram hk x).redLabels =
      Finset.univ.filter fun i : Fin n ↦ k₁ + 2 * k₂ ≤ i.1 ∧ x.1 i ≠ 0 := by
  obtain ⟨hnn, -, -, -⟩ := (mem_lopsidedOctopusTupleFinset hk).mp x.2
  ext i; change i ∈ (tailTupleEquivRedPairs n (k₁ + 2 * k₂) _ _).1.2 ↔ _
  rw [snd_tailTupleEquivRedPairs, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases hge : k₁ + 2 * k₂ ≤ i.1
  · have := hnn i; simp only [hge, ↓reduceIte, true_and]; omega
  · simp [hge]

/-- Membership characterization for `(lopsidedTupleEquivDiagram hk x).redDots`. -/
theorem mem_redDots_lopsidedTupleEquivDiagram_iff {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (x : lopsidedOctopusTupleFinset n k₁ k₂ hk) (a : Fin n) :
    a ∈ (lopsidedTupleEquivDiagram hk x).redDots ↔
      a ∈ Finset.univ \ ((lopsidedTupleEquivDiagram hk x).blackDots ∪
          (lopsidedTupleEquivDiagram hk x).boxedDots) ∧
        ∃ i : Fin n, k₁ + 2 * k₂ ≤ i.1 ∧ x.1 i ≠ 0 ∧
          ((Finset.univ \ ((lopsidedTupleEquivDiagram hk x).blackDots ∪
              (lopsidedTupleEquivDiagram hk x).boxedDots)).filter (· ≤ a)).card =
            ∑ j : Fin n with k₁ + 2 * k₂ ≤ j.1 ∧ j ≤ i, (x.1 j).toNat := by
  obtain ⟨hnn, -, -, -⟩ := (mem_lopsidedOctopusTupleFinset hk).mp x.2
  change a ∈ (tailTupleEquivRedPairs n (k₁ + 2 * k₂) _ _).1.1 ↔ _
  rw [mem_fst_tailTupleEquivRedPairs_iff]
  have hsum_eq : ∀ i : Fin n,
      (∑ j : Fin n with j ≤ i, if k₁ + 2 * k₂ ≤ j.1 then (x.1 j).toNat else 0) =
        ∑ j : Fin n with k₁ + 2 * k₂ ≤ j.1 ∧ j ≤ i, (x.1 j).toNat := fun i ↦ by
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  refine and_congr Iff.rfl ⟨fun ⟨i, hfi, hr⟩ ↦ ?_, fun ⟨i, hge, hxi, hr⟩ ↦ ?_⟩
  · by_cases hge : k₁ + 2 * k₂ ≤ i.1
    · simp only [hge, ↓reduceIte] at hfi
      exact ⟨i, hge, by have := hnn i; omega, hr.trans (hsum_eq i)⟩
    · simp [hge] at hfi
  · exact ⟨i, by simp only [hge, ↓reduceIte]; have := hnn i; omega, hr.trans (hsum_eq i).symm⟩

/-- Weight preservation of `lopsidedTupleEquivDiagram`: the number of circled dots equals the
number of nonzero coordinates of `x.1`. -/
@[simp]
theorem circledDotCount_lopsidedTupleEquivDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (x : lopsidedOctopusTupleFinset n k₁ k₂ hk) :
    (lopsidedTupleEquivDiagram hk x).circledDotCount = nonzeroCount x.1 := by
  rw [(lopsidedTupleEquivDiagram hk x).circledDotCount_eq_blackDots_add_redLabels,
    blackDots_lopsidedTupleEquivDiagram, redLabels_lopsidedTupleEquivDiagram, nonzeroCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun h ↦ (lt_or_ge i.1 (k₁ + 2 * k₂)).imp (⟨·, h⟩) (⟨·, h⟩)⟩
  · rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega

/-- Generating-polynomial transfer: `(lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R` equals
$\sum_{O \in \mathcal{O}_{n, k_1, k_2}} X^{\mathrm{circledDotCount}(O)}$. -/
theorem lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedDiagram (R : Type*) [Semiring R]
    {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R =
      ∑ O : LopsidedDiagram n k₁ k₂ hk, (X : R[X]) ^ O.circledDotCount := by
  rw [lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedOctopusTupleFinset, ← Finset.sum_attach,
    ← Finset.univ_eq_attach]
  exact Fintype.sum_equiv (lopsidedTupleEquivDiagram hk) _ _ fun x ↦ by simp

/-- Strict-arbor generating-polynomial transfer: `(lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R`
equals $\sum_{O \in \mathcal{O}_{n, k_1, k_2}} X^{\mathrm{circledDotCount}(O)}$. -/
theorem lopsidedOctopusArbor_hPoly_eq_sum_lopsidedDiagram (R : Type*) [Semiring R]
    {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R =
      ∑ O : LopsidedDiagram n k₁ k₂ hkn.le, (X : R[X]) ^ O.circledDotCount := by
  rw [lopsidedOctopusArbor_hPoly, lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedDiagram]

/-- The benchmark tuple $(1, 0, 0, 2, 0, 1, 0, 2, 0, 3)$ on `Fin 10` belongs to
`lopsidedOctopusTupleFinset 10 3 2`. -/
theorem example32Tuple_mem_lopsidedOctopusTupleFinset :
    (![1, 0, 0, 2, 0, 1, 0, 2, 0, 3] : Fin 10 → ℤ) ∈
      lopsidedOctopusTupleFinset 10 3 2 (by decide) := by
  rw [lopsidedOctopusTupleFinset_def, BlockTree.mem_latticeFinset_iff_mem_intPoints,
    ← lopsidedOctopusArbor_intPoints (by decide : 3 + 2 * 2 < 10)]
  exact example32Tuple_mem_example31Arbor_intPoints

/-- Concrete benchmark diagram in $\mathcal{O}_{10, 3, 2}$ with 0-indexed `blackDots = {0, 3, 5}`,
`redDots = {2, 8}`, `redLabels = {7, 9}`, and `boxes = {0}`. -/
def example32Diagram : LopsidedDiagram 10 3 2 (by decide) where
  blackDots := {0, 3, 5}
  redDots := {2, 8}
  redLabels := {7, 9}
  boxes := {0}
  disjoint_dots := by decide
  blackDots_lt := by decide
  le_redLabels := by decide
  card_redLabels := by decide
  box_spec := by decide

/-- Verification on $(1, 0, 0, 2, 0, 1, 0, 2, 0, 3) \in \mathcal{T}_{10, 3, 2}$:
`lopsidedTupleEquivDiagram` sends the tuple to `example32Diagram`. -/
theorem lopsidedTupleEquivDiagram_example32 :
    lopsidedTupleEquivDiagram (by decide : 3 + 2 * 2 ≤ 10)
        ⟨![1, 0, 0, 2, 0, 1, 0, 2, 0, 3], example32Tuple_mem_lopsidedOctopusTupleFinset⟩ =
      example32Diagram := by
  ext d
  · rw [blackDots_lopsidedTupleEquivDiagram]; change _ ↔ d ∈ ({0, 3, 5} : Finset (Fin 10))
    fin_cases d <;> decide
  · rw [mem_redDots_lopsidedTupleEquivDiagram_iff]
    simp only [blackDots_lopsidedTupleEquivDiagram, LopsidedDiagram.boxedDots_def,
      boxes_lopsidedTupleEquivDiagram]
    change _ ↔ d ∈ ({2, 8} : Finset (Fin 10)); fin_cases d <;> decide
  · rw [redLabels_lopsidedTupleEquivDiagram]; change _ ↔ d ∈ ({7, 9} : Finset (Fin 10))
    fin_cases d <;> decide
  · rw [boxes_lopsidedTupleEquivDiagram]; change _ ↔ d ∈ ({0} : Finset (Fin 2))
    fin_cases d <;> decide

end TupleBijection

end Papers.arxiv_2608_13247
