module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Papers.arxiv_2608_22291.Defs

/-!
# Diagonal Pairings, Diagonal Blocks, and Boolean Classes

This module formalizes the diagrammatic diagonal-pairing theory on Young diagrams and integer
partitions: folding the right and bottom Durfee wings across the main diagonal, partitioning the
unpaired skew cells into edge-connected diagonal blocks, flipping diagonal blocks independently,
decomposing `Nat.Partition n` into Boolean classes with a unique nonnegative successive-rank
representative, and characterizing the zero-block case as self-conjugate partitions.

## Main declarations

- `wingAlpha`, `wingBeta`, `wingInter`, `wingUnion`, `ofDurfeeWings`, `skewDiffCells`:
  the right and reflected-lower Durfee wings, their intersection and union, Durfee wing
  reconstruction, and the skew remainder `U \ I`.
- `cellEdgeAdj`, `skewAdjGraph`, `diagonalBlockCount`, `diagramKappa`, `kappa`, `blockCells`,
  `diagonalBlocks`: the grid edge-adjacency graph on `U \ I`, its connected components as
  diagonal blocks, and the block count `κ`.
- `successiveRank`, `InPPlusYD`, `InPPlus`: Atkin's successive ranks `λ_i - λ'_i` and the class
  of partitions having all successive ranks nonnegative on the Durfee square.
- `blockFlipEquiv`, `blockFlipBoundedEquiv`: the block-flipping bijection between subsets of
  diagonal blocks and Young diagram pairs `(α, β)` satisfying `α ⊓ β = I` and `α ⊔ β = U`.
- `BooleanRel`, `booleanClass`, `booleanClasses`, `booleanClassEquiv`, `sum_inPPlus_two_pow_kappa`,
  `boolean_euler_gf`, `boolean_euler_gf_mul_pentagonal`: the Diagonal Pairing Theorem and the
  Boolean realization of Euler's partition generating series.
- `partition422`, `partition3311`, `partition3221`, `partition431_kappa`, `partition431_inPPlus`,
  `partition431_booleanClass_eq`: explicit verification of the benchmark Boolean class of
  `(4, 3, 1)`.
- `conjugate_mem_booleanClass`, `booleanClassEquiv_compl`: ordinary conjugation acts as the
  antipodal complement map on each Boolean class.
- `diagramKappa_eq_zero_iff_isSelfConjugate`, `kappa_eq_zero_iff_isSelfConjugate`,
  `card_filter_kappa_eq_zero`: zero-block partitions coincide with self-conjugate partitions.

## Source correspondence

Formalizes the first part of Section "Diagonal pairings" of
`main.tex` (Durfee wings, edge-connected diagonal blocks, the
block-flipping lemma, successive ranks and `P^+`, the diagonal pairing theorem and Euler series
identity, the `(4, 3, 1)` example, conjugation as the antipodal map, and the zero-block
self-conjugate corollary).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Durfee Wings, Intersection, Union, and Skew Remainder -/

private theorem eq_of_forall_lt_iff {a b : ℕ} (h : ∀ j : ℕ, j < a ↔ j < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ lt_irrefl b ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ lt_irrefl a ((h a).mpr hlt))

private theorem rowLen_inf (A B : YoungDiagram) (i : ℕ) :
    (A ⊓ B).rowLen i = min (A.rowLen i) (B.rowLen i) := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_inf, lt_min_iff]

private theorem rowLen_sup (A B : YoungDiagram) (i : ℕ) :
    (A ⊔ B).rowLen i = max (A.rowLen i) (B.rowLen i) := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_sup, lt_max_iff]

private theorem card_inf_add_card_sup (A B : YoungDiagram) :
    (A ⊓ B).card + (A ⊔ B).card = A.card + B.card :=
  Finset.card_inter_add_card_union A.cells B.cells

private theorem durfee_le_rowLen_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have h := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.le_durfee_iff_subset.mp le_rfl i hi (μ.durfee - 1) (by omega))
  omega

private theorem durfee_le_colLen_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.colLen i := by
  rw [← YoungDiagram.durfee_transpose] at hi
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.durfee_transpose]
  exact durfee_le_rowLen_of_lt hi

/-- The upper-right Durfee wing of a Young diagram `μ`, with row `i` of length
`μ.rowLen i - μ.durfee`. -/
def wingAlpha (μ : YoungDiagram) : YoungDiagram := μ.durfeeRightArm.transpose
/-- Definitional unfolding of `wingAlpha`. -/
theorem wingAlpha_def (μ : YoungDiagram) : wingAlpha μ = μ.durfeeRightArm.transpose := rfl
/-- Cell membership characterization for `wingAlpha μ`. -/
@[simp, grind =] theorem mem_wingAlpha {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ wingAlpha μ ↔ (c.1, μ.durfee + c.2) ∈ μ := by
  rw [wingAlpha_def, YoungDiagram.mem_transpose, YoungDiagram.mem_durfeeRightArm]; rfl
/-- Row lengths of `wingAlpha μ` satisfy `(wingAlpha μ).rowLen i = μ.rowLen i - μ.durfee`. -/
@[simp] theorem rowLen_wingAlpha (μ : YoungDiagram) (i : ℕ) :
    (wingAlpha μ).rowLen i = μ.rowLen i - μ.durfee := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_wingAlpha, YoungDiagram.mem_iff_lt_rowLen]
  dsimp only; omega
/-- The height `(wingAlpha μ).colLen 0` is at most `μ.durfee`. -/
theorem wingAlpha_colLen_zero_le (μ : YoungDiagram) : (wingAlpha μ).colLen 0 ≤ μ.durfee := by
  rw [wingAlpha_def, YoungDiagram.colLen_transpose]; exact μ.durfeeRightArm_rowLen_zero_le
/-- The cell count of `wingAlpha μ` equals `μ.durfeeRightArm.card`. -/
@[simp] theorem card_wingAlpha (μ : YoungDiagram) : (wingAlpha μ).card = μ.durfeeRightArm.card :=
  μ.durfeeRightArm.card_transpose
/-- The empty diagram has empty `wingAlpha`. -/
@[simp] theorem wingAlpha_bot : wingAlpha ⊥ = ⊥ := by ext c; simp

/-- The reflected lower Durfee wing of a Young diagram `μ`, with row `i` of length
`μ.colLen i - μ.durfee`. -/
def wingBeta (μ : YoungDiagram) : YoungDiagram := μ.durfeeBottomLeg.transpose
/-- Definitional unfolding of `wingBeta`. -/
theorem wingBeta_def (μ : YoungDiagram) : wingBeta μ = μ.durfeeBottomLeg.transpose := rfl
/-- Cell membership characterization for `wingBeta μ`. -/
@[simp, grind =] theorem mem_wingBeta {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ wingBeta μ ↔ (μ.durfee + c.2, c.1) ∈ μ := by
  rw [wingBeta_def, YoungDiagram.mem_transpose, YoungDiagram.mem_durfeeBottomLeg]; rfl
/-- Transposition sends `wingAlpha` to `wingBeta`. -/
@[simp] theorem wingAlpha_transpose (μ : YoungDiagram) : wingAlpha μ.transpose = wingBeta μ := by
  rw [wingAlpha_def, YoungDiagram.durfeeRightArm_transpose, wingBeta_def]
/-- Transposition sends `wingBeta` to `wingAlpha`. -/
@[simp] theorem wingBeta_transpose (μ : YoungDiagram) : wingBeta μ.transpose = wingAlpha μ := by
  rw [wingBeta_def, YoungDiagram.durfeeBottomLeg_transpose, wingAlpha_def]
/-- Row lengths of `wingBeta μ` satisfy `(wingBeta μ).rowLen i = μ.colLen i - μ.durfee`. -/
@[simp] theorem rowLen_wingBeta (μ : YoungDiagram) (i : ℕ) :
    (wingBeta μ).rowLen i = μ.colLen i - μ.durfee := by
  rw [← wingAlpha_transpose, rowLen_wingAlpha, YoungDiagram.rowLen_transpose,
    YoungDiagram.durfee_transpose]
/-- The height `(wingBeta μ).colLen 0` is at most `μ.durfee`. -/
theorem wingBeta_colLen_zero_le (μ : YoungDiagram) : (wingBeta μ).colLen 0 ≤ μ.durfee := by
  rw [← wingAlpha_transpose, ← YoungDiagram.durfee_transpose]
  exact wingAlpha_colLen_zero_le μ.transpose
/-- The cell count of `wingBeta μ` equals `μ.durfeeBottomLeg.card`. -/
@[simp] theorem card_wingBeta (μ : YoungDiagram) : (wingBeta μ).card = μ.durfeeBottomLeg.card :=
  μ.durfeeBottomLeg.card_transpose
/-- The empty diagram has empty `wingBeta`. -/
@[simp] theorem wingBeta_bot : wingBeta ⊥ = ⊥ := by ext c; simp

/-- The intersection `I = wingAlpha μ ⊓ wingBeta μ` of the two superimposed Durfee wings. -/
def wingInter (μ : YoungDiagram) : YoungDiagram := wingAlpha μ ⊓ wingBeta μ
/-- Definitional unfolding of `wingInter`. -/
theorem wingInter_def (μ : YoungDiagram) : wingInter μ = wingAlpha μ ⊓ wingBeta μ := rfl
/-- Cell membership characterization for `wingInter μ`. -/
@[simp, grind =] theorem mem_wingInter {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ wingInter μ ↔ c ∈ wingAlpha μ ∧ c ∈ wingBeta μ := YoungDiagram.mem_inf
/-- Row lengths of `wingInter μ` equal `min ((wingAlpha μ).rowLen i) ((wingBeta μ).rowLen i)`. -/
theorem rowLen_wingInter (μ : YoungDiagram) (i : ℕ) :
    (wingInter μ).rowLen i = min ((wingAlpha μ).rowLen i) ((wingBeta μ).rowLen i) :=
  rowLen_inf _ _ i
/-- The height `(wingInter μ).colLen 0` is at most `μ.durfee`. -/
theorem wingInter_colLen_zero_le (μ : YoungDiagram) : (wingInter μ).colLen 0 ≤ μ.durfee :=
  (YoungDiagram.colLen_le_of_le inf_le_left 0).trans (wingAlpha_colLen_zero_le μ)
/-- Transposition leaves `wingInter` invariant. -/
@[simp] theorem wingInter_transpose (μ : YoungDiagram) : wingInter μ.transpose = wingInter μ := by
  simp [wingInter_def, inf_comm]
/-- The empty diagram has empty `wingInter`. -/
@[simp] theorem wingInter_bot : wingInter ⊥ = ⊥ := by simp [wingInter_def]

/-- The union `U = wingAlpha μ ⊔ wingBeta μ` of the two superimposed Durfee wings. -/
def wingUnion (μ : YoungDiagram) : YoungDiagram := wingAlpha μ ⊔ wingBeta μ
/-- Definitional unfolding of `wingUnion`. -/
theorem wingUnion_def (μ : YoungDiagram) : wingUnion μ = wingAlpha μ ⊔ wingBeta μ := rfl
/-- Cell membership characterization for `wingUnion μ`. -/
@[simp, grind =] theorem mem_wingUnion {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ wingUnion μ ↔ c ∈ wingAlpha μ ∨ c ∈ wingBeta μ := YoungDiagram.mem_sup
/-- Row lengths of `wingUnion μ` equal `max ((wingAlpha μ).rowLen i) ((wingBeta μ).rowLen i)`. -/
theorem rowLen_wingUnion (μ : YoungDiagram) (i : ℕ) :
    (wingUnion μ).rowLen i = max ((wingAlpha μ).rowLen i) ((wingBeta μ).rowLen i) :=
  rowLen_sup _ _ i
/-- The height `(wingUnion μ).colLen 0` is at most `μ.durfee`. -/
theorem wingUnion_colLen_zero_le (μ : YoungDiagram) : (wingUnion μ).colLen 0 ≤ μ.durfee := by
  rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, mem_wingUnion]
  rintro (h | h)
  · exact lt_irrefl _ ((YoungDiagram.mem_iff_lt_colLen.mp h).trans_le (wingAlpha_colLen_zero_le μ))
  · exact lt_irrefl _ ((YoungDiagram.mem_iff_lt_colLen.mp h).trans_le (wingBeta_colLen_zero_le μ))
/-- Transposition leaves `wingUnion` invariant. -/
@[simp] theorem wingUnion_transpose (μ : YoungDiagram) : wingUnion μ.transpose = wingUnion μ := by
  simp [wingUnion_def, sup_comm]
/-- The empty diagram has empty `wingUnion`. -/
@[simp] theorem wingUnion_bot : wingUnion ⊥ = ⊥ := by simp [wingUnion_def]
/-- `wingInter μ ≤ wingAlpha μ`. -/
theorem wingInter_le_wingAlpha (μ : YoungDiagram) : wingInter μ ≤ wingAlpha μ := inf_le_left
/-- `wingInter μ ≤ wingBeta μ`. -/
theorem wingInter_le_wingBeta (μ : YoungDiagram) : wingInter μ ≤ wingBeta μ := inf_le_right
/-- `wingAlpha μ ≤ wingUnion μ`. -/
theorem wingAlpha_le_wingUnion (μ : YoungDiagram) : wingAlpha μ ≤ wingUnion μ := le_sup_left
/-- `wingBeta μ ≤ wingUnion μ`. -/
theorem wingBeta_le_wingUnion (μ : YoungDiagram) : wingBeta μ ≤ wingUnion μ := le_sup_right
/-- `wingInter μ ≤ wingUnion μ`. -/
theorem wingInter_le_wingUnion (μ : YoungDiagram) : wingInter μ ≤ wingUnion μ := inf_le_sup

/-- The cell count of `μ` decomposes as `μ.durfee ^ 2 + (wingInter μ).card + (wingUnion μ).card`.
-/
theorem card_eq_durfee_sq_add_wingInter_wingUnion (μ : YoungDiagram) :
    μ.card = μ.durfee ^ 2 + (wingInter μ).card + (wingUnion μ).card := by
  have h1 := μ.card_eq_durfee_sq_add; have h2 := card_inf_add_card_sup (wingAlpha μ) (wingBeta μ)
  rw [← card_wingAlpha, ← card_wingBeta] at h1; rw [← wingInter_def, ← wingUnion_def] at h2
  omega

/-- Reconstructs a Young diagram of Durfee size `d` from wings `α` and `β` satisfying
`α.colLen 0 ≤ d` and `β.colLen 0 ≤ d`. -/
def ofDurfeeWings (d : ℕ) (α β : YoungDiagram) (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp d α.transpose β.transpose
    (by simpa [YoungDiagram.rowLen_transpose] using hα)
    (by simpa [YoungDiagram.rowLen_transpose] using hβ)
/-- Definitional unfolding of `ofDurfeeWings`. -/
theorem ofDurfeeWings_def (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    ofDurfeeWings d α β hα hβ = YoungDiagram.ofDurfeeDecomp d α.transpose β.transpose
      (by simpa [YoungDiagram.rowLen_transpose] using hα)
      (by simpa [YoungDiagram.rowLen_transpose] using hβ) := rfl
/-- Cell membership characterization for `ofDurfeeWings`. -/
@[simp, grind =] theorem mem_ofDurfeeWings {d : ℕ} {α β : YoungDiagram} {hα : α.colLen 0 ≤ d}
    {hβ : β.colLen 0 ≤ d} {c : ℕ × ℕ} :
    c ∈ ofDurfeeWings d α β hα hβ ↔
      (c.1 < d ∧ c.2 < d) ∨ (d ≤ c.2 ∧ (c.1, c.2 - d) ∈ α) ∨
        (d ≤ c.1 ∧ (c.2, c.1 - d) ∈ β) := by
  rw [ofDurfeeWings_def, YoungDiagram.mem_ofDurfeeDecomp, YoungDiagram.mem_transpose,
    YoungDiagram.mem_transpose]; rfl
/-- The Durfee size of `ofDurfeeWings d α β hα hβ` is `d`. -/
@[simp] theorem durfee_ofDurfeeWings (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    (ofDurfeeWings d α β hα hβ).durfee = d :=
  YoungDiagram.durfee_ofDurfeeDecomp d α.transpose β.transpose _ _
/-- Extracting `wingAlpha` from `ofDurfeeWings d α β hα hβ` recovers `α`. -/
@[simp] theorem wingAlpha_ofDurfeeWings (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    wingAlpha (ofDurfeeWings d α β hα hβ) = α := by
  rw [wingAlpha_def, ofDurfeeWings_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
    YoungDiagram.transpose_transpose]
/-- Extracting `wingBeta` from `ofDurfeeWings d α β hα hβ` recovers `β`. -/
@[simp] theorem wingBeta_ofDurfeeWings (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    wingBeta (ofDurfeeWings d α β hα hβ) = β := by
  rw [wingBeta_def, ofDurfeeWings_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
    YoungDiagram.transpose_transpose]
/-- Reassembling a Young diagram from its Durfee size and wings recovers the diagram. -/
@[simp] theorem ofDurfeeWings_durfee (μ : YoungDiagram) :
    ofDurfeeWings μ.durfee (wingAlpha μ) (wingBeta μ)
      (wingAlpha_colLen_zero_le μ) (wingBeta_colLen_zero_le μ) = μ := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_ofDurfeeWings, mem_wingAlpha,
    mem_wingBeta]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h2, hm⟩ | ⟨h1, hm⟩)
    · exact YoungDiagram.le_durfee_iff_subset.mp le_rfl c.1 h1 c.2 h2
    · simpa [Nat.add_sub_of_le h2] using hm
    · simpa [Nat.add_sub_of_le h1] using hm
  · intro hc; rcases lt_or_ge c.1 μ.durfee with h1 | h1
    · rcases lt_or_ge c.2 μ.durfee with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, by simpa [Nat.add_sub_of_le h2] using hc⟩)
    · rcases lt_or_ge c.2 μ.durfee with h2 | h2
      · exact Or.inr (Or.inr ⟨h1, by simpa [Nat.add_sub_of_le h1] using hc⟩)
      · exact False.elim (YoungDiagram.lt_durfee_iff.mpr (μ.up_left_mem h1 h2 hc)).false
/-- Reassembling a Young diagram `ν` of Durfee size `d` from its wings recovers `ν`. -/
theorem ofDurfeeWings_eq_of_durfee_eq {d : ℕ} {ν : YoungDiagram} (hd : ν.durfee = d)
    (hα : (wingAlpha ν).colLen 0 ≤ d) (hβ : (wingBeta ν).colLen 0 ≤ d) :
    ofDurfeeWings d (wingAlpha ν) (wingBeta ν) hα hβ = ν := by
  subst hd; exact ofDurfeeWings_durfee ν
/-- The cell count of `ofDurfeeWings d α β hα hβ` is `d ^ 2 + α.card + β.card`. -/
@[simp] theorem card_ofDurfeeWings (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    (ofDurfeeWings d α β hα hβ).card = d ^ 2 + α.card + β.card := by
  rw [ofDurfeeWings_def, YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_transpose,
    YoungDiagram.card_transpose]
/-- Transposing `ofDurfeeWings d α β hα hβ` swaps the wings `α` and `β`. -/
theorem transpose_ofDurfeeWings (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.colLen 0 ≤ d) :
    (ofDurfeeWings d α β hα hβ).transpose = ofDurfeeWings d β α hβ hα := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    mem_ofDurfeeWings, mem_ofDurfeeWings]
  dsimp only [Prod.swap]; tauto

/-- The skew difference finset `U \ I` of unpaired cells between two Young diagrams `I` and `U`.
-/
def skewDiffCells (I U : YoungDiagram) : Finset (ℕ × ℕ) := U.cells \ I.cells
/-- Definitional unfolding of `skewDiffCells`. -/
theorem skewDiffCells_def (I U : YoungDiagram) : skewDiffCells I U = U.cells \ I.cells := rfl
/-- Membership characterization for `skewDiffCells I U`. -/
@[simp, grind =] theorem mem_skewDiffCells {I U : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ skewDiffCells I U ↔ c ∈ U ∧ c ∉ I := Finset.mem_sdiff
/-- `skewDiffCells I I = ∅`. -/
@[simp] theorem skewDiffCells_self (I : YoungDiagram) : skewDiffCells I I = ∅ :=
  Finset.sdiff_self I.cells
/-- When `I ≤ U`, the cardinality of `skewDiffCells I U` is `U.card - I.card`. -/
theorem card_skewDiffCells {I U : YoungDiagram} (hIU : I ≤ U) :
    (skewDiffCells I U).card = U.card - I.card := Finset.card_sdiff_of_subset hIU

/-! ### Edge-Adjacency Graph and Diagonal Blocks -/

/-- Two grid cells in `ℕ × ℕ` are edge-adjacent if they share a horizontal or vertical edge. -/
def cellEdgeAdj (c₁ c₂ : ℕ × ℕ) : Prop :=
  (c₁.1 = c₂.1 ∧ (c₁.2 + 1 = c₂.2 ∨ c₂.2 + 1 = c₁.2)) ∨
    (c₁.2 = c₂.2 ∧ (c₁.1 + 1 = c₂.1 ∨ c₂.1 + 1 = c₁.1))

/-- Definitional unfolding of `cellEdgeAdj`. -/
theorem cellEdgeAdj_def (c₁ c₂ : ℕ × ℕ) :
    cellEdgeAdj c₁ c₂ =
      ((c₁.1 = c₂.1 ∧ (c₁.2 + 1 = c₂.2 ∨ c₂.2 + 1 = c₁.2)) ∨
        (c₁.2 = c₂.2 ∧ (c₁.1 + 1 = c₂.1 ∨ c₂.1 + 1 = c₁.1))) := rfl

/-- `cellEdgeAdj` is decidable. -/
instance instDecidableCellEdgeAdj : DecidableRel cellEdgeAdj := fun c₁ c₂ ↦
  inferInstanceAs (Decidable
    ((c₁.1 = c₂.1 ∧ (c₁.2 + 1 = c₂.2 ∨ c₂.2 + 1 = c₁.2)) ∨
      (c₁.2 = c₂.2 ∧ (c₁.1 + 1 = c₂.1 ∨ c₂.1 + 1 = c₁.1))))

/-- `cellEdgeAdj` is symmetric. -/
theorem cellEdgeAdj_symm {c₁ c₂ : ℕ × ℕ} (h : cellEdgeAdj c₁ c₂) : cellEdgeAdj c₂ c₁ := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    [exact Or.inl ⟨h1.symm, Or.inr h2⟩; exact Or.inl ⟨h1.symm, Or.inl h2⟩;
     exact Or.inr ⟨h1.symm, Or.inr h2⟩; exact Or.inr ⟨h1.symm, Or.inl h2⟩]

/-- Symmetry equivalence for `cellEdgeAdj`. -/
theorem cellEdgeAdj_comm (c₁ c₂ : ℕ × ℕ) : cellEdgeAdj c₁ c₂ ↔ cellEdgeAdj c₂ c₁ :=
  ⟨cellEdgeAdj_symm, cellEdgeAdj_symm⟩

/-- No cell is edge-adjacent to itself. -/
theorem cellEdgeAdj_irrefl (c : ℕ × ℕ) : ¬ cellEdgeAdj c c := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega

/-- Edge-adjacent cells are comparable in the product order on `ℕ × ℕ`. -/
theorem le_or_le_of_cellEdgeAdj {c₁ c₂ : ℕ × ℕ} (h : cellEdgeAdj c₁ c₂) :
    c₁ ≤ c₂ ∨ c₂ ≤ c₁ := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl (Prod.mk_le_mk.mpr ⟨h1.le, by omega⟩)
  · exact Or.inr (Prod.mk_le_mk.mpr ⟨h1.symm.le, by omega⟩)
  · exact Or.inl (Prod.mk_le_mk.mpr ⟨by omega, h1.le⟩)
  · exact Or.inr (Prod.mk_le_mk.mpr ⟨by omega, h1.symm.le⟩)

/-- The edge-adjacency simple graph on the skew remainder `skewDiffCells I U`. -/
def skewAdjGraph (I U : YoungDiagram) :
    SimpleGraph {c : ℕ × ℕ // c ∈ skewDiffCells I U} where
  Adj x y := cellEdgeAdj x.1 y.1
  symm := ⟨fun _ _ h ↦ cellEdgeAdj_symm h⟩
  loopless := ⟨fun x h ↦ cellEdgeAdj_irrefl x.1 h⟩

/-- Characterization of adjacency in `skewAdjGraph I U`. -/
@[simp, grind =] theorem skewAdjGraph_adj {I U : YoungDiagram}
    {x y : {c : ℕ × ℕ // c ∈ skewDiffCells I U}} :
    (skewAdjGraph I U).Adj x y ↔ cellEdgeAdj x.1 y.1 := Iff.rfl

/-- Decidable adjacency for `skewAdjGraph I U`. -/
instance instDecidableRelSkewAdjGraph (I U : YoungDiagram) :
    DecidableRel (skewAdjGraph I U).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (cellEdgeAdj x.1 y.1))

/-- Decidable equality on connected components of `skewAdjGraph I U`. -/
instance instDecidableEqSkewComponent (I U : YoungDiagram) :
    DecidableEq (skewAdjGraph I U).ConnectedComponent :=
  fun C₁ C₂ ↦ decidable_of_iff (∀ v, v ∈ C₁.supp ↔ v ∈ C₂.supp)
    ⟨fun h ↦ SimpleGraph.ConnectedComponent.supp_inj.mp (Set.ext h), fun h v ↦ by rw [h]⟩

/-- The number of edge-connected components of the skew remainder `U \ I`. -/
def diagonalBlockCount (I U : YoungDiagram) : ℕ :=
  Fintype.card (skewAdjGraph I U).ConnectedComponent

/-- Definitional unfolding of `diagonalBlockCount`. -/
theorem diagonalBlockCount_def (I U : YoungDiagram) :
    diagonalBlockCount I U = Fintype.card (skewAdjGraph I U).ConnectedComponent := rfl

/-- When `I = U`, there are zero diagonal blocks. -/
@[simp] theorem diagonalBlockCount_self (I : YoungDiagram) : diagonalBlockCount I I = 0 := by
  rw [diagonalBlockCount_def, Fintype.card_eq_zero_iff]
  exact SimpleGraph.isEmpty_connectedComponent_iff.mpr ⟨fun ⟨c, hc⟩ ↦ by simp at hc⟩

/-- The number `κ(μ)` of diagonal blocks of a Young diagram `μ`. -/
def diagramKappa (μ : YoungDiagram) : ℕ := diagonalBlockCount (wingInter μ) (wingUnion μ)

/-- Definitional unfolding of `diagramKappa`. -/
theorem diagramKappa_def (μ : YoungDiagram) :
    diagramKappa μ = diagonalBlockCount (wingInter μ) (wingUnion μ) := rfl

/-- The empty Young diagram has `diagramKappa ⊥ = 0`. -/
@[simp] theorem diagramKappa_bot : diagramKappa ⊥ = 0 := by simp [diagramKappa_def]

/-- Transposition preserves `diagramKappa`. -/
@[simp] theorem diagramKappa_transpose (μ : YoungDiagram) :
    diagramKappa μ.transpose = diagramKappa μ := by simp [diagramKappa_def]

/-- The number `κ(p)` of diagonal blocks of an integer partition `p`. -/
def kappa {n : ℕ} (p : Nat.Partition n) : ℕ := diagramKappa (YoungDiagram.ofPartition p)

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def {n : ℕ} (p : Nat.Partition n) :
    kappa p = diagramKappa (YoungDiagram.ofPartition p) := rfl

/-- The unique partition of `0` has `kappa p = 0`. -/
@[simp] theorem kappa_zero (p : Nat.Partition 0) : kappa p = 0 := by
  rw [kappa_def, YoungDiagram.durfee_eq_zero_iff.mp ((Nat.Partition.durfee_eq_zero_iff p).mpr rfl),
    diagramKappa_bot]

/-- Conjugation preserves `kappa`. -/
@[simp] theorem kappa_conjugate {n : ℕ} (p : Nat.Partition n) : kappa p.conjugate = kappa p := by
  rw [kappa_def, YoungDiagram.ofPartition_conjugate, diagramKappa_transpose, ← kappa_def]

/-- The finset of grid cells belonging to a connected component `C` of `skewAdjGraph I U`. -/
def blockCells {I U : YoungDiagram} (C : (skewAdjGraph I U).ConnectedComponent) :
    Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun v : {c : ℕ × ℕ // c ∈ skewDiffCells I U} ↦ v ∈ C.supp).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `blockCells`. -/
theorem blockCells_def {I U : YoungDiagram} (C : (skewAdjGraph I U).ConnectedComponent) :
    blockCells C =
      (Finset.univ.filter fun v : {c : ℕ × ℕ // c ∈ skewDiffCells I U} ↦ v ∈ C.supp).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization for `blockCells C`. -/
@[simp, grind =] theorem mem_blockCells_iff {I U : YoungDiagram}
    {C : (skewAdjGraph I U).ConnectedComponent} {c : ℕ × ℕ} :
    c ∈ blockCells C ↔
      ∃ h : c ∈ skewDiffCells I U, (skewAdjGraph I U).connectedComponentMk ⟨c, h⟩ = C := by
  rw [blockCells_def, Finset.mem_map]; constructor
  · rintro ⟨⟨x, hx⟩, hv, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
    exact ⟨hx, hv⟩
  · rintro ⟨hc, rfl⟩; exact ⟨⟨c, hc⟩, by simp, rfl⟩

/-- Every diagonal block `blockCells C` is nonempty. -/
theorem blockCells_nonempty {I U : YoungDiagram} (C : (skewAdjGraph I U).ConnectedComponent) :
    (blockCells C).Nonempty := by
  obtain ⟨v, hv⟩ := C.exists_rep; exact ⟨v.1, mem_blockCells_iff.mpr ⟨v.2, hv⟩⟩

/-- Every diagonal block `blockCells C` is a subset of `skewDiffCells I U`. -/
theorem blockCells_subset_skewDiffCells {I U : YoungDiagram}
    (C : (skewAdjGraph I U).ConnectedComponent) :
    blockCells C ⊆ skewDiffCells I U := fun _ hc ↦ (mem_blockCells_iff.mp hc).1

/-- Different connected components have different cell sets. -/
theorem blockCells_injective (I U : YoungDiagram) :
    Function.Injective (blockCells (I := I) (U := U)) := by
  intro C₁ C₂ h; obtain ⟨c, hc⟩ := blockCells_nonempty C₁
  obtain ⟨_, rfl⟩ := mem_blockCells_iff.mp hc
  obtain ⟨_, rfl⟩ := mem_blockCells_iff.mp (h ▸ hc); rfl

/-- Distinct connected components have disjoint cell sets. -/
theorem blockCells_disjoint_of_ne {I U : YoungDiagram}
    {C₁ C₂ : (skewAdjGraph I U).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (blockCells C₁) (blockCells C₂) := by
  rw [Finset.disjoint_left]; intro c h1 h2
  obtain ⟨_, rfl⟩ := mem_blockCells_iff.mp h1
  obtain ⟨_, heq⟩ := mem_blockCells_iff.mp h2; exact hne heq

/-- The finset of diagonal blocks (vertex subsets of the connected components of
`skewAdjGraph I U`). -/
def diagonalBlocks (I U : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  Finset.univ.image (blockCells (I := I) (U := U))

/-- Definitional unfolding of `diagonalBlocks`. -/
theorem diagonalBlocks_def (I U : YoungDiagram) :
    diagonalBlocks I U = Finset.univ.image (blockCells (I := I) (U := U)) := rfl

/-- Membership characterization for `diagonalBlocks I U`. -/
@[simp, grind =] theorem mem_diagonalBlocks_iff {I U : YoungDiagram} {B : Finset (ℕ × ℕ)} :
    B ∈ diagonalBlocks I U ↔ ∃ C : (skewAdjGraph I U).ConnectedComponent, blockCells C = B := by
  simp [diagonalBlocks_def]

/-- The cardinality of `diagonalBlocks I U` equals `diagonalBlockCount I U`. -/
@[simp] theorem card_diagonalBlocks (I U : YoungDiagram) :
    (diagonalBlocks I U).card = diagonalBlockCount I U := by
  rw [diagonalBlocks_def, Finset.card_image_of_injective _ (blockCells_injective I U),
    Finset.card_univ, diagonalBlockCount_def]

/-- Distinct blocks in `diagonalBlocks I U` are pairwise disjoint. -/
theorem pairwiseDisjoint_diagonalBlocks (I U : YoungDiagram) :
    (diagonalBlocks I U : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  obtain ⟨C₁, rfl⟩ := mem_diagonalBlocks_iff.mp (Finset.mem_coe.mp hB₁)
  obtain ⟨C₂, rfl⟩ := mem_diagonalBlocks_iff.mp (Finset.mem_coe.mp hB₂)
  exact blockCells_disjoint_of_ne (fun h ↦ hne (congrArg blockCells h))

/-- The diagonal blocks partition `skewDiffCells I U`. -/
@[simp] theorem biUnion_diagonalBlocks (I U : YoungDiagram) :
    (diagonalBlocks I U).biUnion id = skewDiffCells I U := by
  ext c; simp only [Finset.mem_biUnion, id_eq, mem_diagonalBlocks_iff]; constructor
  · rintro ⟨B, ⟨C, rfl⟩, hc⟩; exact blockCells_subset_skewDiffCells C hc
  · intro hc; let C := (skewAdjGraph I U).connectedComponentMk ⟨c, hc⟩
    exact ⟨blockCells C, ⟨C, rfl⟩, mem_blockCells_iff.mpr ⟨hc, rfl⟩⟩

/-! ### Successive Ranks and the Class `P^+` -/

/-- The `i`-th successive rank `σ_i(μ) = μ.rowLen i - μ.colLen i` of a Young diagram `μ`. -/
def successiveRank (μ : YoungDiagram) (i : ℕ) : ℤ := (μ.rowLen i : ℤ) - (μ.colLen i : ℤ)

/-- Definitional unfolding of `successiveRank`. -/
theorem successiveRank_def (μ : YoungDiagram) (i : ℕ) :
    successiveRank μ i = (μ.rowLen i : ℤ) - (μ.colLen i : ℤ) := rfl

/-- Transposing a Young diagram negates every successive rank. -/
@[simp] theorem successiveRank_transpose (μ : YoungDiagram) (i : ℕ) :
    successiveRank μ.transpose i = -successiveRank μ i := by simp [successiveRank_def]

/-- For `i < μ.durfee`, `successiveRank μ i` equals
`(wingAlpha μ).rowLen i - (wingBeta μ).rowLen i`. -/
theorem successiveRank_eq_wingAlpha_sub_wingBeta {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    successiveRank μ i = ((wingAlpha μ).rowLen i : ℤ) - ((wingBeta μ).rowLen i : ℤ) := by
  have hr := durfee_le_rowLen_of_lt hi; have hc := durfee_le_colLen_of_lt hi
  rw [successiveRank_def, rowLen_wingAlpha, rowLen_wingBeta, Nat.cast_sub hr, Nat.cast_sub hc]
  omega

/-- A Young diagram belongs to `P^+` if all its successive ranks on `{i | i < μ.durfee}` are
nonnegative. -/
def InPPlusYD (μ : YoungDiagram) : Prop := ∀ i < μ.durfee, 0 ≤ successiveRank μ i

/-- Definitional unfolding of `InPPlusYD`. -/
theorem inPPlusYD_def (μ : YoungDiagram) :
    InPPlusYD μ ↔ ∀ i < μ.durfee, 0 ≤ successiveRank μ i := Iff.rfl

/-- Constructive decidability of `InPPlusYD`. -/
instance instDecidableInPPlusYD (μ : YoungDiagram) : Decidable (InPPlusYD μ) :=
  Nat.decidableBallLT μ.durfee fun i _ ↦ 0 ≤ successiveRank μ i

/-- The empty Young diagram belongs to `P^+`. -/
@[simp] theorem inPPlusYD_bot : InPPlusYD ⊥ := fun _ hi ↦ by simp at hi

/-- A Young diagram `μ` belongs to `P^+` if and only if `wingBeta μ ≤ wingAlpha μ`. -/
theorem inPPlusYD_iff_wingBeta_le_wingAlpha {μ : YoungDiagram} :
    InPPlusYD μ ↔ wingBeta μ ≤ wingAlpha μ := by
  rw [inPPlusYD_def, YoungDiagram.le_iff_forall_rowLen_le]; constructor
  · intro h i; rcases lt_or_ge i μ.durfee with hi | hi
    · have hs := h i hi; rw [successiveRank_eq_wingAlpha_sub_wingBeta hi] at hs; omega
    · have h0 := YoungDiagram.rowLen_eq_zero_of_colLen_le ((wingBeta_colLen_zero_le μ).trans hi)
      omega
  · intro h i hi; have hrow := h i; rw [successiveRank_eq_wingAlpha_sub_wingBeta hi]; omega

/-- A Young diagram `μ` belongs to `P^+` if and only if `wingAlpha μ = wingUnion μ`. -/
theorem inPPlusYD_iff_wingAlpha_eq_wingUnion {μ : YoungDiagram} :
    InPPlusYD μ ↔ wingAlpha μ = wingUnion μ := by
  rw [inPPlusYD_iff_wingBeta_le_wingAlpha, wingUnion_def, eq_comm, sup_eq_left]

/-- A Young diagram `μ` belongs to `P^+` if and only if `wingBeta μ = wingInter μ`. -/
theorem inPPlusYD_iff_wingBeta_eq_wingInter {μ : YoungDiagram} :
    InPPlusYD μ ↔ wingBeta μ = wingInter μ := by
  rw [inPPlusYD_iff_wingBeta_le_wingAlpha, wingInter_def, eq_comm, inf_eq_right]

/-- A partition belongs to `P^+` if its Young diagram has all successive ranks nonnegative. -/
def InPPlus {n : ℕ} (p : Nat.Partition n) : Prop := InPPlusYD (YoungDiagram.ofPartition p)

/-- Definitional unfolding of `InPPlus`. -/
theorem inPPlus_def {n : ℕ} (p : Nat.Partition n) :
    InPPlus p ↔ InPPlusYD (YoungDiagram.ofPartition p) := Iff.rfl

/-- Constructive decidability of `InPPlus`. -/
instance instDecidableInPPlus {n : ℕ} (p : Nat.Partition n) : Decidable (InPPlus p) :=
  inferInstanceAs (Decidable (InPPlusYD (YoungDiagram.ofPartition p)))

/-- Every partition of `0` belongs to `P^+`. -/
@[simp] theorem inPPlus_zero (p : Nat.Partition 0) : InPPlus p := by
  have hbot : YoungDiagram.ofPartition p = ⊥ :=
    YoungDiagram.durfee_eq_zero_iff.mp ((Nat.Partition.durfee_eq_zero_iff p).mpr rfl)
  rw [inPPlus_def, hbot]; exact inPPlusYD_bot

/-! ### Block-Flipping Lemma -/

private theorem mem_or_mem_of_mem_skewDiff {I U α β : YoungDiagram}
    (hinf : α ⊓ β = I) (hsup : α ⊔ β = U) {c : ℕ × ℕ} (hc : c ∈ skewDiffCells I U) :
    (c ∈ α ∧ c ∉ β) ∨ (c ∈ β ∧ c ∉ α) := by
  rw [mem_skewDiffCells] at hc
  have hU : c ∈ α ⊔ β := hsup ▸ hc.1
  have hI : c ∉ α ⊓ β := hinf ▸ hc.2
  rw [YoungDiagram.mem_sup] at hU; rw [YoungDiagram.mem_inf, not_and] at hI
  rcases hU with hα | hβ
  · exact Or.inl ⟨hα, hI hα⟩
  · exact Or.inr ⟨hβ, fun hα ↦ hI hα hβ⟩

/-- If `α ⊓ β = I` and `α ⊔ β = U`, then any two edge-adjacent cells of `U \ I` lie in the same
wing difference (`α \ β` or `β \ α`). -/
theorem mem_wing_sdiff_congr_of_adj {I U α β : YoungDiagram} (hinf : α ⊓ β = I) (hsup : α ⊔ β = U)
    {u v : {c : ℕ × ℕ // c ∈ skewDiffCells I U}} (hadj : (skewAdjGraph I U).Adj u v) :
    u.1 ∈ α ↔ v.1 ∈ α := by
  rcases mem_or_mem_of_mem_skewDiff hinf hsup u.2 with ⟨huα, huβ⟩ | ⟨huβ, huα⟩ <;>
    rcases mem_or_mem_of_mem_skewDiff hinf hsup v.2 with ⟨hvα, hvβ⟩ | ⟨hvβ, hvα⟩
  · exact iff_of_true huα hvα
  · exfalso; rcases le_or_le_of_cellEdgeAdj (skewAdjGraph_adj.mp hadj) with h | h
    · exact huβ (β.isLowerSet h hvβ)
    · exact hvα (α.isLowerSet h huα)
  · exfalso; rcases le_or_le_of_cellEdgeAdj (skewAdjGraph_adj.mp hadj) with h | h
    · exact huα (α.isLowerSet h hvα)
    · exact hvβ (β.isLowerSet h huβ)
  · exact iff_of_false huα hvα

/-- If `α ⊓ β = I` and `α ⊔ β = U`, then reachable cells in `skewAdjGraph I U` agree on
membership in `α`. -/
theorem mem_wing_sdiff_congr_of_reachable {I U α β : YoungDiagram}
    (hinf : α ⊓ β = I) (hsup : α ⊔ β = U)
    {u v : {c : ℕ × ℕ // c ∈ skewDiffCells I U}} (hreach : (skewAdjGraph I U).Reachable u v) :
    u.1 ∈ α ↔ v.1 ∈ α := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons h _ ih => exact (mem_wing_sdiff_congr_of_adj hinf hsup h).trans ih

/-- Every connected component of `skewAdjGraph I U` lies wholly inside `α.cells \ β.cells` or
wholly inside `β.cells \ α.cells` whenever `α ⊓ β = I` and `α ⊔ β = U`. -/
theorem component_subset_sdiff_or_sdiff {I U α β : YoungDiagram}
    (hinf : α ⊓ β = I) (hsup : α ⊔ β = U) (C : (skewAdjGraph I U).ConnectedComponent) :
    blockCells C ⊆ α.cells \ β.cells ∨ blockCells C ⊆ β.cells \ α.cells := by
  obtain ⟨⟨v, hv_mem⟩, hv⟩ := C.exists_rep
  rcases mem_or_mem_of_mem_skewDiff hinf hsup hv_mem with ⟨hvα, _⟩ | ⟨_, hvα⟩
  · left; intro c hc; obtain ⟨hcU, hcmk⟩ := mem_blockCells_iff.mp hc
    have hreach := SimpleGraph.ConnectedComponent.exact (hcmk.trans hv.symm)
    have hcα := (mem_wing_sdiff_congr_of_reachable hinf hsup hreach).mpr hvα
    rcases mem_or_mem_of_mem_skewDiff hinf hsup hcU with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact Finset.mem_sdiff.mpr ⟨h1, h2⟩
    · exact False.elim (h2 hcα)
  · right; intro c hc; obtain ⟨hcU, hcmk⟩ := mem_blockCells_iff.mp hc
    have hreach := SimpleGraph.ConnectedComponent.exact (hcmk.trans hv.symm)
    rcases mem_or_mem_of_mem_skewDiff hinf hsup hcU with ⟨hα, _⟩ | ⟨h1, h2⟩
    · exact False.elim (hvα ((mem_wing_sdiff_congr_of_reachable hinf hsup hreach).mp hα))
    · exact Finset.mem_sdiff.mpr ⟨h1, h2⟩

private theorem reachable_col_step {I U : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : c₁ ∈ skewDiffCells I U) (hc₂ : c₂ ∈ skewDiffCells I U) (hle : c₁ ≤ c₂) :
    ∀ k : ℕ, c₁.1 ≤ k → k ≤ c₂.1 → ∃ hk : (k, c₁.2) ∈ skewDiffCells I U,
      (skewAdjGraph I U).Reachable ⟨c₁, hc₁⟩ ⟨(k, c₁.2), hk⟩ := by
  have hk_mem : ∀ k, c₁.1 ≤ k → k ≤ c₂.1 → (k, c₁.2) ∈ skewDiffCells I U := fun k hk1 hk2 ↦
    mem_skewDiffCells.mpr ⟨U.up_left_mem hk2 (Prod.mk_le_mk.mp hle).2 (mem_skewDiffCells.mp hc₂).1,
      fun hI ↦ (mem_skewDiffCells.mp hc₁).2 (I.up_left_mem hk1 le_rfl hI)⟩
  intro k hk1 hk2; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction m with
  | zero => refine ⟨hk_mem _ (by omega) hk2, ?_⟩; convert SimpleGraph.Reachable.rfl
  | succ m ih =>
    obtain ⟨hmem_prev, hreach_prev⟩ := ih (by omega) (by omega)
    refine ⟨hk_mem _ (by omega) hk2, hreach_prev.trans (SimpleGraph.Adj.reachable ?_)⟩
    rw [skewAdjGraph_adj]; exact Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩

private theorem reachable_row_step {I U : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : c₁ ∈ skewDiffCells I U) (hc₂ : c₂ ∈ skewDiffCells I U) (hle : c₁ ≤ c₂) :
    ∀ l : ℕ, c₁.2 ≤ l → l ≤ c₂.2 → ∃ hl : (c₂.1, l) ∈ skewDiffCells I U,
      (skewAdjGraph I U).Reachable ⟨c₁, hc₁⟩ ⟨(c₂.1, l), hl⟩ := by
  have hle' := Prod.mk_le_mk.mp hle
  have hl_mem : ∀ l, c₁.2 ≤ l → l ≤ c₂.2 → (c₂.1, l) ∈ skewDiffCells I U := fun l hl1 hl2 ↦
    mem_skewDiffCells.mpr ⟨U.up_left_mem le_rfl hl2 (mem_skewDiffCells.mp hc₂).1,
      fun hI ↦ (mem_skewDiffCells.mp hc₁).2 (I.up_left_mem hle'.1 hl1 hI)⟩
  intro l hl1 hl2; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl1
  induction m with
  | zero => exact reachable_col_step hc₁ hc₂ hle c₂.1 hle'.1 le_rfl
  | succ m ih =>
    obtain ⟨_, hreach_prev⟩ := ih (by omega) (by omega)
    refine ⟨hl_mem _ (by omega) hl2, hreach_prev.trans (SimpleGraph.Adj.reachable ?_)⟩
    rw [skewAdjGraph_adj]; exact Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩

/-- Any two cells `c₁ ≤ c₂` in `skewDiffCells I U` belong to the same connected component of
`skewAdjGraph I U`. -/
theorem reachable_of_le_in_skewDiffCells {I U : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : c₁ ∈ skewDiffCells I U) (hc₂ : c₂ ∈ skewDiffCells I U) (hle : c₁ ≤ c₂) :
    (skewAdjGraph I U).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ :=
  (reachable_row_step hc₁ hc₂ hle c₂.2 (Prod.mk_le_mk.mp hle).2 le_rfl).2

/-- Cells in distinct connected components of `skewAdjGraph I U` are pairwise incomparable in
`ℕ × ℕ`. -/
theorem incomparable_of_not_reachable {I U : YoungDiagram}
    {u v : {c : ℕ × ℕ // c ∈ skewDiffCells I U}} (hne : ¬ (skewAdjGraph I U).Reachable u v) :
    ¬ (u.1 ≤ v.1) ∧ ¬ (v.1 ≤ u.1) :=
  ⟨fun huv ↦ hne (reachable_of_le_in_skewDiffCells u.2 v.2 huv),
   fun hvu ↦ hne (reachable_of_le_in_skewDiffCells v.2 u.2 hvu).symm⟩

/-- Cells belonging to distinct diagonal blocks of `U \ I` are incomparable in `ℕ × ℕ`. -/
theorem incomparable_of_distinct_blocks {I U : YoungDiagram} {B₁ B₂ : Finset (ℕ × ℕ)}
    (hB₁ : B₁ ∈ diagonalBlocks I U) (hB₂ : B₂ ∈ diagonalBlocks I U) (hne : B₁ ≠ B₂)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ B₁) (hc₂ : c₂ ∈ B₂) :
    ¬ (c₁ ≤ c₂) ∧ ¬ (c₂ ≤ c₁) := by
  obtain ⟨C₁, rfl⟩ := mem_diagonalBlocks_iff.mp hB₁
  obtain ⟨C₂, rfl⟩ := mem_diagonalBlocks_iff.mp hB₂
  obtain ⟨h1, rfl⟩ := mem_blockCells_iff.mp hc₁
  obtain ⟨h2, rfl⟩ := mem_blockCells_iff.mp hc₂
  exact incomparable_of_not_reachable fun hr ↦ hne (congrArg blockCells
    (SimpleGraph.ConnectedComponent.sound hr))

/-- Adjoining a chosen finset `S` of diagonal blocks of `U \ I` to `I` produces a Young diagram.
-/
def blockSubsetDiagram (I U : YoungDiagram) (_hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) : YoungDiagram where
  cells := I.cells ∪ S.biUnion blockCells
  isLowerSet := by
    intro c₁ c₂ hle hc₁; rw [Finset.mem_coe, Finset.mem_union] at hc₁ ⊢
    rcases hc₁ with hcI | hcS
    · exact Or.inl (I.isLowerSet hle hcI)
    · obtain ⟨C, hCS, hcC⟩ := Finset.mem_biUnion.mp hcS
      obtain ⟨hc1U, rfl⟩ := mem_blockCells_iff.mp hcC
      have hc2U : c₂ ∈ U := U.isLowerSet hle (mem_skewDiffCells.mp hc1U).1
      by_cases hc2I : c₂ ∈ I
      · exact Or.inl hc2I
      · right; rw [Finset.mem_biUnion]
        have hc2_diff : c₂ ∈ skewDiffCells I U := mem_skewDiffCells.mpr ⟨hc2U, hc2I⟩
        refine ⟨(skewAdjGraph I U).connectedComponentMk ⟨c₂, hc2_diff⟩, ?_,
          mem_blockCells_iff.mpr ⟨hc2_diff, rfl⟩⟩
        rwa [SimpleGraph.ConnectedComponent.sound
          (reachable_of_le_in_skewDiffCells hc2_diff hc1U hle)]

/-- Definitional unfolding of `blockSubsetDiagram`. -/
theorem blockSubsetDiagram_def (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    (blockSubsetDiagram I U hIU S).cells = I.cells ∪ S.biUnion blockCells := rfl

/-- Cell membership characterization for `blockSubsetDiagram`. -/
@[simp, grind =] theorem mem_blockSubsetDiagram {I U : YoungDiagram} {hIU : I ≤ U}
    {S : Finset (skewAdjGraph I U).ConnectedComponent} {c : ℕ × ℕ} :
    c ∈ blockSubsetDiagram I U hIU S ↔
      c ∈ I ∨ ∃ h : c ∈ skewDiffCells I U, (skewAdjGraph I U).connectedComponentMk ⟨c, h⟩ ∈ S := by
  rw [← YoungDiagram.mem_cells, blockSubsetDiagram_def, Finset.mem_union, Finset.mem_biUnion,
    YoungDiagram.mem_cells]; constructor
  · rintro (hI | ⟨C, hCS, hcC⟩)
    · exact Or.inl hI
    · obtain ⟨hc, rfl⟩ := mem_blockCells_iff.mp hcC; exact Or.inr ⟨hc, hCS⟩
  · rintro (hI | ⟨hc, hS⟩)
    · exact Or.inl hI
    · exact Or.inr ⟨_, hS, mem_blockCells_iff.mpr ⟨hc, rfl⟩⟩

/-- `I ≤ blockSubsetDiagram I U hIU S`. -/
theorem le_blockSubsetDiagram (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    I ≤ blockSubsetDiagram I U hIU S := fun _ hc ↦ mem_blockSubsetDiagram.mpr (Or.inl hc)

/-- `blockSubsetDiagram I U hIU S ≤ U`. -/
theorem blockSubsetDiagram_le (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    blockSubsetDiagram I U hIU S ≤ U := by
  intro c hc; rcases mem_blockSubsetDiagram.mp hc with hcI | ⟨hcU, _⟩
  · exact hIU hcI
  · exact (mem_skewDiffCells.mp hcU).1

/-- Height preservation: `(blockSubsetDiagram I U hIU S).colLen 0 ≤ U.colLen 0`. -/
theorem blockSubsetDiagram_colLen_zero_le (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    (blockSubsetDiagram I U hIU S).colLen 0 ≤ U.colLen 0 :=
  YoungDiagram.colLen_le_of_le (blockSubsetDiagram_le I U hIU S) 0

/-- Complementary block subsets intersect at `I`. -/
theorem blockSubsetDiagram_inf_compl (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    blockSubsetDiagram I U hIU S ⊓ blockSubsetDiagram I U hIU Sᶜ = I := by
  ext c; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_inf, mem_blockSubsetDiagram]
  constructor
  · rintro ⟨hcI | ⟨_, hS1⟩, hcI' | ⟨_, hS2⟩⟩ <;> try exact hcI
    · exact hcI'
    · exact False.elim ((Finset.mem_compl.mp hS2) hS1)
  · intro hcI; exact ⟨Or.inl hcI, Or.inl hcI⟩

/-- Complementary block subsets unite to `U`. -/
theorem blockSubsetDiagram_sup_compl (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    blockSubsetDiagram I U hIU S ⊔ blockSubsetDiagram I U hIU Sᶜ = U := by
  ext c; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_sup, mem_blockSubsetDiagram]
  constructor
  · rintro (h | h)
    · exact blockSubsetDiagram_le I U hIU S (mem_blockSubsetDiagram.mpr h)
    · exact blockSubsetDiagram_le I U hIU Sᶜ (mem_blockSubsetDiagram.mpr h)
  · intro hcU; by_cases hcI : c ∈ I
    · exact Or.inl (Or.inl hcI)
    · have hcdiff : c ∈ skewDiffCells I U := mem_skewDiffCells.mpr ⟨hcU, hcI⟩
      by_cases hS : (skewAdjGraph I U).connectedComponentMk ⟨c, hcdiff⟩ ∈ S
      · exact Or.inl (Or.inr ⟨hcdiff, hS⟩)
      · exact Or.inr (Or.inr ⟨hcdiff, Finset.mem_compl.mpr hS⟩)

/-- Assigning all diagonal blocks yields `U`. -/
@[simp] theorem blockSubsetDiagram_univ (I U : YoungDiagram) (hIU : I ≤ U) :
    blockSubsetDiagram I U hIU Finset.univ = U := by
  ext c; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_blockSubsetDiagram]; constructor
  · rintro (hcI | ⟨hcU, _⟩)
    · exact hIU hcI
    · exact (mem_skewDiffCells.mp hcU).1
  · intro hcU; by_cases hcI : c ∈ I
    · exact Or.inl hcI
    · exact Or.inr ⟨mem_skewDiffCells.mpr ⟨hcU, hcI⟩, Finset.mem_univ _⟩

/-- Assigning no diagonal blocks yields `I`. -/
@[simp] theorem blockSubsetDiagram_empty (I U : YoungDiagram) (hIU : I ≤ U) :
    blockSubsetDiagram I U hIU ∅ = I := by ext c; simp [mem_blockSubsetDiagram]

/-- `blockSubsetDiagram I U hIU S = U` holds if and only if `S = Finset.univ`. -/
theorem blockSubsetDiagram_eq_upper_iff (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    blockSubsetDiagram I U hIU S = U ↔ S = Finset.univ := by
  constructor
  · intro h; ext C; simp only [Finset.mem_univ, iff_true]; obtain ⟨v, hv⟩ := C.exists_rep
    have hmem : v.1 ∈ blockSubsetDiagram I U hIU S := by
      rw [h]; exact (mem_skewDiffCells.mp v.2).1
    rcases mem_blockSubsetDiagram.mp hmem with hI | ⟨_, hS⟩
    · exact False.elim ((mem_skewDiffCells.mp v.2).2 hI)
    · rwa [← hv]
  · rintro rfl; exact blockSubsetDiagram_univ I U hIU

/-- **Block-flipping bijection**: subsets of diagonal blocks of `U \ I` correspond bijectively
to pairs `(α, β)` of Young diagrams satisfying `α ⊓ β = I` and `α ⊔ β = U`. -/
def blockFlipEquiv (I U : YoungDiagram) (hIU : I ≤ U) :
    Finset (skewAdjGraph I U).ConnectedComponent ≃
      {pair : YoungDiagram × YoungDiagram // pair.1 ⊓ pair.2 = I ∧ pair.1 ⊔ pair.2 = U} where
  toFun S :=
    ⟨(blockSubsetDiagram I U hIU S, blockSubsetDiagram I U hIU Sᶜ),
      blockSubsetDiagram_inf_compl I U hIU S, blockSubsetDiagram_sup_compl I U hIU S⟩
  invFun p := Finset.univ.filter fun C ↦ ∃ v ∈ C.supp, v.1 ∈ p.1.1
  left_inv S := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨v, hv, hvmem⟩; rcases mem_blockSubsetDiagram.mp hvmem with hvI | ⟨_, hvS⟩
      · exact False.elim ((mem_skewDiffCells.mp v.2).2 hvI)
      · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv; rwa [← hv]
    · intro hCS; obtain ⟨⟨c, hc⟩, hv⟩ := C.exists_rep
      have hv' : (skewAdjGraph I U).connectedComponentMk ⟨c, hc⟩ = C := hv
      refine ⟨⟨c, hc⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hv',
        mem_blockSubsetDiagram.mpr (Or.inr ⟨hc, ?_⟩)⟩
      rwa [hv']
  right_inv := by
    rintro ⟨⟨α, β⟩, hinf, hsup⟩; ext1; dsimp only
    let S := Finset.univ.filter fun C : (skewAdjGraph I U).ConnectedComponent ↦
      ∃ v ∈ C.supp, v.1 ∈ α
    have hα : blockSubsetDiagram I U hIU S = α := by
      ext c; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_blockSubsetDiagram]
      constructor
      · rintro (hcI | ⟨hcU, hS⟩)
        · exact (YoungDiagram.mem_inf.mp (hinf ▸ hcI)).1
        · obtain ⟨v, hv, hvα⟩ := (Finset.mem_filter.mp hS).2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
          exact (mem_wing_sdiff_congr_of_reachable hinf hsup
            (SimpleGraph.ConnectedComponent.exact hv.symm)).mpr hvα
      · intro hcα; by_cases hcI : c ∈ I
        · exact Or.inl hcI
        · have hcdiff : c ∈ skewDiffCells I U :=
            mem_skewDiffCells.mpr ⟨hsup ▸ YoungDiagram.mem_sup.mpr (Or.inl hcα), hcI⟩
          exact Or.inr ⟨hcdiff, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hcdiff⟩,
            SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hcα⟩⟩
    have hβ : blockSubsetDiagram I U hIU Sᶜ = β := by
      ext c; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_blockSubsetDiagram]
      constructor
      · rintro (hcI | ⟨hcU, hSc⟩)
        · exact (YoungDiagram.mem_inf.mp (hinf ▸ hcI)).2
        · rw [Finset.mem_compl, Finset.mem_filter] at hSc
          have hc_notα : c ∉ α := fun hcα ↦ hSc ⟨Finset.mem_univ _, ⟨c, hcU⟩,
            SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hcα⟩
          exact (YoungDiagram.mem_sup.mp (hsup ▸ (mem_skewDiffCells.mp hcU).1)).resolve_left
            hc_notα
      · intro hcβ; by_cases hcI : c ∈ I
        · exact Or.inl hcI
        · have hcα : c ∉ α := fun hcα ↦ hcI (hinf ▸ YoungDiagram.mem_inf.mpr ⟨hcα, hcβ⟩)
          have hcdiff : c ∈ skewDiffCells I U :=
            mem_skewDiffCells.mpr ⟨hsup ▸ YoungDiagram.mem_sup.mpr (Or.inr hcβ), hcI⟩
          refine Or.inr ⟨hcdiff, Finset.mem_compl.mpr ?_⟩
          rw [Finset.mem_filter]; rintro ⟨_, v, hv, hvα⟩
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
          exact hcα ((mem_wing_sdiff_congr_of_reachable hinf hsup
            (SimpleGraph.ConnectedComponent.exact hv.symm)).mpr hvα)
    exact Prod.ext hα hβ

/-- Forward evaluation of `blockFlipEquiv`. -/
@[simp] theorem blockFlipEquiv_apply (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    (blockFlipEquiv I U hIU S).1 = (blockSubsetDiagram I U hIU S, blockSubsetDiagram I U hIU Sᶜ) :=
  rfl

/-- Both wings produced by `blockFlipEquiv` have height at most `d` whenever `U.colLen 0 ≤ d`. -/
theorem blockFlipEquiv_colLen_zero_le {I U : YoungDiagram} (hIU : I ≤ U) {d : ℕ}
    (hUd : U.colLen 0 ≤ d) (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    (blockFlipEquiv I U hIU S).1.1.colLen 0 ≤ d ∧
      (blockFlipEquiv I U hIU S).1.2.colLen 0 ≤ d :=
  ⟨(blockSubsetDiagram_colLen_zero_le I U hIU S).trans hUd,
   (blockSubsetDiagram_colLen_zero_le I U hIU Sᶜ).trans hUd⟩

/-- Complementing the subset `S` swaps the two wings under `blockFlipEquiv`. -/
theorem blockFlipEquiv_compl (I U : YoungDiagram) (hIU : I ≤ U)
    (S : Finset (skewAdjGraph I U).ConnectedComponent) :
    (blockFlipEquiv I U hIU Sᶜ).1 = (blockFlipEquiv I U hIU S).1.swap := by
  simp [blockFlipEquiv_apply, compl_compl, Prod.swap]

/-- Swapping a pair `(α, β)` corresponds under `(blockFlipEquiv I U hIU).symm` to taking `Sᶜ`. -/
theorem blockFlipEquiv_symm_swap {I U : YoungDiagram} (hIU : I ≤ U)
    (pair : {p : YoungDiagram × YoungDiagram // p.1 ⊓ p.2 = I ∧ p.1 ⊔ p.2 = U}) :
    (blockFlipEquiv I U hIU).symm
        ⟨pair.1.swap, by rw [Prod.fst_swap, Prod.snd_swap, inf_comm]; exact pair.2.1,
          by rw [Prod.fst_swap, Prod.snd_swap, sup_comm]; exact pair.2.2⟩ =
      ((blockFlipEquiv I U hIU).symm pair)ᶜ := by
  apply (blockFlipEquiv I U hIU).injective; ext1
  rw [Equiv.apply_symm_apply, blockFlipEquiv_compl, Equiv.apply_symm_apply]

/-- Height-bounded block-flipping equivalence for fixed `d`, `I`, `U` with `I ≤ U` and
`U.colLen 0 ≤ d`. -/
def blockFlipBoundedEquiv (d : ℕ) (I U : YoungDiagram) (hIU : I ≤ U) (hUd : U.colLen 0 ≤ d) :
    Finset (skewAdjGraph I U).ConnectedComponent ≃
      {pair : YoungDiagram × YoungDiagram //
        pair.1 ⊓ pair.2 = I ∧ pair.1 ⊔ pair.2 = U ∧
          pair.1.colLen 0 ≤ d ∧ pair.2.colLen 0 ≤ d} where
  toFun S :=
    ⟨(blockFlipEquiv I U hIU S).1, (blockFlipEquiv I U hIU S).2.1, (blockFlipEquiv I U hIU S).2.2,
      (blockFlipEquiv_colLen_zero_le hIU hUd S).1, (blockFlipEquiv_colLen_zero_le hIU hUd S).2⟩
  invFun p := (blockFlipEquiv I U hIU).symm ⟨p.1, p.2.1, p.2.2.1⟩
  left_inv S := (blockFlipEquiv I U hIU).left_inv S
  right_inv p := by
    ext1; dsimp only
    exact congrArg Subtype.val ((blockFlipEquiv I U hIU).apply_symm_apply ⟨p.1, p.2.1, p.2.2.1⟩)

/-! ### Boolean Classes, Diagonal Pairing Theorem, and Euler Generating Series -/

/-- Equivalence relation grouping partitions of `n` that share the same Durfee size `d`, wing
intersection `I`, and wing union `U`. -/
def BooleanRel {n : ℕ} (p q : Nat.Partition n) : Prop :=
  (YoungDiagram.ofPartition p).durfee = (YoungDiagram.ofPartition q).durfee ∧
    wingInter (YoungDiagram.ofPartition p) = wingInter (YoungDiagram.ofPartition q) ∧
    wingUnion (YoungDiagram.ofPartition p) = wingUnion (YoungDiagram.ofPartition q)

/-- Definitional unfolding of `BooleanRel`. -/
theorem booleanRel_def {n : ℕ} (p q : Nat.Partition n) :
    BooleanRel p q ↔
      (YoungDiagram.ofPartition p).durfee = (YoungDiagram.ofPartition q).durfee ∧
        wingInter (YoungDiagram.ofPartition p) = wingInter (YoungDiagram.ofPartition q) ∧
        wingUnion (YoungDiagram.ofPartition p) = wingUnion (YoungDiagram.ofPartition q) := Iff.rfl

/-- `BooleanRel` is an equivalence relation on `Nat.Partition n`. -/
theorem equivalence_booleanRel (n : ℕ) : Equivalence (BooleanRel (n := n)) where
  refl _ := ⟨rfl, rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- The Boolean class of `p : Nat.Partition n` consisting of all partitions sharing the same
Durfee size, wing intersection, and wing union as `p`. -/
def booleanClass {n : ℕ} (p : Nat.Partition n) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun q ↦
    (YoungDiagram.ofPartition q).durfee = (YoungDiagram.ofPartition p).durfee ∧
      (wingInter (YoungDiagram.ofPartition q)).cells =
        (wingInter (YoungDiagram.ofPartition p)).cells ∧
      (wingUnion (YoungDiagram.ofPartition q)).cells =
        (wingUnion (YoungDiagram.ofPartition p)).cells

/-- Definitional unfolding of `booleanClass`. -/
theorem booleanClass_def {n : ℕ} (p : Nat.Partition n) :
    booleanClass p = Finset.univ.filter fun q ↦
      (YoungDiagram.ofPartition q).durfee = (YoungDiagram.ofPartition p).durfee ∧
        (wingInter (YoungDiagram.ofPartition q)).cells =
          (wingInter (YoungDiagram.ofPartition p)).cells ∧
        (wingUnion (YoungDiagram.ofPartition q)).cells =
          (wingUnion (YoungDiagram.ofPartition p)).cells := rfl

/-- Membership in `booleanClass p` is equivalent to `BooleanRel p q`. -/
@[simp, grind =] theorem mem_booleanClass_iff {n : ℕ} {p q : Nat.Partition n} :
    q ∈ booleanClass p ↔ BooleanRel p q := by
  rw [booleanClass_def, Finset.mem_filter, booleanRel_def, YoungDiagram.ext_iff,
    YoungDiagram.ext_iff]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, h3.symm⟩⟩

/-- Every partition belongs to its own Boolean class. -/
theorem mem_booleanClass_self {n : ℕ} (p : Nat.Partition n) : p ∈ booleanClass p :=
  mem_booleanClass_iff.mpr ((equivalence_booleanRel n).refl p)

/-- Two partitions have the same Boolean class iff they are `BooleanRel`-equivalent. -/
theorem booleanClass_eq_iff {n : ℕ} {p q : Nat.Partition n} :
    booleanClass p = booleanClass q ↔ BooleanRel p q := by
  constructor
  · intro h
    have hp : p ∈ booleanClass q := by rw [← h]; exact mem_booleanClass_self p
    exact (equivalence_booleanRel n).symm (mem_booleanClass_iff.mp hp)
  · intro h; ext r; simp only [mem_booleanClass_iff]
    exact ⟨fun hr ↦ (equivalence_booleanRel n).trans ((equivalence_booleanRel n).symm h) hr,
      fun hr ↦ (equivalence_booleanRel n).trans h hr⟩

/-- Distinct Boolean classes are disjoint. -/
theorem booleanClass_disjoint_or_eq {n : ℕ} (p q : Nat.Partition n) :
    Disjoint (booleanClass p) (booleanClass q) ∨ booleanClass p = booleanClass q := by
  by_cases h : BooleanRel p q
  · exact Or.inr (booleanClass_eq_iff.mpr h)
  · left; rw [Finset.disjoint_left]; intro r hrp hrq
    rw [mem_booleanClass_iff] at hrp hrq
    exact h ((equivalence_booleanRel n).trans hrp ((equivalence_booleanRel n).symm hrq))

/-- The collection of all Boolean classes of partitions of `n`. -/
def booleanClasses (n : ℕ) : Finset (Finset (Nat.Partition n)) := Finset.univ.image booleanClass

/-- Definitional unfolding of `booleanClasses`. -/
theorem booleanClasses_def (n : ℕ) : booleanClasses n = Finset.univ.image booleanClass := rfl

/-- Membership characterization for `booleanClasses n`. -/
@[simp, grind =] theorem mem_booleanClasses_iff {n : ℕ} {C : Finset (Nat.Partition n)} :
    C ∈ booleanClasses n ↔ ∃ p : Nat.Partition n, booleanClass p = C := by
  simp [booleanClasses_def]

/-- Distinct Boolean classes in `booleanClasses n` are pairwise disjoint. -/
theorem pairwiseDisjoint_booleanClasses (n : ℕ) :
    (booleanClasses n : Set (Finset (Nat.Partition n))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨p, rfl⟩ := mem_booleanClasses_iff.mp (Finset.mem_coe.mp hC₁)
  obtain ⟨q, rfl⟩ := mem_booleanClasses_iff.mp (Finset.mem_coe.mp hC₂)
  exact (booleanClass_disjoint_or_eq p q).resolve_right hne

/-- The Boolean classes in `booleanClasses n` partition `Nat.Partition n`. -/
@[simp] theorem biUnion_booleanClasses (n : ℕ) :
    (booleanClasses n).biUnion id = Finset.univ := by
  ext p; simp only [Finset.mem_biUnion, id_eq, mem_booleanClasses_iff, Finset.mem_univ, iff_true]
  exact ⟨booleanClass p, ⟨p, rfl⟩, mem_booleanClass_self p⟩

/-- Bijective parameterization of the Boolean class `booleanClass p` by subsets of diagonal blocks
of `p`. -/
def booleanClassEquiv {n : ℕ} (p : Nat.Partition n) :
    Finset (skewAdjGraph (wingInter (YoungDiagram.ofPartition p))
      (wingUnion (YoungDiagram.ofPartition p))).ConnectedComponent ≃ ↥(booleanClass p) :=
  let μ := YoungDiagram.ofPartition p
  let d := μ.durfee
  let I := wingInter μ
  let U := wingUnion μ
  let hIU := wingInter_le_wingUnion μ
  let hUd := wingUnion_colLen_zero_le μ
  { toFun := fun S ↦
      let b := blockFlipBoundedEquiv d I U hIU hUd S
      let ν := ofDurfeeWings d b.1.1 b.1.2 b.2.2.2.1 b.2.2.2.2
      have hcard : ν.card = n := by
        have hsum : b.1.1.card + b.1.2.card = I.card + U.card := by
          rw [← card_inf_add_card_sup b.1.1 b.1.2, b.2.1, b.2.2.1]
        have hμ := card_eq_durfee_sq_add_wingInter_wingUnion μ
        have hμn : μ.card = n := YoungDiagram.card_ofPartition p
        rw [card_ofDurfeeWings]; dsimp only [d, I, U] at hsum ⊢; omega
      let q := ν.toPartition hcard
      have hq : YoungDiagram.ofPartition q = ν := YoungDiagram.ofPartition_toPartition hcard
      ⟨q, mem_booleanClass_iff.mpr
        ⟨by rw [hq, durfee_ofDurfeeWings],
         by conv_rhs => rw [hq, wingInter_def, wingAlpha_ofDurfeeWings, wingBeta_ofDurfeeWings]
            exact b.2.1.symm,
         by conv_rhs => rw [hq, wingUnion_def, wingAlpha_ofDurfeeWings, wingBeta_ofDurfeeWings]
            exact b.2.2.1.symm⟩⟩
    invFun := fun ⟨q, hq⟩ ↦
      let hrel := mem_booleanClass_iff.mp hq
      let ν := YoungDiagram.ofPartition q
      (blockFlipBoundedEquiv d I U hIU hUd).symm
        ⟨(wingAlpha ν, wingBeta ν),
          by dsimp only [I, μ]; rw [← wingInter_def, hrel.2.1],
          by dsimp only [U, μ]; rw [← wingUnion_def, hrel.2.2],
          by dsimp only [d, μ]; rw [hrel.1]; exact wingAlpha_colLen_zero_le ν,
          by dsimp only [d, μ]; rw [hrel.1]; exact wingBeta_colLen_zero_le ν⟩
    left_inv := fun S ↦ by
      dsimp only
      apply (blockFlipBoundedEquiv d I U hIU hUd).injective
      rw [Equiv.apply_symm_apply]; ext1; dsimp only
      rw [YoungDiagram.ofPartition_toPartition, wingAlpha_ofDurfeeWings, wingBeta_ofDurfeeWings]
    right_inv := fun ⟨q, hq⟩ ↦ by
      ext1; apply YoungDiagram.ofPartition_injective; dsimp only
      rw [YoungDiagram.ofPartition_toPartition]
      set ν := YoungDiagram.ofPartition q
      have hrel := mem_booleanClass_iff.mp hq
      let rhs : {pair : YoungDiagram × YoungDiagram // pair.1 ⊓ pair.2 = I ∧
          pair.1 ⊔ pair.2 = U ∧ pair.1.colLen 0 ≤ d ∧ pair.2.colLen 0 ≤ d} :=
        ⟨(wingAlpha ν, wingBeta ν),
          by dsimp only [I, μ]; rw [← wingInter_def, hrel.2.1],
          by dsimp only [U, μ]; rw [← wingUnion_def, hrel.2.2],
          by dsimp only [d, μ]; rw [hrel.1]; exact wingAlpha_colLen_zero_le ν,
          by dsimp only [d, μ]; rw [hrel.1]; exact wingBeta_colLen_zero_le ν⟩
      have heq := (blockFlipBoundedEquiv d I U hIU hUd).apply_symm_apply rhs
      have h1 := congrArg (fun x ↦ x.1.1) heq
      have h2 := congrArg (fun x ↦ x.1.2) heq
      dsimp only [rhs, ν, d, μ] at h1 h2 ⊢
      have hν := ofDurfeeWings_eq_of_durfee_eq hrel.1.symm
        (by rw [hrel.1]; exact wingAlpha_colLen_zero_le ν)
        (by rw [hrel.1]; exact wingBeta_colLen_zero_le ν)
      conv_rhs => rw [← hν]
      ext c; simp only [YoungDiagram.mem_cells, mem_ofDurfeeWings, h1, h2] }

/-- Forward `ofPartition` image under `booleanClassEquiv`. -/
theorem ofPartition_booleanClassEquiv {n : ℕ} (p : Nat.Partition n)
    (S : Finset (skewAdjGraph (wingInter (YoungDiagram.ofPartition p))
      (wingUnion (YoungDiagram.ofPartition p))).ConnectedComponent) :
    YoungDiagram.ofPartition (booleanClassEquiv p S).1 =
      ofDurfeeWings (YoungDiagram.ofPartition p).durfee
        (blockSubsetDiagram (wingInter (YoungDiagram.ofPartition p))
          (wingUnion (YoungDiagram.ofPartition p))
          (wingInter_le_wingUnion (YoungDiagram.ofPartition p)) S)
        (blockSubsetDiagram (wingInter (YoungDiagram.ofPartition p))
          (wingUnion (YoungDiagram.ofPartition p))
          (wingInter_le_wingUnion (YoungDiagram.ofPartition p)) Sᶜ)
        ((blockSubsetDiagram_colLen_zero_le _ _ _ S).trans
          (wingUnion_colLen_zero_le (YoungDiagram.ofPartition p)))
        ((blockSubsetDiagram_colLen_zero_le _ _ _ Sᶜ).trans
          (wingUnion_colLen_zero_le (YoungDiagram.ofPartition p))) := by
  dsimp only [booleanClassEquiv, blockFlipBoundedEquiv, blockFlipEquiv]
  simp only [Equiv.coe_fn_mk]; rw [YoungDiagram.ofPartition_toPartition]

/-- Every Boolean class of `p` has cardinality `2 ^ kappa p`. -/
theorem card_booleanClass {n : ℕ} (p : Nat.Partition n) :
    (booleanClass p).card = 2 ^ kappa p := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (booleanClassEquiv p), Fintype.card_finset,
    kappa_def, diagramKappa_def, diagonalBlockCount_def]

/-- All members of a Boolean class share the same diagonal block count `kappa`. -/
theorem kappa_eq_of_mem_booleanClass {n : ℕ} {p q : Nat.Partition n} (hq : q ∈ booleanClass p) :
    kappa q = kappa p := by
  have hrel := mem_booleanClass_iff.mp hq
  rw [kappa_def, kappa_def, diagramKappa_def, diagramKappa_def, hrel.2.1, hrel.2.2]

/-- Every Boolean class contains a unique member with all successive ranks nonnegative (`InPPlus`).
-/
theorem existsUnique_inPPlus_booleanClass {n : ℕ} (p : Nat.Partition n) :
    ∃! q : Nat.Partition n, q ∈ booleanClass p ∧ InPPlus q := by
  let μ := YoungDiagram.ofPartition p
  let q₀ := (booleanClassEquiv p Finset.univ).1
  have hq₀_diag : YoungDiagram.ofPartition q₀ =
      ofDurfeeWings μ.durfee (wingUnion μ) (wingInter μ)
        (wingUnion_colLen_zero_le μ) (wingInter_colLen_zero_le μ) := by
    rw [ofPartition_booleanClassEquiv]; ext c; dsimp only [μ]
    simp only [YoungDiagram.mem_cells, mem_ofDurfeeWings, blockSubsetDiagram_univ,
      Finset.compl_univ, blockSubsetDiagram_empty]
  have hq₀_plus : InPPlus q₀ := by
    rw [inPPlus_def, inPPlusYD_iff_wingBeta_le_wingAlpha, hq₀_diag,
      wingAlpha_ofDurfeeWings, wingBeta_ofDurfeeWings]
    exact wingInter_le_wingUnion μ
  refine ⟨q₀, ⟨(booleanClassEquiv p Finset.univ).2, hq₀_plus⟩, ?_⟩
  rintro q ⟨hq_mem, hq_plus⟩
  have hrel := mem_booleanClass_iff.mp hq_mem
  apply YoungDiagram.ofPartition_injective; rw [hq₀_diag]
  have hα : wingAlpha (YoungDiagram.ofPartition q) = wingUnion μ := by
    dsimp only [μ]; rw [hrel.2.2]
    exact inPPlusYD_iff_wingAlpha_eq_wingUnion.mp ((inPPlus_def q).mp hq_plus)
  have hβ : wingBeta (YoungDiagram.ofPartition q) = wingInter μ := by
    dsimp only [μ]; rw [hrel.2.1]
    exact inPPlusYD_iff_wingBeta_eq_wingInter.mp ((inPPlus_def q).mp hq_plus)
  have hν := ofDurfeeWings_eq_of_durfee_eq hrel.1.symm
    (by rw [hrel.1]; exact wingAlpha_colLen_zero_le _)
    (by rw [hrel.1]; exact wingBeta_colLen_zero_le _)
  rw [← hν]; ext c; simp only [YoungDiagram.mem_cells, mem_ofDurfeeWings, hα, hβ]; rfl

/-- Summing `2 ^ kappa p` over `p ∈ P^+` of size `n` yields the total partition count `p(n)`. -/
theorem sum_inPPlus_two_pow_kappa (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, 2 ^ kappa p =
      Fintype.card (Nat.Partition n) := by
  calc ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, 2 ^ kappa p
      = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (booleanClass p).card :=
        Finset.sum_congr rfl fun p _ ↦ (card_booleanClass p).symm
    _ = ∑ C ∈ booleanClasses n, C.card := by
        refine Finset.sum_bij (fun p _ ↦ booleanClass p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p _; exact mem_booleanClasses_iff.mpr ⟨p, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨q, _, huniq⟩ := existsUnique_inPPlus_booleanClass p₁
          have h1 := huniq p₁ ⟨mem_booleanClass_self p₁, (Finset.mem_filter.mp hp₁).2⟩
          have h2 := huniq p₂ ⟨heq ▸ mem_booleanClass_self p₂, (Finset.mem_filter.mp hp₂).2⟩
          exact h1.trans h2.symm
        · intro C hC; obtain ⟨q, rfl⟩ := mem_booleanClasses_iff.mp hC
          obtain ⟨p, ⟨hp_mem, hp_plus⟩, _⟩ := existsUnique_inPPlus_booleanClass q
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_plus⟩, ?_⟩
          exact booleanClass_eq_iff.mpr
            ((equivalence_booleanRel n).symm (mem_booleanClass_iff.mp hp_mem))
    _ = ((booleanClasses n).biUnion id).card :=
        (Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne ↦
          pairwiseDisjoint_booleanClasses n hC₁ hC₂ hne)).symm
    _ = Fintype.card (Nat.Partition n) := by rw [biUnion_booleanClasses, Finset.card_univ]

/-- **Boolean realization of Euler's partition generating function**:
`∑_{p ∈ P^+} 2 ^ κ(p) X ^ |p| = partitionSeries R`. -/
theorem boolean_euler_gf (R : Type*) [CommRing R] :
    PowerSeries.mk
        (fun n ↦ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
          (2 : R) ^ kappa p) =
      Nat.Partition.partitionSeries R := by
  ext n; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_partitionSeries]
  simpa using congrArg (Nat.cast : ℕ → R) (sum_inPPlus_two_pow_kappa n)

/-- Reciprocal form of the Boolean Euler generating-series identity with
`PowerSeries.pentagonalSeries R`. -/
theorem boolean_euler_gf_mul_pentagonal (R : Type*) [CommRing R] :
    PowerSeries.mk
        (fun n ↦ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
          (2 : R) ^ kappa p) *
      PowerSeries.pentagonalSeries R = 1 := by
  rw [boolean_euler_gf, Nat.Partition.partitionSeries_mul_pentagonalSeries]

/-! ### Benchmark `(4, 3, 1)` and Conjugation Antipodal Map -/

/-- The partition `(4, 2, 2)` of `8`. -/
def partition422 : Nat.Partition 8 := ⟨{4, 2, 2}, by simp, by simp⟩
/-- Definitional unfolding of `partition422`. -/
theorem partition422_def : partition422 = ⟨{4, 2, 2}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition422`. -/
@[simp] theorem partition422_parts : partition422.parts = {4, 2, 2} := rfl

/-- The partition `(3, 3, 1, 1)` of `8`. -/
def partition3311 : Nat.Partition 8 := ⟨{3, 3, 1, 1}, by simp, by simp⟩
/-- Definitional unfolding of `partition3311`. -/
theorem partition3311_def : partition3311 = ⟨{3, 3, 1, 1}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition3311`. -/
@[simp] theorem partition3311_parts : partition3311.parts = {3, 3, 1, 1} := rfl

/-- The partition `(3, 2, 2, 1)` of `8`. -/
def partition3221 : Nat.Partition 8 := ⟨{3, 2, 2, 1}, by simp, by simp⟩
/-- Definitional unfolding of `partition3221`. -/
theorem partition3221_def : partition3221 = ⟨{3, 2, 2, 1}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition3221`. -/
@[simp] theorem partition3221_parts : partition3221.parts = {3, 2, 2, 1} := rfl

private theorem rowLens_ofPartition_concrete {n : ℕ} {p : Nat.Partition n} {l : List ℕ}
    (hp : p.parts = l) (hl : l.Pairwise (· ≥ ·)) :
    (YoungDiagram.ofPartition p).rowLens = l := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hp, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (hl.imp fun h ↦ by simpa using h)

private theorem durfee_eq_two_of_rowLens {n : ℕ} {p : Nat.Partition n} {l : List ℕ}
    (hl : (YoungDiagram.ofPartition p).rowLens = l)
    (h1 : 1 < l.getD 1 0) (h2 : l.getD 2 0 ≤ 2) :
    (YoungDiagram.ofPartition p).durfee = 2 := by
  apply le_antisymm
  · rw [← not_lt, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen,
      ← YoungDiagram.getD_rowLens, hl]; omega
  · have hm : (1, 1) ∈ YoungDiagram.ofPartition p := by
      rw [YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.getD_rowLens, hl]; exact h1
    have hlt := YoungDiagram.lt_durfee_iff.mpr hm; omega

private theorem mem_wingAlpha_of_rowLens {n : ℕ} {p : Nat.Partition n} {d : ℕ} {l : List ℕ}
    (hd : (YoungDiagram.ofPartition p).durfee = d)
    (hl : (YoungDiagram.ofPartition p).rowLens = l) {i j : ℕ} :
    (i, j) ∈ wingAlpha (YoungDiagram.ofPartition p) ↔ d + j < l.getD i 0 := by
  rw [mem_wingAlpha, hd, YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.getD_rowLens, hl]

private theorem mem_wingBeta_of_rowLens {n : ℕ} {p : Nat.Partition n} {d : ℕ} {l : List ℕ}
    (hd : (YoungDiagram.ofPartition p).durfee = d)
    (hl : (YoungDiagram.ofPartition p).rowLens = l) {i j : ℕ} :
    (i, j) ∈ wingBeta (YoungDiagram.ofPartition p) ↔ i < l.getD (d + j) 0 := by
  rw [mem_wingBeta, hd, YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.getD_rowLens, hl]

private theorem mem_four_cells {c : ℕ × ℕ} :
    c ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)) ↔ c.1 < 2 ∧ c.2 < 2 := by
  rcases c with ⟨i, j⟩; simp; omega

private theorem cells_wingAlpha_eq_two {n : ℕ} {p : Nat.Partition n} {l : List ℕ}
    (hd : (YoungDiagram.ofPartition p).durfee = 2)
    (hl : (YoungDiagram.ofPartition p).rowLens = l) (hl4 : l.getD 0 0 ≤ 4) :
    (wingAlpha (YoungDiagram.ofPartition p)).cells =
      ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
        (fun c ↦ 2 + c.2 < l.getD c.1 0) := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, Finset.mem_filter, mem_four_cells]; constructor
  · intro h
    have hi : i < 2 := hd ▸ (YoungDiagram.lt_colLen_zero_of_mem h).trans_le
      (wingAlpha_colLen_zero_le _)
    have hlt := (mem_wingAlpha_of_rowLens hd hl).mp h
    have hle : l.getD i 0 ≤ 4 := by
      have hanti := (YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le i)
      rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hl] at hanti
      exact hanti.trans hl4
    exact ⟨⟨hi, by omega⟩, hlt⟩
  · rintro ⟨_, hlt⟩; exact (mem_wingAlpha_of_rowLens hd hl).mpr hlt

private theorem cells_wingBeta_eq_two {n : ℕ} {p : Nat.Partition n} {l : List ℕ}
    (hd : (YoungDiagram.ofPartition p).durfee = 2)
    (hl : (YoungDiagram.ofPartition p).rowLens = l) (hlen : l.length ≤ 4) :
    (wingBeta (YoungDiagram.ofPartition p)).cells =
      ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter
        (fun c ↦ c.1 < l.getD (2 + c.2) 0) := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, Finset.mem_filter, mem_four_cells]; constructor
  · intro h
    have hi : i < 2 := hd ▸ (YoungDiagram.lt_colLen_zero_of_mem h).trans_le
      (wingBeta_colLen_zero_le _)
    have hlt := (mem_wingBeta_of_rowLens hd hl).mp h
    have hj : j < 2 := by
      by_contra! hj2; rw [List.getD_eq_default l 0 (by omega)] at hlt; omega
    exact ⟨⟨hi, hj⟩, hlt⟩
  · rintro ⟨_, hlt⟩; exact (mem_wingBeta_of_rowLens hd hl).mpr hlt

private theorem partition431_rowLens :
    (YoungDiagram.ofPartition partition431).rowLens = [4, 3, 1] :=
  rowLens_ofPartition_concrete partition431_parts (by decide)
private theorem partition422_rowLens :
    (YoungDiagram.ofPartition partition422).rowLens = [4, 2, 2] :=
  rowLens_ofPartition_concrete partition422_parts (by decide)
private theorem partition3311_rowLens :
    (YoungDiagram.ofPartition partition3311).rowLens = [3, 3, 1, 1] :=
  rowLens_ofPartition_concrete partition3311_parts (by decide)
private theorem partition3221_rowLens :
    (YoungDiagram.ofPartition partition3221).rowLens = [3, 2, 2, 1] :=
  rowLens_ofPartition_concrete partition3221_parts (by decide)

private theorem partition431_durfee : (YoungDiagram.ofPartition partition431).durfee = 2 :=
  durfee_eq_two_of_rowLens partition431_rowLens (by decide) (by decide)
private theorem partition422_durfee : (YoungDiagram.ofPartition partition422).durfee = 2 :=
  durfee_eq_two_of_rowLens partition422_rowLens (by decide) (by decide)
private theorem partition3311_durfee : (YoungDiagram.ofPartition partition3311).durfee = 2 :=
  durfee_eq_two_of_rowLens partition3311_rowLens (by decide) (by decide)
private theorem partition3221_durfee : (YoungDiagram.ofPartition partition3221).durfee = 2 :=
  durfee_eq_two_of_rowLens partition3221_rowLens (by decide) (by decide)

private theorem partition431_cells_wingAlpha :
    (wingAlpha (YoungDiagram.ofPartition partition431)).cells = {(0, 0), (0, 1), (1, 0)} := by
  rw [cells_wingAlpha_eq_two partition431_durfee partition431_rowLens (by decide)]; decide

private theorem partition431_cells_wingBeta :
    (wingBeta (YoungDiagram.ofPartition partition431)).cells = {(0, 0)} := by
  rw [cells_wingBeta_eq_two partition431_durfee partition431_rowLens (by decide)]; decide

private theorem partition431_skewDiffCells :
    skewDiffCells (wingInter (YoungDiagram.ofPartition partition431))
      (wingUnion (YoungDiagram.ofPartition partition431)) = {(0, 1), (1, 0)} := by
  rw [skewDiffCells_def, wingUnion_def, wingInter_def, YoungDiagram.cells_sup,
    YoungDiagram.cells_inf, partition431_cells_wingAlpha, partition431_cells_wingBeta]
  decide

/-- The benchmark partition `(4, 3, 1)` has `kappa partition431 = 2`. -/
theorem partition431_kappa : kappa partition431 = 2 := by
  rw [kappa_def, diagramKappa_def, diagonalBlockCount_def]
  set G := skewAdjGraph (wingInter (YoungDiagram.ofPartition partition431))
    (wingUnion (YoungDiagram.ofPartition partition431))
  have hbot : G = ⊥ := by
    ext u v; simp only [G, skewAdjGraph_adj, SimpleGraph.bot_adj, iff_false]
    have hu : u.1 = (0, 1) ∨ u.1 = (1, 0) := by simpa [partition431_skewDiffCells] using u.2
    have hv : v.1 = (0, 1) ∨ v.1 = (1, 0) := by simpa [partition431_skewDiffCells] using v.2
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide
  have hbij : Function.Bijective G.connectedComponentMk := by
    refine ⟨fun u v h ↦ ?_, Quot.mk_surjective⟩
    have hr := SimpleGraph.ConnectedComponent.exact h; rw [hbot] at hr
    exact SimpleGraph.reachable_bot.mp hr
  change Fintype.card G.ConnectedComponent = 2
  rw [Fintype.card_congr (Equiv.ofBijective G.connectedComponentMk hbij).symm, Fintype.card_coe,
    partition431_skewDiffCells]
  decide

/-- The benchmark partition `(4, 3, 1)` belongs to `P^+`. -/
theorem partition431_inPPlus : InPPlus partition431 := by
  rw [inPPlus_def, inPPlusYD_iff_wingBeta_le_wingAlpha]
  intro c hc; rw [← YoungDiagram.mem_cells] at hc ⊢
  rw [partition431_cells_wingBeta] at hc; rw [partition431_cells_wingAlpha]; simp_all

/-- The Boolean class of `(4, 3, 1)` has cardinality `4`. -/
theorem partition431_card_booleanClass : (booleanClass partition431).card = 4 := by
  rw [card_booleanClass, partition431_kappa]; decide

private theorem mem_booleanClass_of_wings {n : ℕ} {p q : Nat.Partition n} {d : ℕ}
    {αq βq Ip Up : Finset (ℕ × ℕ)} (hdp : (YoungDiagram.ofPartition p).durfee = d)
    (hdq : (YoungDiagram.ofPartition q).durfee = d)
    (hIp : (wingInter (YoungDiagram.ofPartition p)).cells = Ip)
    (hUp : (wingUnion (YoungDiagram.ofPartition p)).cells = Up)
    (hα : (wingAlpha (YoungDiagram.ofPartition q)).cells = αq)
    (hβ : (wingBeta (YoungDiagram.ofPartition q)).cells = βq)
    (hI : αq ∩ βq = Ip) (hU : αq ∪ βq = Up) : q ∈ booleanClass p := by
  rw [booleanClass_def, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hdq.trans hdp.symm, ?_, ?_⟩
  · rw [wingInter_def, YoungDiagram.cells_inf, hα, hβ, hI, hIp]
  · rw [wingUnion_def, YoungDiagram.cells_sup, hα, hβ, hU, hUp]

/-- All four partitions `(4, 3, 1)`, `(4, 2, 2)`, `(3, 3, 1, 1)`, and `(3, 2, 2, 1)` belong to
`booleanClass partition431`. -/
theorem partition431_mem_booleanClass :
    partition431 ∈ booleanClass partition431 ∧ partition422 ∈ booleanClass partition431 ∧
      partition3311 ∈ booleanClass partition431 ∧ partition3221 ∈ booleanClass partition431 := by
  have hI431 : (wingInter (YoungDiagram.ofPartition partition431)).cells = {(0, 0)} := by
    rw [wingInter_def, YoungDiagram.cells_inf, partition431_cells_wingAlpha,
      partition431_cells_wingBeta]; decide
  have hU431 : (wingUnion (YoungDiagram.ofPartition partition431)).cells =
      {(0, 0), (0, 1), (1, 0)} := by
    rw [wingUnion_def, YoungDiagram.cells_sup, partition431_cells_wingAlpha,
      partition431_cells_wingBeta]; decide
  exact ⟨mem_booleanClass_self partition431,
    mem_booleanClass_of_wings partition431_durfee partition422_durfee hI431 hU431
      (cells_wingAlpha_eq_two partition422_durfee partition422_rowLens (by decide))
      (cells_wingBeta_eq_two partition422_durfee partition422_rowLens (by decide))
      (by decide) (by decide),
    mem_booleanClass_of_wings partition431_durfee partition3311_durfee hI431 hU431
      (cells_wingAlpha_eq_two partition3311_durfee partition3311_rowLens (by decide))
      (cells_wingBeta_eq_two partition3311_durfee partition3311_rowLens (by decide))
      (by decide) (by decide),
    mem_booleanClass_of_wings partition431_durfee partition3221_durfee hI431 hU431
      (cells_wingAlpha_eq_two partition3221_durfee partition3221_rowLens (by decide))
      (cells_wingBeta_eq_two partition3221_durfee partition3221_rowLens (by decide))
      (by decide) (by decide)⟩

/-- Exact enumeration of the Boolean class of `(4, 3, 1)`:
`booleanClass partition431 = {partition431, partition422, partition3311, partition3221}`. -/
theorem partition431_booleanClass_eq :
    booleanClass partition431 = {partition431, partition422, partition3311, partition3221} := by
  have hm := partition431_mem_booleanClass
  have hsub : {partition431, partition422, partition3311, partition3221} ⊆
      booleanClass partition431 := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      [exact hm.1; exact hm.2.1; exact hm.2.2.1; exact hm.2.2.2]
  have hne : ∀ (p q : Nat.Partition 8) (k : ℕ), p.parts.count k ≠ q.parts.count k → p ≠ q :=
    fun _ _ k hk h ↦ hk (congrArg (fun r ↦ r.parts.count k) h)
  have h12 := hne partition431 partition422 3 (by simp)
  have h13 := hne partition431 partition3311 4 (by simp)
  have h14 := hne partition431 partition3221 4 (by simp)
  have h23 := hne partition422 partition3311 4 (by simp)
  have h24 := hne partition422 partition3221 4 (by simp)
  have h34 := hne partition3311 partition3221 2 (by simp)
  have hcard : ({partition431, partition422, partition3311, partition3221} :
      Finset (Nat.Partition 8)).card = (booleanClass partition431).card := by
    rw [partition431_card_booleanClass, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h12, h13, h14, h23, h24, h34]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

/-- Ordinary conjugation leaves every partition inside its own Boolean class. -/
theorem conjugate_mem_booleanClass {n : ℕ} (p : Nat.Partition n) :
    p.conjugate ∈ booleanClass p := by
  rw [mem_booleanClass_iff, booleanRel_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.durfee_transpose, wingInter_transpose, wingUnion_transpose]
  exact ⟨rfl, rfl, rfl⟩

/-- Ordinary conjugation preserves membership in any Boolean class. -/
theorem conjugate_mem_booleanClass_of_mem {n : ℕ} {p q : Nat.Partition n}
    (hq : q ∈ booleanClass p) : p.conjugate ∈ booleanClass p ∧ q.conjugate ∈ booleanClass p := by
  refine ⟨conjugate_mem_booleanClass p, ?_⟩
  rw [mem_booleanClass_iff] at hq ⊢
  exact (equivalence_booleanRel n).trans hq (mem_booleanClass_iff.mp (conjugate_mem_booleanClass q))

/-- Under `booleanClassEquiv`, taking the complement `Sᶜ` of the chosen block set corresponds to
ordinary partition conjugation (the antipodal involution on each Boolean class). -/
@[simp] theorem booleanClassEquiv_compl {n : ℕ} (p : Nat.Partition n)
    (S : Finset (skewAdjGraph (wingInter (YoungDiagram.ofPartition p))
      (wingUnion (YoungDiagram.ofPartition p))).ConnectedComponent) :
    (booleanClassEquiv p Sᶜ).1 = (booleanClassEquiv p S).1.conjugate := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, ofPartition_booleanClassEquiv,
    ofPartition_booleanClassEquiv]
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_ofDurfeeWings, compl_compl]
  dsimp only [Prod.swap]; tauto

/-- Under `(booleanClassEquiv p).symm`, conjugation corresponds to taking the complement `Sᶜ`. -/
theorem booleanClassEquiv_symm_conjugate {n : ℕ} {p q : Nat.Partition n}
    (hq : q ∈ booleanClass p) :
    (booleanClassEquiv p).symm
        ⟨q.conjugate, (conjugate_mem_booleanClass_of_mem hq).2⟩ =
      ((booleanClassEquiv p).symm ⟨q, hq⟩)ᶜ := by
  apply (booleanClassEquiv p).injective; ext1
  rw [Equiv.apply_symm_apply, booleanClassEquiv_compl, Equiv.apply_symm_apply]

/-! ### Zero-Block Self-Conjugate Corollary -/

/-- A Young diagram has zero diagonal blocks iff it is self-conjugate. -/
theorem diagramKappa_eq_zero_iff_isSelfConjugate {μ : YoungDiagram} :
    diagramKappa μ = 0 ↔ μ.IsSelfConjugate := by
  rw [diagramKappa_def, diagonalBlockCount_def, Fintype.card_eq_zero_iff,
    SimpleGraph.isEmpty_connectedComponent_iff, isEmpty_subtype]
  have hle_iff : wingAlpha μ = wingBeta μ ↔
      ∀ c : ℕ × ℕ, c ∉ skewDiffCells (wingInter μ) (wingUnion μ) := by
    simp only [mem_skewDiffCells, not_and, Classical.not_not]; constructor
    · intro h c hc; rw [mem_wingUnion] at hc; rw [mem_wingInter]
      rcases hc with ha | hb
      · exact ⟨ha, h ▸ ha⟩
      · exact ⟨h ▸ hb, hb⟩
    · intro h; have heq : wingInter μ = wingUnion μ := le_antisymm (wingInter_le_wingUnion μ) h
      apply le_antisymm
      · exact (wingAlpha_le_wingUnion μ).trans (heq.symm.le.trans (wingInter_le_wingBeta μ))
      · exact (wingBeta_le_wingUnion μ).trans (heq.symm.le.trans (wingInter_le_wingAlpha μ))
  rw [← hle_iff, YoungDiagram.isSelfConjugate_iff]; constructor
  · intro h
    conv_lhs => rw [← ofDurfeeWings_durfee μ, transpose_ofDurfeeWings]
    conv_rhs => rw [← ofDurfeeWings_durfee μ]
    ext c; simp only [YoungDiagram.mem_cells, mem_ofDurfeeWings, h]
  · intro h; rw [← wingAlpha_transpose, h]

/-- An integer partition has zero diagonal blocks iff it is self-conjugate. -/
theorem kappa_eq_zero_iff_isSelfConjugate {n : ℕ} {p : Nat.Partition n} :
    kappa p = 0 ↔ p.IsSelfConjugate := by
  rw [kappa_def, diagramKappa_eq_zero_iff_isSelfConjugate,
    ← Nat.Partition.isSelfConjugate_iff_ofPartition]

/-- The number of partitions of `n` with zero diagonal blocks equals `selfConjugateCount n`. -/
theorem card_filter_kappa_eq_zero (n : ℕ) :
    #{p : Nat.Partition n | kappa p = 0} = selfConjugateCount n := by
  rw [selfConjugateCount_def]; congr 1; ext p; simp [kappa_eq_zero_iff_isSelfConjugate]

end Papers.arxiv_2608_22291
