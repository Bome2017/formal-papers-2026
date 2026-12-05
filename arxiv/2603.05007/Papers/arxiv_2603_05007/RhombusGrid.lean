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
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Grid, Rhombus (in All Three Directions), $k = 4$: Carriers & Helpers

Formalization of the planar and toroidal rhombus grid carriers, general counting/pairing/duality
combinators, and the geometric codegree erratum of Duchêne, Gledel, and Stojaković
(*"Positional $s$-of-$k$ games"*, `arXiv:2603.05007v1`); Section 5.1 (`s = 1`) is in
`Papers.arxiv_2603_05007.RhombusGridS12`, Section 5.2 (`s = 2`) is in
`Papers.arxiv_2603_05007.RhombusGridS2`, Section 5.3 (`s = 3`) is in
`Papers.arxiv_2603_05007.RhombusGridS3`, and Section 5.4 (`s = 4`) is in
`Papers.arxiv_2603_05007.RhombusGridS4`.

- **Planar & Toroidal Carriers**: `rhombusGridGame R C` ($3RC$ winning rhombi, $4$-uniform) and
  `toroidalRhombusGridGame R C` on `ZMod R × ZMod C` ($3RC$ winning rhombi, $4$-uniform,
  $12$-regular), with codegree erratum witness `toroidalRhombusGridGame_codegree_origin_one_one`
  (`codegree (0, 0) (1, 1) = 5`, `¬ HasMaxCodegree 2`, `HasMaxCodegree 5` for $R, C \ge 4$).

## Source correspondence

- `main_journal.tex`, Section 5 (`\label{sec:rhombus}`,
  lines 593–776).

## Formalization Notes

- On `toroidalRhombusGridGame R C` ($R, C \ge 4$), `(0, 0)` and `(1, 1)` have codegree `5`
  (`toroidalRhombusGridGame_not_hasMaxCodegree_two`, `toroidalRhombusGridGame_hasMaxCodegree_five`),
  refuting Table 2's $q = 2$ assumption on the rhombus grid.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Canonical Planar Rhombus Grid Carrier on $\mathbb{Z} \times \mathbb{Z}$ -/

/-- Unit rhombus of Orientation 1 at `(x, y)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhombusDir1 (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Definitional unfolding of `rhombusDir1`. -/
lemma rhombusDir1_def (x y : ℤ) :
    rhombusDir1 x y = {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)} := rfl

@[simp]
lemma mem_rhombusDir1 {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ rhombusDir1 x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1) := by
  simp [rhombusDir1]

/-- Unit rhombus of Orientation 2 at `(x, y)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhombusDir2 (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x + 1, y), (x + 1, y + 1), (x + 2, y + 1)}

/-- Definitional unfolding of `rhombusDir2`. -/
lemma rhombusDir2_def (x y : ℤ) :
    rhombusDir2 x y = {(x, y), (x + 1, y), (x + 1, y + 1), (x + 2, y + 1)} := rfl

@[simp]
lemma mem_rhombusDir2 {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ rhombusDir2 x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x + 1, y + 1) ∨ v = (x + 2, y + 1) := by
  simp [rhombusDir2]

/-- Unit rhombus of Orientation 3 at `(x, y)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhombusDir3 (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x, y + 1), (x + 1, y + 1), (x + 1, y + 2)}

/-- Definitional unfolding of `rhombusDir3`. -/
lemma rhombusDir3_def (x y : ℤ) :
    rhombusDir3 x y = {(x, y), (x, y + 1), (x + 1, y + 1), (x + 1, y + 2)} := rfl

@[simp]
lemma mem_rhombusDir3 {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ rhombusDir3 x y ↔
      v = (x, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1) ∨ v = (x + 1, y + 2) := by
  simp [rhombusDir3]

/-- Predicate characterizing unit rhombi in any of the three orientations. -/
def IsRhombus (e : Finset (ℤ × ℤ)) : Prop :=
  ∃ x y : ℤ, e = rhombusDir1 x y ∨ e = rhombusDir2 x y ∨ e = rhombusDir3 x y

@[simp] lemma card_rhombusDir1 (x y : ℤ) : (rhombusDir1 x y).card = 4 := by
  rw [rhombusDir1, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

@[simp] lemma card_rhombusDir2 (x y : ℤ) : (rhombusDir2 x y).card = 4 := by
  rw [rhombusDir2, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

@[simp] lemma card_rhombusDir3 (x y : ℤ) : (rhombusDir3 x y).card = 4 := by
  rw [rhombusDir3, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

lemma IsRhombus.card_eq_four {e : Finset (ℤ × ℤ)} (h : IsRhombus e) : e.card = 4 := by
  rcases h with ⟨x, y, rfl | rfl | rfl⟩ <;> simp

lemma mem_rhombusDir1_bounds {x y a b : ℤ} (h : (a, b) ∈ rhombusDir1 x y) :
    x ≤ a ∧ a ≤ x + 1 ∧ y ≤ b ∧ b ≤ y + 1 := by
  simp only [rhombusDir1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h; omega

lemma mem_rhombusDir2_bounds {x y a b : ℤ} (h : (a, b) ∈ rhombusDir2 x y) :
    x ≤ a ∧ a ≤ x + 2 ∧ y ≤ b ∧ b ≤ y + 1 := by
  simp only [rhombusDir2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h; omega

lemma mem_rhombusDir3_bounds {x y a b : ℤ} (h : (a, b) ∈ rhombusDir3 x y) :
    x ≤ a ∧ a ≤ x + 1 ∧ y ≤ b ∧ b ≤ y + 2 := by
  simp only [rhombusDir3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h; omega

@[simp] lemma rhombusDir1_inj {x₁ y₁ x₂ y₂ : ℤ} :
    rhombusDir1 x₁ y₁ = rhombusDir1 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ by
    have h1 : (x₁, y₁) ∈ rhombusDir1 x₂ y₂ := h ▸ by simp [rhombusDir1]
    have h2 : (x₂, y₂) ∈ rhombusDir1 x₁ y₁ := h.symm ▸ by simp [rhombusDir1]
    have := mem_rhombusDir1_bounds h1; have := mem_rhombusDir1_bounds h2; omega,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp] lemma rhombusDir2_inj {x₁ y₁ x₂ y₂ : ℤ} :
    rhombusDir2 x₁ y₁ = rhombusDir2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ by
    have h1 : (x₁, y₁) ∈ rhombusDir2 x₂ y₂ := h ▸ by simp [rhombusDir2]
    have h2 : (x₂, y₂) ∈ rhombusDir2 x₁ y₁ := h.symm ▸ by simp [rhombusDir2]
    have := mem_rhombusDir2_bounds h1; have := mem_rhombusDir2_bounds h2; omega,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp] lemma rhombusDir3_inj {x₁ y₁ x₂ y₂ : ℤ} :
    rhombusDir3 x₁ y₁ = rhombusDir3 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ by
    have h1 : (x₁, y₁) ∈ rhombusDir3 x₂ y₂ := h ▸ by simp [rhombusDir3]
    have h2 : (x₂, y₂) ∈ rhombusDir3 x₁ y₁ := h.symm ▸ by simp [rhombusDir3]
    have := mem_rhombusDir3_bounds h1; have := mem_rhombusDir3_bounds h2; omega,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

lemma rhombusDir1_ne_rhombusDir2 (x₁ y₁ x₂ y₂ : ℤ) :
    rhombusDir1 x₁ y₁ ≠ rhombusDir2 x₂ y₂ := fun h ↦ by
  have h1 : (x₂, y₂) ∈ rhombusDir1 x₁ y₁ := h.symm ▸ by simp [rhombusDir2]
  have h2 : (x₂ + 2, y₂ + 1) ∈ rhombusDir1 x₁ y₁ := h.symm ▸ by simp [rhombusDir2]
  have := mem_rhombusDir1_bounds h1; have := mem_rhombusDir1_bounds h2; omega

lemma rhombusDir1_ne_rhombusDir3 (x₁ y₁ x₂ y₂ : ℤ) :
    rhombusDir1 x₁ y₁ ≠ rhombusDir3 x₂ y₂ := fun h ↦ by
  have h1 : (x₂, y₂) ∈ rhombusDir1 x₁ y₁ := h.symm ▸ by simp [rhombusDir3]
  have h2 : (x₂ + 1, y₂ + 2) ∈ rhombusDir1 x₁ y₁ := h.symm ▸ by simp [rhombusDir3]
  have := mem_rhombusDir1_bounds h1; have := mem_rhombusDir1_bounds h2; omega

lemma rhombusDir2_ne_rhombusDir3 (x₁ y₁ x₂ y₂ : ℤ) :
    rhombusDir2 x₁ y₁ ≠ rhombusDir3 x₂ y₂ := fun h ↦ by
  have h1 : (x₁, y₁) ∈ rhombusDir3 x₂ y₂ := h ▸ by simp [rhombusDir2]
  have h2 : (x₁ + 2, y₁ + 1) ∈ rhombusDir3 x₂ y₂ := h ▸ by simp [rhombusDir2]
  have := mem_rhombusDir3_bounds h1; have := mem_rhombusDir3_bounds h2; omega

/-- Base index rectangle $[0, R) \times [0, C) \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhombusGridIndices (R C : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) R ×ˢ Finset.Ico (0 : ℤ) C

/-- Orientation 1 winning-set family on the $R \times C$ grid. -/
@[expose] def rhombusDir1WinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (rhombusGridIndices R C).image (fun p ↦ rhombusDir1 p.1 p.2)

/-- Orientation 2 winning-set family on the $R \times C$ grid. -/
@[expose] def rhombusDir2WinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (rhombusGridIndices R C).image (fun p ↦ rhombusDir2 p.1 p.2)

/-- Orientation 3 winning-set family on the $R \times C$ grid. -/
@[expose] def rhombusDir3WinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (rhombusGridIndices R C).image (fun p ↦ rhombusDir3 p.1 p.2)

/-- Complete family of $3 R C$ unit rhombi on the $R \times C$ grid. -/
@[expose] def rhombusGridWinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  rhombusDir1WinningSets R C ∪ rhombusDir2WinningSets R C ∪ rhombusDir3WinningSets R C

/-- Board of the $R \times C$ rhombus grid game on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def rhombusGridBoard (R C : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (R + 2) ×ˢ Finset.Ico (0 : ℤ) (C + 2)

private lemma rhombusDir_disj {R C : ℕ} (f g : ℤ → ℤ → Finset (ℤ × ℤ))
    (hNe : ∀ x₁ y₁ x₂ y₂, f x₁ y₁ ≠ g x₂ y₂) :
    Disjoint ((rhombusGridIndices R C).image (fun p ↦ f p.1 p.2))
      ((rhombusGridIndices R C).image (fun p ↦ g p.1 p.2)) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨_, _⟩, _, hEq⟩ := Finset.mem_image.mp h2; exact hNe _ _ _ _ hEq.symm

lemma disjoint_rhombusDir1WinningSets_rhombusDir2WinningSets (R C : ℕ) :
    Disjoint (rhombusDir1WinningSets R C) (rhombusDir2WinningSets R C) :=
  rhombusDir_disj rhombusDir1 rhombusDir2 rhombusDir1_ne_rhombusDir2

lemma disjoint_rhombusDir1WinningSets_rhombusDir3WinningSets (R C : ℕ) :
    Disjoint (rhombusDir1WinningSets R C) (rhombusDir3WinningSets R C) :=
  rhombusDir_disj rhombusDir1 rhombusDir3 rhombusDir1_ne_rhombusDir3

lemma disjoint_rhombusDir2WinningSets_rhombusDir3WinningSets (R C : ℕ) :
    Disjoint (rhombusDir2WinningSets R C) (rhombusDir3WinningSets R C) :=
  rhombusDir_disj rhombusDir2 rhombusDir3 rhombusDir2_ne_rhombusDir3

@[simp] lemma card_rhombusGridWinningSets (R C : ℕ) :
    (rhombusGridWinningSets R C).card = 3 * (R * C) := by
  have hCard : ∀ f : ℤ → ℤ → Finset (ℤ × ℤ),
      (∀ x₁ y₁ x₂ y₂, f x₁ y₁ = f x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) →
      ((rhombusGridIndices R C).image (fun p ↦ f p.1 p.2)).card = R * C := fun f hf ↦ by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hf _ _ _ _ h).1
      (hf _ _ _ _ h).2)]; simp [rhombusGridIndices]
  rw [rhombusGridWinningSets, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_rhombusDir1WinningSets_rhombusDir3WinningSets R C,
       disjoint_rhombusDir2WinningSets_rhombusDir3WinningSets R C⟩),
    Finset.card_union_of_disjoint (disjoint_rhombusDir1WinningSets_rhombusDir2WinningSets R C),
    rhombusDir1WinningSets, rhombusDir2WinningSets, rhombusDir3WinningSets,
    hCard _ (fun _ _ _ _ h ↦ rhombusDir1_inj.mp h),
    hCard _ (fun _ _ _ _ h ↦ rhombusDir2_inj.mp h),
    hCard _ (fun _ _ _ _ h ↦ rhombusDir3_inj.mp h)]; ring

lemma rhombus_subset_board {R C : ℕ} (f : ℤ → ℤ → Finset (ℤ × ℤ))
    (hB : ∀ x y a b, (a, b) ∈ f x y → x ≤ a ∧ a ≤ x + 2 ∧ y ≤ b ∧ b ≤ y + 2) :
    ∀ e ∈ (rhombusGridIndices R C).image (fun p ↦ f p.1 p.2), e ⊆ rhombusGridBoard R C := by
  intro e he ⟨_, _⟩ hv; obtain ⟨⟨_, _⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  simp only [rhombusGridIndices, rhombusGridBoard, Finset.mem_product, Finset.mem_Ico] at hxy ⊢
  have := hB _ _ _ _ hv; omega

/-- Orientation 1 rhombus subgame on the $R \times C$ grid. -/
@[expose] def rhombusDir1Game (R C : ℕ) : PositionalGame (ℤ × ℤ) :=
  ⟨rhombusGridBoard R C, rhombusDir1WinningSets R C, rhombus_subset_board rhombusDir1
    (fun _ _ _ _ h ↦ by have := mem_rhombusDir1_bounds h; omega)⟩

/-- Orientation 2 rhombus subgame on the $R \times C$ grid. -/
@[expose] def rhombusDir2Game (R C : ℕ) : PositionalGame (ℤ × ℤ) :=
  ⟨rhombusGridBoard R C, rhombusDir2WinningSets R C, rhombus_subset_board rhombusDir2
    (fun _ _ _ _ h ↦ by have := mem_rhombusDir2_bounds h; omega)⟩

/-- Orientation 3 rhombus subgame on the $R \times C$ grid. -/
@[expose] def rhombusDir3Game (R C : ℕ) : PositionalGame (ℤ × ℤ) :=
  ⟨rhombusGridBoard R C, rhombusDir3WinningSets R C, rhombus_subset_board rhombusDir3
    (fun _ _ _ _ h ↦ by have := mem_rhombusDir3_bounds h; omega)⟩

/-- Canonical $R \times C$ rhombus grid game $\mathcal{G}_\lozenge$ on $\mathbb{Z}^2$. -/
@[expose] def rhombusGridGame (R C : ℕ) : PositionalGame (ℤ × ℤ) :=
  ⟨rhombusGridBoard R C, rhombusGridWinningSets R C, fun e he ↦ by
    simp only [rhombusGridWinningSets, Finset.mem_union] at he
    rcases he with (he | he) | he
    · exact (rhombusDir1Game R C).winningSets_subset_board e he
    · exact (rhombusDir2Game R C).winningSets_subset_board e he
    · exact (rhombusDir3Game R C).winningSets_subset_board e he⟩

@[simp] lemma mem_rhombusGridBoard {R C : ℕ} {v : ℤ × ℤ} :
    v ∈ (rhombusGridGame R C).board ↔ 0 ≤ v.1 ∧ v.1 < R + 2 ∧ 0 ≤ v.2 ∧ v.2 < C + 2 := by
  simp [rhombusGridGame, rhombusGridBoard, and_assoc]

lemma rhombusDir1_mem_winningSets {R C : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxR : x < R) (hy0 : 0 ≤ y) (hyC : y < C) :
    rhombusDir1 x y ∈ (rhombusGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hx0, hxR⟩, Finset.mem_Ico.mpr ⟨hy0, hyC⟩⟩, rfl⟩))

lemma rhombusDir2_mem_winningSets {R C : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxR : x < R) (hy0 : 0 ≤ y) (hyC : y < C) :
    rhombusDir2 x y ∈ (rhombusGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hx0, hxR⟩, Finset.mem_Ico.mpr ⟨hy0, hyC⟩⟩, rfl⟩))

lemma rhombusDir3_mem_winningSets {R C : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxR : x < R) (hy0 : 0 ≤ y) (hyC : y < C) :
    rhombusDir3 x y ∈ (rhombusGridGame R C).winningSets :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hx0, hxR⟩, Finset.mem_Ico.mpr ⟨hy0, hyC⟩⟩, rfl⟩)

/-- `rhombusGridGame R C` is $4$-uniform ($k = 4$). -/
theorem rhombusGridGame_isUniform (R C : ℕ) : (rhombusGridGame R C).IsUniform 4 := by
  intro e he; simp only [rhombusGridGame, rhombusGridWinningSets, Finset.mem_union] at he
  rcases he with (he | he) | he <;> (obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp he; simp)

/-- Number of winning sets in `rhombusGridGame R C`. -/
@[simp] theorem rhombusGridGame_numWinningSets (R C : ℕ) :
    (rhombusGridGame R C).numWinningSets = 3 * (R * C) :=
  card_rhombusGridWinningSets R C

/-- Orientation decomposition of `(rhombusGridGame R C).winningSets`. -/
theorem rhombusGridGame_winningSets_decomposition (R C : ℕ) :
    (rhombusGridGame R C).winningSets =
      (rhombusDir1Game R C).winningSets ∪ (rhombusDir2Game R C).winningSets ∪
        (rhombusDir3Game R C).winningSets ∧
    Disjoint (rhombusDir1Game R C).winningSets (rhombusDir2Game R C).winningSets ∧
    Disjoint (rhombusDir1Game R C).winningSets (rhombusDir3Game R C).winningSets ∧
    Disjoint (rhombusDir2Game R C).winningSets (rhombusDir3Game R C).winningSets :=
  ⟨rfl, disjoint_rhombusDir1WinningSets_rhombusDir2WinningSets R C,
   disjoint_rhombusDir1WinningSets_rhombusDir3WinningSets R C,
   disjoint_rhombusDir2WinningSets_rhombusDir3WinningSets R C⟩

/-- Additivity of `terminalScore` across the three orientations on `rhombusGridGame R C`. -/
theorem rhombusGridGame_terminalScore_eq_sum (R C s : ℕ) (M : Finset (ℤ × ℤ)) :
    (rhombusGridGame R C).terminalScore s M =
      (rhombusDir1Game R C).terminalScore s M + (rhombusDir2Game R C).terminalScore s M +
      (rhombusDir3Game R C).terminalScore s M := by
  have h12 : Disjoint ((rhombusDir1Game R C).goodWinningSets s M)
      ((rhombusDir2Game R C).goodWinningSets s M) :=
    Finset.disjoint_filter_filter (disjoint_rhombusDir1WinningSets_rhombusDir2WinningSets R C)
  have h123 : Disjoint
      ((rhombusDir1Game R C).goodWinningSets s M ∪ (rhombusDir2Game R C).goodWinningSets s M)
      ((rhombusDir3Game R C).goodWinningSets s M) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter_filter (disjoint_rhombusDir1WinningSets_rhombusDir3WinningSets R C),
       Finset.disjoint_filter_filter (disjoint_rhombusDir2WinningSets_rhombusDir3WinningSets R C)⟩
  have hU : (rhombusGridGame R C).goodWinningSets s M =
      (rhombusDir1Game R C).goodWinningSets s M ∪ (rhombusDir2Game R C).goodWinningSets s M ∪
      (rhombusDir3Game R C).goodWinningSets s M := by
    ext e
    simp only [PositionalGame.mem_goodWinningSets, Finset.mem_union, rhombusGridGame,
      rhombusGridWinningSets, rhombusDir1Game, rhombusDir2Game, rhombusDir3Game]
    tauto
  simp only [PositionalGame.terminalScore_def, hU]
  rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-! ### 2. General Counting, Pairing, and Duality Combinators -/

/-- Worst-case good/bad counting bound on a $k$-uniform family `S`. -/
theorem sum_card_inter_le_of_uniform {V : Type*} [DecidableEq V]
    (S : Finset (Finset V)) (M : Finset V) {k s : ℕ}
    (hUnif : ∀ e ∈ S, e.card = k) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    ∑ e ∈ S, (e ∩ M).card ≤
      (s - 1) * S.card + (k + 1 - s) * (S.filter (fun e ↦ s ≤ (e ∩ M).card)).card := by
  have hSplit := (Finset.sum_filter_add_sum_filter_not S (fun e ↦ s ≤ (e ∩ M).card)
    (fun e ↦ (e ∩ M).card)).symm
  have hGood : ∑ e ∈ S.filter (fun e ↦ s ≤ (e ∩ M).card), (e ∩ M).card ≤
      k * (S.filter (fun e ↦ s ≤ (e ∩ M).card)).card := by
    calc _ ≤ ∑ _ ∈ S.filter (fun e ↦ s ≤ (e ∩ M).card), k := Finset.sum_le_sum fun e he ↦
            (Finset.card_le_card Finset.inter_subset_left).trans
              (hUnif e (Finset.mem_filter.mp he).1).le
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hBad : ∑ e ∈ S.filter (fun e ↦ ¬ s ≤ (e ∩ M).card), (e ∩ M).card ≤
      (s - 1) * (S.filter (fun e ↦ ¬ s ≤ (e ∩ M).card)).card := by
    calc _ ≤ ∑ _ ∈ S.filter (fun e ↦ ¬ s ≤ (e ∩ M).card), (s - 1) :=
            Finset.sum_le_sum fun e he ↦ by have := (Finset.mem_filter.mp he).2; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hPart := Finset.card_filter_add_card_filter_not (fun e ↦ s ≤ (e ∩ M).card) (s := S)
  have hsk1 : s ≤ k + 1 := by omega
  have hAlg : k * (S.filter (fun e ↦ s ≤ (e ∩ M).card)).card +
      (s - 1) * (S.filter (fun e ↦ ¬ s ≤ (e ∩ M).card)).card =
      (s - 1) * S.card + (k + 1 - s) * (S.filter (fun e ↦ s ≤ (e ∩ M).card)).card := by
    rw [← hPart]; zify [hs1, hsk1]; ring
  omega

/-- Disjoint pairs incidence lower bound across pairwise-disjoint sets `S`. -/
theorem card_pairs_le_sum_card_inter {V : Type*} [DecidableEq V]
    (S Q : Finset (Finset V)) (M : Finset V)
    (hQDisj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p q) (hQSub : ∀ p ∈ Q, p ⊆ S.biUnion id)
    (hSDisj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hHit : ∀ p ∈ Q, (p ∩ M).Nonempty) : Q.card ≤ ∑ e ∈ S, (e ∩ M).card := by
  have hSub : Q.biUnion (fun p ↦ p ∩ M) ⊆ S.biUnion (fun e ↦ e ∩ M) := fun v hv ↦ by
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv; rw [Finset.mem_inter] at hvp
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp (hQSub p hp hvp.1)
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_inter.mpr ⟨hve, hvp.2⟩⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_biUnion (fun p hp q hq hpq ↦
      (hQDisj p hp q hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left),
    Finset.card_biUnion (fun e₁ h1 e₂ h2 h12 ↦
      (hSDisj e₁ h1 e₂ h2 h12).mono Finset.inter_subset_left Finset.inter_subset_left)] at hCard
  have hLow : Q.card ≤ ∑ p ∈ Q, (p ∩ M).card := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hHit p hp)
  exact hLow.trans hCard

lemma mem_or_mem_of_inter_nonempty {V : Type*} [DecidableEq V] {M : Finset V} {u v : V}
    (h : (({u, v} : Finset V) ∩ M).Nonempty) : u ∈ M ∨ v ∈ M := by
  obtain ⟨_, hx⟩ := h; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx.1 with rfl | rfl <;> [exact Or.inl hx.2; exact Or.inr hx.2]

lemma two_le_card_inter_of_mem_ne {V : Type*} [DecidableEq V] {e M : Finset V} {u v : V}
    (huv : u ≠ v) (hue : u ∈ e) (hve : v ∈ e) (huM : u ∈ M) (hvM : v ∈ M) :
    2 ≤ (e ∩ M).card := by
  simpa [Finset.card_pair huv] using Finset.card_le_card
    (fun _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hue, huM⟩
      · exact Finset.mem_inter.mpr ⟨hve, hvM⟩ : ({u, v} : Finset V) ⊆ e ∩ M)

lemma three_le_card_inter_of_mem {V : Type*} [DecidableEq V] {e M : Finset V} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hue : u ∈ e) (hve : v ∈ e) (hwe : w ∈ e) (huM : u ∈ M) (hvM : v ∈ M) (hwM : w ∈ M) :
    3 ≤ (e ∩ M).card := by
  have hC : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  simpa [hC] using Finset.card_le_card
    (fun _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hue, huM⟩
      · exact Finset.mem_inter.mpr ⟨hve, hvM⟩
      · exact Finset.mem_inter.mpr ⟨hwe, hwM⟩ : ({u, v, w} : Finset V) ⊆ e ∩ M)

lemma pairwiseDisjoint_winningSets_of_boards {V : Type*} {ι : Type*}
    (I : Finset ι) (sub : ι → PositionalGame V) {k : ℕ} (hk : 1 ≤ k)
    (hUnif : ∀ i ∈ I, (sub i).IsUniform k)
    (hBoardDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).board)) :
    (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).winningSets) := by
  classical
  intro i hi j hj hij; rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
  obtain ⟨_, hv⟩ := Finset.card_pos.mp (by have := hUnif i hi e hei; omega : 0 < e.card)
  exact Finset.disjoint_left.mp (hBoardDisj hi hj hij)
    ((sub i).winningSets_subset_board e hei hv) ((sub j).winningSets_subset_board e hej hv)

/-- Duality upper bound with additive boundary error in any $4$-uniform game. -/
theorem mul_score_le_of_mul_le_pairingScore_add {V : Type*} [DecidableEq V]
    {G : PositionalGame V} {s s' L N K E : ℕ}
    (hUnif : G.IsUniform 4) (hs : s ≤ 5) (hss' : s' = 5 - s) (hKL : K + L = N)
    (hPair : L * G.numWinningSets ≤ N * G.pairingScore s' + E) :
    N * G.score s ≤ K * G.numWinningSets + E := by
  subst hss'
  have h1 : L * G.numWinningSets ≤ N * G.scoreBreakerFirst (5 - s) + E := hPair.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left N (G.pairingScore_le_scoreBreakerFirst (5 - s))) E)
  have h2 : N * G.score s + N * G.scoreBreakerFirst (5 - s) = N * G.numWinningSets := by
    rw [← Nat.mul_add, G.obs_one_exact_duality hUnif hs]
  have h3 : K * G.numWinningSets + L * G.numWinningSets = N * G.numWinningSets := by
    rw [← Nat.add_mul, hKL]
  omega

/-- Duality upper bound without boundary error in any $4$-uniform game. -/
theorem mul_score_le_of_mul_le_pairingScore {V : Type*} [DecidableEq V]
    {G : PositionalGame V} {s s' L N K : ℕ}
    (hUnif : G.IsUniform 4) (hs : s ≤ 5) (hss' : s' = 5 - s) (hKL : K + L = N)
    (hPair : L * G.numWinningSets ≤ N * G.pairingScore s') :
    N * G.score s ≤ K * G.numWinningSets := by
  simpa using mul_score_le_of_mul_le_pairingScore_add hUnif hs hss' hKL (E := 0) (by simpa)

/-- Construct a `Pairing B` from a fixed-point-free involution `f` on `S ⊆ B`. -/
@[expose] def pairingOfInvolution {V : Type*} [DecidableEq V] (B S : Finset V) (f : V → V)
    (hSB : S ⊆ B) (hClosed : ∀ v ∈ S, f v ∈ S) (hInv : ∀ v ∈ S, f (f v) = v)
    (hNe : ∀ v ∈ S, f v ≠ v) : Pairing B where
  pairs := S.image (fun v ↦ ({v, f v} : Finset V))
  subset_board p hp x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact hSB hv; exact hSB (hClosed v hv)]
  card_eq_two p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact Finset.card_pair (hNe v hv).symm
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hEq : ∀ w ∈ S, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} := by
      intro w hw z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> [rfl; rw [hInv w hw, Finset.pair_comm]]
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hzu hzv
    exact hpq ((hEq u hu z hzu).trans (hEq v hv z hzv).symm)

/-- Construct a `Pairing B` by restricting a global involution `f` to `B`. -/
@[expose] def pairingOfGlobalInvolution {V : Type*} [DecidableEq V] (B : Finset V) (f : V → V)
    (hInv : ∀ v ∈ B, f v ∈ B → f (f v) = v) (hNe : ∀ v ∈ B, f v ≠ v) : Pairing B :=
  pairingOfInvolution B (B.filter (fun v ↦ f v ∈ B)) f (Finset.filter_subset _ _)
    (fun v hv ↦ by
      obtain ⟨hvB, hfvB⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hfvB, by rw [hInv v hvB hfvB]; exact hvB⟩)
    (fun v hv ↦ hInv v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
    (fun v hv ↦ hNe v (Finset.mem_filter.mp hv).1)

lemma pair_mem_pairingOfGlobalInvolution {V : Type*} [DecidableEq V] (B : Finset V) (f : V → V)
    (hInv : ∀ v ∈ B, f v ∈ B → f (f v) = v) (hNe : ∀ v ∈ B, f v ≠ v) {v : V}
    (hv : v ∈ B) (hfv : f v ∈ B) :
    ({v, f v} : Finset V) ∈ (pairingOfGlobalInvolution B f hInv hNe).pairs :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hfv⟩)

lemma mem_or_inv_mem_of_isTransversal {V : Type*} [DecidableEq V] {B M : Finset V} {f : V → V}
    {hInv : ∀ v ∈ B, f v ∈ B → f (f v) = v} {hNe : ∀ v ∈ B, f v ≠ v}
    (hM : (pairingOfGlobalInvolution B f hInv hNe).IsTransversal M)
    {v : V} (hv : v ∈ B) (hfv : f v ∈ B) : v ∈ M ∨ f v ∈ M :=
  mem_or_mem_of_inter_nonempty (hM _ (pair_mem_pairingOfGlobalInvolution B f hInv hNe hv hfv))

/-- Translation embedding `(x, y) ↦ (x + dx, y + dy)` on $\mathbb{Z}^2$. -/
@[expose] def rhomShiftPt (dx dy : ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
  ⟨fun v ↦ (v.1 + dx, v.2 + dy), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [Prod.mk.injEq] at h; ext <;> omega⟩

/-- Translate a finite vertex set `e : Finset (ℤ × ℤ)` by `(dx, dy)`. -/
@[expose] def rhomShiftSet (dx dy : ℤ) (e : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  e.map (rhomShiftPt dx dy)

@[simp] lemma card_rhomShiftSet (dx dy : ℤ) (e : Finset (ℤ × ℤ)) :
    (rhomShiftSet dx dy e).card = e.card := Finset.card_map _

@[simp] lemma mem_rhomShiftSet {dx dy : ℤ} {e : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ rhomShiftSet dx dy e ↔ (v.1 - dx, v.2 - dy) ∈ e := by
  rw [rhomShiftSet, Finset.mem_map]; constructor
  · rintro ⟨⟨a, b⟩, hab, hEq⟩; rcases v with ⟨vx, vy⟩
    change (a + dx, b + dy) = (vx, vy) at hEq; rw [Prod.mk.injEq] at hEq
    rwa [show vx - dx = a by omega, show vy - dy = b by omega]
  · intro h; refine ⟨(v.1 - dx, v.2 - dy), h, ?_⟩
    rcases v with ⟨vx, vy⟩; change ((vx - dx) + dx, (vy - dy) + dy) = (vx, vy)
    exact Prod.ext (by omega) (by omega)

lemma deg_mul_card_pairs_le_sum_card_inter {V : Type*} [DecidableEq V]
    (S Q : Finset (Finset V)) (M : Finset V) (d : ℕ)
    (hQDisj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint p q)
    (hDeg : ∀ v ∈ Q.biUnion id, d ≤ (S.filter (v ∈ ·)).card)
    (hHit : ∀ p ∈ Q, (p ∩ M).Nonempty) : d * Q.card ≤ ∑ e ∈ S, (e ∩ M).card := by
  let M₀ := Q.biUnion (fun p ↦ p ∩ M)
  have hQLe : Q.card ≤ M₀.card := by
    rw [Finset.card_biUnion (fun p hp q hq hpq ↦
      (hQDisj p hp q hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hHit p hp)
  have hM0Sub : M₀ ⊆ M := fun v hv ↦ by
    obtain ⟨_, _, hvp⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hvp).2
  have hSwap : ∑ e ∈ S, (e ∩ M₀).card = ∑ v ∈ M₀, (S.filter (v ∈ ·)).card := by
    have h1 : ∀ e ∈ S, (e ∩ M₀).card = ∑ v ∈ M₀, if v ∈ e then 1 else 0 := fun e _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1
      ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hDegSum : d * M₀.card ≤ ∑ e ∈ S, (e ∩ M₀).card := by
    rw [hSwap, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
      exact hDeg v (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp hvp).1⟩)
  exact (Nat.mul_le_mul_left d hQLe).trans (hDegSum.trans (Finset.sum_le_sum fun e _ ↦
    Finset.card_le_card (Finset.inter_subset_inter_left hM0Sub)))

lemma one_le_card_inter_of_pair {V : Type*} [DecidableEq V] {B M : Finset V} {f : V → V}
    {hInv : ∀ v ∈ B, f v ∈ B → f (f v) = v} {hNe : ∀ v ∈ B, f v ≠ v}
    (hM : (pairingOfGlobalInvolution B f hInv hNe).IsTransversal M)
    {e : Finset V} (heB : e ⊆ B) {u : V} (hu : u ∈ e) (hfu : f u ∈ e) :
    1 ≤ (e ∩ M).card := by
  rcases mem_or_inv_mem_of_isTransversal hM (heB hu) (heB hfu) with huM | hfuM
  · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huM⟩⟩
  · exact Finset.card_pos.mpr ⟨f u, Finset.mem_inter.mpr ⟨hfu, hfuM⟩⟩

lemma three_good_of_corner_pairs {V : Type*} [DecidableEq V] {c₁ c₂ c₃ c₄ M : Finset V}
    {a b u₁ v₁ u₃ v₃ : V} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄) (ha3 : a ∈ c₃) (ha4 : a ∈ c₄)
    (hb1 : b ∈ c₁) (hb2 : b ∈ c₂) (hu1 : u₁ ∈ c₁) (hv1 : v₁ ∈ c₂) (hu3 : u₃ ∈ c₃)
    (hv3 : v₃ ∈ c₄) (hab : a ∈ M ∨ b ∈ M) (h1 : u₁ ∈ M ∨ v₁ ∈ M) (h3 : u₃ ∈ M ∨ v₃ ∈ M) :
    3 ≤ (({c₁, c₂, c₃, c₄} : Finset (Finset V)).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
  have hg : ∀ {x : V} {e : Finset V}, x ∈ e → x ∈ M → 1 ≤ (e ∩ M).card := fun hx hxM ↦
    Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨hx, hxM⟩⟩
  have hSub3 : ∀ {x y z : Finset V}, x ∈ ({c₁, c₂, c₃, c₄} : Finset _) →
      y ∈ ({c₁, c₂, c₃, c₄} : Finset _) → z ∈ ({c₁, c₂, c₃, c₄} : Finset _) →
      x ≠ y → x ≠ z → y ≠ z → 1 ≤ (x ∩ M).card → 1 ≤ (y ∩ M).card → 1 ≤ (z ∩ M).card →
      3 ≤ (({c₁, c₂, c₃, c₄} : Finset _).filter (fun e ↦ 1 ≤ (e ∩ M).card)).card := by
    intro x y z hx hy hz hxy hxz hyz gx gy gz
    rw [← show ({x, y, z} : Finset (Finset V)).card = 3 by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]]
    refine Finset.card_le_card fun e he ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at he; rw [Finset.mem_filter]
    rcases he with rfl | rfl | rfl <;> [exact ⟨hx, gx⟩; exact ⟨hy, gy⟩; exact ⟨hz, gz⟩]
  rcases hab with haM | hbM
  · rcases h1 with hu1M | hv1M
    · exact hSub3 (by simp) (by simp) (by simp) h13 h14 h34 (hg hu1 hu1M) (hg ha3 haM) (hg ha4 haM)
    · exact hSub3 (by simp) (by simp) (by simp) h23 h24 h34 (hg hv1 hv1M) (hg ha3 haM) (hg ha4 haM)
  · rcases h3 with hu3M | hv3M
    · exact hSub3 (by simp) (by simp) (by simp) h12 h13 h23 (hg hb1 hbM) (hg hb2 hbM) (hg hu3 hu3M)
    · exact hSub3 (by simp) (by simp) (by simp) h12 h14 h24 (hg hb1 hbM) (hg hb2 hbM) (hg hv3 hv3M)

lemma two_good_of_matched_pair {V : Type*} [DecidableEq V] {e₁ e₂ M : Finset V}
    {a₁ b₁ a₂ b₂ u v : V} (ha1 : a₁ ∈ e₁) (hb1 : b₁ ∈ e₁) (ha2 : a₂ ∈ e₂) (hb2 : b₂ ∈ e₂)
    (hu1 : u ∈ e₁) (hv2 : v ∈ e₂) (hua1 : u ≠ a₁) (hub1 : u ≠ b₁) (hva2 : v ≠ a₂)
    (hvb2 : v ≠ b₂) (h1 : a₁ ∈ M ∨ b₁ ∈ M) (h2 : a₂ ∈ M ∨ b₂ ∈ M) (huv : u ∈ M ∨ v ∈ M) :
    2 ≤ (e₁ ∩ M).card ∨ 2 ≤ (e₂ ∩ M).card := by
  rcases huv with huM | hvM
  · left; rcases h1 with hM | hM <;>
      [exact two_le_card_inter_of_mem_ne hua1.symm ha1 hu1 hM huM;
       exact two_le_card_inter_of_mem_ne hub1.symm hb1 hu1 hM huM]
  · right; rcases h2 with hM | hM <;>
      [exact two_le_card_inter_of_mem_ne hva2.symm ha2 hv2 hM hvM;
       exact two_le_card_inter_of_mem_ne hvb2.symm hb2 hv2 hM hvM]

/-! ### 3. Toroidal Rhombus Grid (`toroidalRhombusGridGame`) & Codegree Witness -/

lemma zmod_intCast_ne_zero {N : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hd : d.natAbs < N) :
    (d : ZMod N) ≠ 0 := by
  intro h
  have hdvd : (N : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d N).mp h
  have hLe : N ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp hdvd)
  omega

lemma zmod_add_int_ne {N : ℕ} {x : ZMod N} {a b : ℤ} (hab : a ≠ b)
    (hLt : (a - b).natAbs < N) : x + (a : ZMod N) ≠ x + (b : ZMod N) := by
  intro h
  have hDiff : (x + (a : ZMod N)) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
    push_cast; ring
  rw [h, sub_self] at hDiff
  exact zmod_intCast_ne_zero (sub_ne_zero.mpr hab) hLt hDiff.symm

/-- Toroidal Orientation 1 rhombus at `(x, y) : ZMod R × ZMod C`. -/
@[expose] def torusRhom1 (R C : ℕ) (x : ZMod R) (y : ZMod C) : Finset (ZMod R × ZMod C) :=
  {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Definitional unfolding of `torusRhom1`. -/
lemma torusRhom1_def (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    torusRhom1 R C x y = {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)} := rfl

@[simp]
lemma mem_torusRhom1 {R C : ℕ} {x : ZMod R} {y : ZMod C} {v : ZMod R × ZMod C} :
    v ∈ torusRhom1 R C x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1) := by
  simp [torusRhom1]

/-- Toroidal Orientation 2 rhombus at `(x, y) : ZMod R × ZMod C`. -/
@[expose] def torusRhom2 (R C : ℕ) (x : ZMod R) (y : ZMod C) : Finset (ZMod R × ZMod C) :=
  {(x, y), (x + 1, y), (x + 1, y + 1), (x + 2, y + 1)}

/-- Definitional unfolding of `torusRhom2`. -/
lemma torusRhom2_def (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    torusRhom2 R C x y = {(x, y), (x + 1, y), (x + 1, y + 1), (x + 2, y + 1)} := rfl

@[simp]
lemma mem_torusRhom2 {R C : ℕ} {x : ZMod R} {y : ZMod C} {v : ZMod R × ZMod C} :
    v ∈ torusRhom2 R C x y ↔
      v = (x, y) ∨ v = (x + 1, y) ∨ v = (x + 1, y + 1) ∨ v = (x + 2, y + 1) := by
  simp [torusRhom2]

/-- Toroidal Orientation 3 rhombus at `(x, y) : ZMod R × ZMod C`. -/
@[expose] def torusRhom3 (R C : ℕ) (x : ZMod R) (y : ZMod C) : Finset (ZMod R × ZMod C) :=
  {(x, y), (x, y + 1), (x + 1, y + 1), (x + 1, y + 2)}

/-- Definitional unfolding of `torusRhom3`. -/
lemma torusRhom3_def (R C : ℕ) (x : ZMod R) (y : ZMod C) :
    torusRhom3 R C x y = {(x, y), (x, y + 1), (x + 1, y + 1), (x + 1, y + 2)} := rfl

@[simp]
lemma mem_torusRhom3 {R C : ℕ} {x : ZMod R} {y : ZMod C} {v : ZMod R × ZMod C} :
    v ∈ torusRhom3 R C x y ↔
      v = (x, y) ∨ v = (x, y + 1) ∨ v = (x + 1, y + 1) ∨ v = (x + 1, y + 2) := by
  simp [torusRhom3]

/-- Project and translate an integer point `p : ℤ × ℤ` onto `ZMod R × ZMod C` anchored at
`(x, y)`. -/
@[expose] def torusShift (R C : ℕ) (x : ZMod R) (y : ZMod C) (p : ℤ × ℤ) : ZMod R × ZMod C :=
  (x + p.1, y + p.2)

private lemma torusShift_injOn_box {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    (x : ZMod R) (y : ZMod C) (S : Finset (ℤ × ℤ))
    (hBox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < 3 ∧ 0 ≤ p.2 ∧ p.2 < 3) :
    Set.InjOn (torusShift R C x y) (S : Set (ℤ × ℤ)) := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
  have hb1 := hBox (a₁, b₁) h1; have hb2 := hBox (a₂, b₂) h2
  rw [torusShift, torusShift, Prod.mk.injEq] at hEq
  have ha : a₁ = a₂ := by_contra fun hne ↦ zmod_add_int_ne hne (by omega) hEq.1
  have hb : b₁ = b₂ := by_contra fun hne ↦ zmod_add_int_ne hne (by omega) hEq.2
  rw [ha, hb]

lemma torusShift_rhom1 (R C : ℕ) (u : ZMod R) (v : ZMod C) (a b : ℤ) :
    (rhombusDir1 a b).image (torusShift R C u v) = torusRhom1 R C (u + a) (v + b) := by
  simp only [rhombusDir1, Finset.image_insert, Finset.image_singleton, torusRhom1, torusShift,
    Int.cast_add, Int.cast_one, add_assoc]

lemma torusShift_rhom2 (R C : ℕ) (u : ZMod R) (v : ZMod C) (a b : ℤ) :
    (rhombusDir2 a b).image (torusShift R C u v) = torusRhom2 R C (u + a) (v + b) := by
  simp only [rhombusDir2, Finset.image_insert, Finset.image_singleton, torusRhom2, torusShift,
    Int.cast_add, Int.cast_one, Int.cast_ofNat, add_assoc]

lemma torusShift_rhom3 (R C : ℕ) (u : ZMod R) (v : ZMod C) (a b : ℤ) :
    (rhombusDir3 a b).image (torusShift R C u v) = torusRhom3 R C (u + a) (v + b) := by
  simp only [rhombusDir3, Finset.image_insert, Finset.image_singleton, torusRhom3, torusShift,
    Int.cast_add, Int.cast_one, Int.cast_ofNat, add_assoc]

lemma card_torusRhom1 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) (x : ZMod R) (y : ZMod C) :
    (torusRhom1 R C x y).card = 4 := by
  rw [← show (rhombusDir1 0 0).image (torusShift R C x y) = torusRhom1 R C x y by
      simpa using torusShift_rhom1 R C x y 0 0,
    Finset.card_image_of_injOn (torusShift_injOn_box hR hC x y _ (by decide)), card_rhombusDir1]

lemma card_torusRhom2 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) (x : ZMod R) (y : ZMod C) :
    (torusRhom2 R C x y).card = 4 := by
  rw [← show (rhombusDir2 0 0).image (torusShift R C x y) = torusRhom2 R C x y by
      simpa using torusShift_rhom2 R C x y 0 0,
    Finset.card_image_of_injOn (torusShift_injOn_box hR hC x y _ (by decide)), card_rhombusDir2]

lemma card_torusRhom3 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) (x : ZMod R) (y : ZMod C) :
    (torusRhom3 R C x y).card = 4 := by
  rw [← show (rhombusDir3 0 0).image (torusShift R C x y) = torusRhom3 R C x y by
      simpa using torusShift_rhom3 R C x y 0 0,
    Finset.card_image_of_injOn (torusShift_injOn_box hR hC x y _ (by decide)), card_rhombusDir3]

private lemma zmod_pair_eq_pair_iff {N : ℕ} (hN : 3 ≤ N) (a b : ZMod N) :
    ({a, a + 1} : Finset (ZMod N)) = {b, b + 1} ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 : a ∈ ({b, b + 1} : Finset (ZMod N)) := h ▸ Finset.mem_insert_self a _
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (ZMod N)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl; · rfl
  exfalso; rcases h2 with h2 | h2
  · exact zmod_add_int_ne (N := N) (x := b) (a := 2) (b := 0) (by omega) (by omega)
      (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2]; ring)
  · exact zmod_add_int_ne (N := N) (x := b) (a := 2) (b := 1) (by omega) (by omega)
      (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2])

private lemma zmod_triple_card {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) :
    ({x, x + 1, x + 2} : Finset (ZMod N)).card = 3 := by
  have h12 : x ≠ x + 1 := by
    simpa using zmod_add_int_ne (N := N) (x := x) (a := 0) (b := 1) (by omega) (by omega)
  have h13 : x ≠ x + 2 := by
    simpa using zmod_add_int_ne (N := N) (x := x) (a := 0) (b := 2) (by omega) (by omega)
  have h23 : x + 1 ≠ x + 2 := by
    simpa using zmod_add_int_ne (N := N) (x := x) (a := 1) (b := 2) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private lemma zmod_pair_card {N : ℕ} (hN : 2 ≤ N) (x : ZMod N) :
    ({x, x + 1} : Finset (ZMod N)).card = 2 :=
  Finset.card_pair (by
    simpa using zmod_add_int_ne (N := N) (x := x) (a := 0) (b := 1) (by omega) (by omega))

lemma torusRhom1_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusRhom1 R C x₁ y₁ = torusRhom1 R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hf := congrArg (Finset.image Prod.fst) h
  have hs := congrArg (Finset.image Prod.snd) h
  have h1 : ∀ x y, (torusRhom1 R C x y).image Prod.fst = {x, x + 1} := fun _ _ ↦ by
    ext; simp [torusRhom1]
  have h2 : ∀ x y, (torusRhom1 R C x y).image Prod.snd = {y, y + 1} := fun _ _ ↦ by
    ext; simp [torusRhom1]
  rw [h1, h1, zmod_pair_eq_pair_iff hR] at hf; rw [h2, h2, zmod_pair_eq_pair_iff hC] at hs
  exact ⟨hf, hs⟩

lemma torusRhom2_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusRhom2 R C x₁ y₁ = torusRhom2 R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hs := congrArg (Finset.image Prod.snd) h
  have hSnd : ∀ x y, (torusRhom2 R C x y).image Prod.snd = {y, y + 1} := fun _ _ ↦ by
    ext; simp [torusRhom2]
  rw [hSnd, hSnd, zmod_pair_eq_pair_iff hC] at hs; subst hs
  have h1y : (1 : ZMod C) ≠ 0 := by
    simpa using zmod_intCast_ne_zero (N := C) (d := 1) (by omega) (by omega)
  have hSl : ∀ x : ZMod R, ((torusRhom2 R C x y₁).filter (·.2 = y₁)).image Prod.fst =
      {x, x + 1} := fun _ ↦ by ext; simp [torusRhom2, h1y]
  have hRow := congrArg (fun S : Finset (ZMod R × ZMod C) ↦ (S.filter (·.2 = y₁)).image Prod.fst) h
  rw [hSl, hSl, zmod_pair_eq_pair_iff hR] at hRow; exact ⟨hRow, rfl⟩

lemma torusRhom3_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusRhom3 R C x₁ y₁ = torusRhom3 R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hf := congrArg (Finset.image Prod.fst) h
  have hFst : ∀ x y, (torusRhom3 R C x y).image Prod.fst = {x, x + 1} := fun _ _ ↦ by
    ext; simp [torusRhom3]
  rw [hFst, hFst, zmod_pair_eq_pair_iff hR] at hf; subst hf
  have h1x : (1 : ZMod R) ≠ 0 := by
    simpa using zmod_intCast_ne_zero (N := R) (d := 1) (by omega) (by omega)
  have hSl : ∀ y : ZMod C, ((torusRhom3 R C x₁ y).filter (·.1 = x₁)).image Prod.snd =
      {y, y + 1} := fun _ ↦ by ext; simp [torusRhom3, h1x]
  have hCol := congrArg (fun S : Finset (ZMod R × ZMod C) ↦ (S.filter (·.1 = x₁)).image Prod.snd) h
  rw [hSl, hSl, zmod_pair_eq_pair_iff hC] at hCol; exact ⟨rfl, hCol⟩

lemma torusRhom1_ne_torusRhom2 {R C : ℕ} (hR : 3 ≤ R) (x₁ x₂ : ZMod R) (y₁ y₂ : ZMod C) :
    torusRhom1 R C x₁ y₁ ≠ torusRhom2 R C x₂ y₂ := by
  intro h; have hf := congrArg (fun S : Finset (ZMod R × ZMod C) ↦ (S.image Prod.fst).card) h
  have h1 : (torusRhom1 R C x₁ y₁).image Prod.fst = {x₁, x₁ + 1} := by ext; simp [torusRhom1]
  have h2 : (torusRhom2 R C x₂ y₂).image Prod.fst = {x₂, x₂ + 1, x₂ + 2} := by
    ext; simp [torusRhom2]
  rw [h1, h2, zmod_pair_card (by omega), zmod_triple_card hR] at hf; omega

lemma torusRhom1_ne_torusRhom3 {R C : ℕ} (hC : 3 ≤ C) (x₁ x₂ : ZMod R) (y₁ y₂ : ZMod C) :
    torusRhom1 R C x₁ y₁ ≠ torusRhom3 R C x₂ y₂ := by
  intro h; have hs := congrArg (fun S : Finset (ZMod R × ZMod C) ↦ (S.image Prod.snd).card) h
  have h1 : (torusRhom1 R C x₁ y₁).image Prod.snd = {y₁, y₁ + 1} := by ext; simp [torusRhom1]
  have h2 : (torusRhom3 R C x₂ y₂).image Prod.snd = {y₂, y₂ + 1, y₂ + 2} := by
    ext; simp [torusRhom3]
  rw [h1, h2, zmod_pair_card (by omega), zmod_triple_card hC] at hs; omega

lemma torusRhom2_ne_torusRhom3 {R C : ℕ} (hR : 3 ≤ R) (x₁ x₂ : ZMod R) (y₁ y₂ : ZMod C) :
    torusRhom2 R C x₁ y₁ ≠ torusRhom3 R C x₂ y₂ := by
  intro h; have hf := congrArg (fun S : Finset (ZMod R × ZMod C) ↦ (S.image Prod.fst).card) h
  have h1 : (torusRhom2 R C x₁ y₁).image Prod.fst = {x₁, x₁ + 1, x₁ + 2} := by
    ext; simp [torusRhom2]
  have h2 : (torusRhom3 R C x₂ y₂).image Prod.fst = {x₂, x₂ + 1} := by ext; simp [torusRhom3]
  rw [h1, h2, zmod_triple_card hR, zmod_pair_card (by omega)] at hf; omega

/-- Board vertices `(x, y)` on `ZMod R × ZMod C`. -/
@[expose] def torusGridBoard (R C : ℕ) : Finset (ZMod R × ZMod C) :=
  (Finset.range R ×ˢ Finset.range C).image (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))

private lemma torusCast_injOn (R C : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))
      (Finset.range R ×ˢ Finset.range C : Finset (ℕ × ℕ)) := by
  have inj1 : ∀ N a, a ∈ Finset.range N → ∀ b ∈ Finset.range N, (a : ZMod N) = b → a = b := by
    intro N a ha b hb h; rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
  rw [Finset.mem_coe, Finset.mem_product] at h1 h2; rw [Prod.mk.injEq] at hEq
  exact Prod.ext (inj1 R a₁ h1.1 a₂ h2.1 hEq.1) (inj1 C b₁ h1.2 b₂ h2.2 hEq.2)

lemma mem_torusGridBoard {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (v : ZMod R × ZMod C) :
    v ∈ torusGridBoard R C := by
  have : NeZero R := ⟨Nat.ne_of_gt hR⟩; have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  exact Finset.mem_image.mpr ⟨(v.1.val, v.2.val), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩,
    by ext <;> simp⟩

@[simp] lemma card_torusGridBoard (R C : ℕ) : (torusGridBoard R C).card = R * C := by
  rw [torusGridBoard, Finset.card_image_of_injOn (torusCast_injOn R C),
    Finset.card_product, Finset.card_range, Finset.card_range]

/-- Orientation 1 winning-set family on the toroidal $R \times C$ rhombus grid. -/
@[expose] def torusDir1WinningSets (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  (torusGridBoard R C).image (fun p ↦ torusRhom1 R C p.1 p.2)

/-- Orientation 2 winning-set family on the toroidal $R \times C$ rhombus grid. -/
@[expose] def torusDir2WinningSets (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  (torusGridBoard R C).image (fun p ↦ torusRhom2 R C p.1 p.2)

/-- Orientation 3 winning-set family on the toroidal $R \times C$ rhombus grid. -/
@[expose] def torusDir3WinningSets (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  (torusGridBoard R C).image (fun p ↦ torusRhom3 R C p.1 p.2)

/-- Complete family of $3 R C$ unit rhombi on the toroidal $R \times C$ rhombus grid. -/
@[expose] def torusWinningSets (R C : ℕ) : Finset (Finset (ZMod R × ZMod C)) :=
  torusDir1WinningSets R C ∪ torusDir2WinningSets R C ∪ torusDir3WinningSets R C

/-- The toroidal $R \times C$ rhombus grid game $\mathcal{G}_\lozenge^{\mathrm{tor}}(R, C)$ on
$\mathrm{ZMod}\ R \times \mathrm{ZMod}\ C$ ($k = 4$, $12$-regular, $3 R C$ winning rhombi). -/
@[expose] def toroidalRhombusGridGame (R C : ℕ) : PositionalGame (ZMod R × ZMod C) where
  board := torusGridBoard R C
  winningSets := torusWinningSets R C
  winningSets_subset_board := fun e he v _ ↦ by
    rcases eq_or_ne R 0 with rfl | hR
    · simp [torusWinningSets, torusDir1WinningSets, torusDir2WinningSets, torusDir3WinningSets,
        torusGridBoard] at he
    · rcases eq_or_ne C 0 with rfl | hC
      · simp [torusWinningSets, torusDir1WinningSets, torusDir2WinningSets, torusDir3WinningSets,
          torusGridBoard] at he
      · exact mem_torusGridBoard (Nat.pos_of_ne_zero hR) (Nat.pos_of_ne_zero hC) v

/-- Definitional unfolding of `(toroidalRhombusGridGame R C).board`. -/
lemma toroidalRhombusGridGame_board_def (R C : ℕ) :
    (toroidalRhombusGridGame R C).board = torusGridBoard R C := rfl

/-- Definitional unfolding of `(toroidalRhombusGridGame R C).winningSets`. -/
lemma toroidalRhombusGridGame_winningSets_def (R C : ℕ) :
    (toroidalRhombusGridGame R C).winningSets = torusWinningSets R C := rfl

lemma torusRhom1_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (x : ZMod R) (y : ZMod C) :
    torusRhom1 R C x y ∈ (toroidalRhombusGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(x, y), mem_torusGridBoard hR hC _, rfl⟩))

lemma torusRhom2_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (x : ZMod R) (y : ZMod C) :
    torusRhom2 R C x y ∈ (toroidalRhombusGridGame R C).winningSets :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(x, y), mem_torusGridBoard hR hC _, rfl⟩))

lemma torusRhom3_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (x : ZMod R) (y : ZMod C) :
    torusRhom3 R C x y ∈ (toroidalRhombusGridGame R C).winningSets :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), mem_torusGridBoard hR hC _, rfl⟩)

/-- `toroidalRhombusGridGame R C` is $4$-uniform for $R, C \ge 3$. -/
theorem toroidalRhombusGridGame_isUniform {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalRhombusGridGame R C).IsUniform 4 := by
  intro e he; change e ∈ torusWinningSets R C at he
  simp only [torusWinningSets, Finset.mem_union] at he
  rcases he with (he | he) | he <;> obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp he
  · exact card_torusRhom1 hR hC x y
  · exact card_torusRhom2 hR hC x y
  · exact card_torusRhom3 hR hC x y

private lemma torusDir_disj {R C : ℕ} (f g : ZMod R → ZMod C → Finset (ZMod R × ZMod C))
    (hNe : ∀ x₁ x₂ y₁ y₂, f x₁ y₁ ≠ g x₂ y₂) :
    Disjoint ((torusGridBoard R C).image (fun p ↦ f p.1 p.2))
      ((torusGridBoard R C).image (fun p ↦ g p.1 p.2)) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨_, _⟩, _, hEq⟩ := Finset.mem_image.mp h2; exact hNe _ _ _ _ hEq.symm

/-- `toroidalRhombusGridGame R C` has $3 R C$ winning rhombi for $R, C \ge 3$. -/
theorem toroidalRhombusGridGame_numWinningSets {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalRhombusGridGame R C).numWinningSets = 3 * (R * C) := by
  change (torusWinningSets R C).card = 3 * (R * C)
  have h1 : (torusDir1WinningSets R C).card = R * C := by
    rw [torusDir1WinningSets, Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using (torusRhom1_inj hR hC).mp h), card_torusGridBoard]
  have h2 : (torusDir2WinningSets R C).card = R * C := by
    rw [torusDir2WinningSets, Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using (torusRhom2_inj hR hC).mp h), card_torusGridBoard]
  have h3 : (torusDir3WinningSets R C).card = R * C := by
    rw [torusDir3WinningSets, Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using (torusRhom3_inj hR hC).mp h), card_torusGridBoard]
  have hD12 : Disjoint (torusDir1WinningSets R C) (torusDir2WinningSets R C) :=
    torusDir_disj (torusRhom1 R C) (torusRhom2 R C) (torusRhom1_ne_torusRhom2 hR)
  have hD13 : Disjoint (torusDir1WinningSets R C) (torusDir3WinningSets R C) :=
    torusDir_disj (torusRhom1 R C) (torusRhom3 R C) (torusRhom1_ne_torusRhom3 hC)
  have hD23 : Disjoint (torusDir2WinningSets R C) (torusDir3WinningSets R C) :=
    torusDir_disj (torusRhom2 R C) (torusRhom3 R C) (torusRhom2_ne_torusRhom3 hR)
  rw [torusWinningSets, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩),
    Finset.card_union_of_disjoint hD12, h1, h2, h3]; ring

/-- The canonical $12$-rhombus $6$-star incident to `(0, 0)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def baseIncidentRhombi : Finset (Finset (ℤ × ℤ)) :=
  {rhombusDir1 0 0, rhombusDir1 (-1) 0, rhombusDir1 0 (-1), rhombusDir1 (-1) (-1)} ∪
  {rhombusDir2 0 0, rhombusDir2 (-1) 0, rhombusDir2 (-1) (-1), rhombusDir2 (-2) (-1)} ∪
  {rhombusDir3 0 0, rhombusDir3 0 (-1), rhombusDir3 (-1) (-1), rhombusDir3 (-1) (-2)}

/-- Definitional unfolding of `baseIncidentRhombi`. -/
lemma baseIncidentRhombi_def :
    baseIncidentRhombi =
      {rhombusDir1 0 0, rhombusDir1 (-1) 0, rhombusDir1 0 (-1), rhombusDir1 (-1) (-1)} ∪
      {rhombusDir2 0 0, rhombusDir2 (-1) 0, rhombusDir2 (-1) (-1), rhombusDir2 (-2) (-1)} ∪
      {rhombusDir3 0 0, rhombusDir3 0 (-1), rhombusDir3 (-1) (-1), rhombusDir3 (-1) (-2)} := rfl

private def torusIncidentRhombi (R C : ℕ) (u : ZMod R) (v : ZMod C) :
    Finset (Finset (ZMod R × ZMod C)) :=
  baseIncidentRhombi.image (Finset.image (torusShift R C u v))

private lemma torusIncidentRhombi_eq_union (R C : ℕ) (u : ZMod R) (v : ZMod C) :
    torusIncidentRhombi R C u v =
      {torusRhom1 R C u v, torusRhom1 R C (u - 1) v,
       torusRhom1 R C u (v - 1), torusRhom1 R C (u - 1) (v - 1)} ∪
      {torusRhom2 R C u v, torusRhom2 R C (u - 1) v,
       torusRhom2 R C (u - 1) (v - 1), torusRhom2 R C (u - 2) (v - 1)} ∪
      {torusRhom3 R C u v, torusRhom3 R C u (v - 1),
       torusRhom3 R C (u - 1) (v - 1), torusRhom3 R C (u - 1) (v - 2)} := by
  simp only [torusIncidentRhombi, baseIncidentRhombi, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, torusShift_rhom1, torusShift_rhom2, torusShift_rhom3,
    Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat, add_zero, ← sub_eq_add_neg]

private lemma incWinningSets_toroidal_eq {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    (u : ZMod R) (v : ZMod C) :
    (toroidalRhombusGridGame R C).incWinningSets (u, v) = torusIncidentRhombi R C u v := by
  rw [torusIncidentRhombi_eq_union]; ext e; rw [PositionalGame.mem_incWinningSets]; constructor
  · rintro ⟨he, huv⟩; change e ∈ torusWinningSets R C at he
    simp only [torusWinningSets, Finset.mem_union] at he
    rcases he with (he | he) | he <;> obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp he
    · simp only [torusRhom1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
      · simp
      · rw [eq_sub_of_add_eq h1.symm]; simp
      · rw [eq_sub_of_add_eq h2.symm]; simp
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
    · simp only [torusRhom2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp
      · rw [eq_sub_of_add_eq h1.symm]; simp
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
    · simp only [torusRhom3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp
      · rw [eq_sub_of_add_eq h2.symm]; simp
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
      · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
  · intro he
    have hR0 : 0 < R := by omega
    have hC0 : 0 < C := by omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl)
    · exact ⟨torusRhom1_mem_winningSets hR0 hC0 _ _, by simp [torusRhom1]⟩
    · exact ⟨torusRhom1_mem_winningSets hR0 hC0 _ _, by simp [torusRhom1]⟩
    · exact ⟨torusRhom1_mem_winningSets hR0 hC0 _ _, by simp [torusRhom1]⟩
    · exact ⟨torusRhom1_mem_winningSets hR0 hC0 _ _, by simp [torusRhom1]⟩
    · exact ⟨torusRhom2_mem_winningSets hR0 hC0 _ _, by simp [torusRhom2]⟩
    · exact ⟨torusRhom2_mem_winningSets hR0 hC0 _ _, by simp [torusRhom2]⟩
    · exact ⟨torusRhom2_mem_winningSets hR0 hC0 _ _, by simp [torusRhom2]⟩
    · exact ⟨torusRhom2_mem_winningSets hR0 hC0 _ _,
        by simp [torusRhom2, show u - 2 + 2 = u by ring]⟩
    · exact ⟨torusRhom3_mem_winningSets hR0 hC0 _ _, by simp [torusRhom3]⟩
    · exact ⟨torusRhom3_mem_winningSets hR0 hC0 _ _, by simp [torusRhom3]⟩
    · exact ⟨torusRhom3_mem_winningSets hR0 hC0 _ _, by simp [torusRhom3]⟩
    · exact ⟨torusRhom3_mem_winningSets hR0 hC0 _ _,
        by simp [torusRhom3, show v - 2 + 2 = v by ring]⟩

/-- `toroidalRhombusGridGame R C` is $12$-regular for $R, C \ge 3$. -/
theorem toroidalRhombusGridGame_isRegular {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalRhombusGridGame R C).IsRegular 12 := by
  intro ⟨u, v⟩ _
  rw [PositionalGame.degree_def, incWinningSets_toroidal_eq hR hC u v, torusIncidentRhombi_eq_union]
  have hne : ∀ {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) {a b : ℤ},
      a ≠ b → (a - b).natAbs < 3 → x + (a : ZMod N) ≠ x + (b : ZMod N) :=
    fun {_} hN x {_ _} hab hLt ↦ zmod_add_int_ne hab (lt_of_lt_of_le hLt hN)
  have hux : u ≠ u - 1 := by
    simpa [sub_eq_add_neg] using hne hR u (a := 0) (b := -1) (by omega) (by omega)
  have hux2 : u - 1 ≠ u - 2 := by
    simpa [sub_eq_add_neg] using hne hR u (a := -1) (b := -2) (by omega) (by omega)
  have hux02 : u ≠ u - 2 := by
    simpa [sub_eq_add_neg] using hne hR u (a := 0) (b := -2) (by omega) (by omega)
  have hvy : v ≠ v - 1 := by
    simpa [sub_eq_add_neg] using hne hC v (a := 0) (b := -1) (by omega) (by omega)
  have hvy2 : v - 1 ≠ v - 2 := by
    simpa [sub_eq_add_neg] using hne hC v (a := -1) (b := -2) (by omega) (by omega)
  have hvy02 : v ≠ v - 2 := by
    simpa [sub_eq_add_neg] using hne hC v (a := 0) (b := -2) (by omega) (by omega)
  have hc1 : ({torusRhom1 R C u v, torusRhom1 R C (u - 1) v, torusRhom1 R C u (v - 1),
      torusRhom1 R C (u - 1) (v - 1)} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [torusRhom1_inj hR hC, hux, hux.symm, hvy]
  have hc2 : ({torusRhom2 R C u v, torusRhom2 R C (u - 1) v, torusRhom2 R C (u - 1) (v - 1),
      torusRhom2 R C (u - 2) (v - 1)} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [torusRhom2_inj hR hC, hux, hux2, hux02, hvy]
  have hc3 : ({torusRhom3 R C u v, torusRhom3 R C u (v - 1), torusRhom3 R C (u - 1) (v - 1),
      torusRhom3 R C (u - 1) (v - 2)} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [torusRhom3_inj hR hC, hux, hvy, hvy2, hvy02]
  have hd12 : Disjoint ({torusRhom1 R C u v, torusRhom1 R C (u - 1) v,
      torusRhom1 R C u (v - 1), torusRhom1 R C (u - 1) (v - 1)} : Finset _)
      {torusRhom2 R C u v, torusRhom2 R C (u - 1) v,
       torusRhom2 R C (u - 1) (v - 1), torusRhom2 R C (u - 2) (v - 1)} := by
    rw [Finset.disjoint_left]; intro _ ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with h | h | h | h <;>
      exact torusRhom1_ne_torusRhom2 hR _ _ _ _ h
  have hd13 : Disjoint ({torusRhom1 R C u v, torusRhom1 R C (u - 1) v,
      torusRhom1 R C u (v - 1), torusRhom1 R C (u - 1) (v - 1)} : Finset _)
      {torusRhom3 R C u v, torusRhom3 R C u (v - 1),
       torusRhom3 R C (u - 1) (v - 1), torusRhom3 R C (u - 1) (v - 2)} := by
    rw [Finset.disjoint_left]; intro _ ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with h | h | h | h <;>
      exact torusRhom1_ne_torusRhom3 hC _ _ _ _ h
  have hd23 : Disjoint ({torusRhom2 R C u v, torusRhom2 R C (u - 1) v,
      torusRhom2 R C (u - 1) (v - 1), torusRhom2 R C (u - 2) (v - 1)} : Finset _)
      {torusRhom3 R C u v, torusRhom3 R C u (v - 1),
       torusRhom3 R C (u - 1) (v - 1), torusRhom3 R C (u - 1) (v - 2)} := by
    rw [Finset.disjoint_left]; intro _ ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with h | h | h | h <;>
      exact torusRhom2_ne_torusRhom3 hR _ _ _ _ h
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]

private lemma baseIncidentRhombi_codegree_le_five :
    ∀ p ∈ baseIncidentRhombi.biUnion id,
      p = (0, 0) ∨ (baseIncidentRhombi.filter (p ∈ ·)).card ≤ 5 := by decide

lemma baseIncidentRhombi_zmod_inj {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C)
    {u : ZMod R} {v : ZMod C} {p q : ℤ × ℤ}
    (hp : p ∈ baseIncidentRhombi.biUnion id) (hq : q ∈ baseIncidentRhombi.biUnion id)
    (hEq : torusShift R C u v p = torusShift R C u v q) : p = q := by
  have hBound : ∀ z ∈ baseIncidentRhombi.biUnion id,
      -2 ≤ z.1 ∧ z.1 ≤ 2 ∧ -2 ≤ z.2 ∧ z.2 ≤ 2 ∧
      (z.1 = 2 → z.2 = 1) ∧ (z.1 = -2 → z.2 = -1) ∧
      (z.2 = 2 → z.1 = 1) ∧ (z.2 = -2 → z.1 = -1) := by decide
  have bp := hBound p hp; have bq := hBound q hq
  rw [torusShift, torusShift, Prod.mk.injEq] at hEq
  have hMod : ∀ {N : ℕ} (_ : 4 ≤ N) {x : ZMod N} {a b : ℤ},
      -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 →
      x + (a : ZMod N) = x + (b : ZMod N) → a = b ∨ (a - b).natAbs = 4 := by
    intro N hN x a b ha1 ha2 hb1 hb2 hx
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have hDiff : ((a - b : ℤ) : ZMod N) = 0 := by
        have h1 : (x + (a : ZMod N)) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
          push_cast; ring
        rw [hx, sub_self] at h1; exact h1.symm
      have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) N).mp hDiff
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)) (Int.natCast_dvd.mp hdvd)
      omega
  rcases hMod hR bp.1 bp.2.1 bq.1 bq.2.1 hEq.1 with hx | hx4 <;>
    rcases hMod hC bp.2.2.1 bp.2.2.2.1 bq.2.2.1 bq.2.2.2.1 hEq.2 with hy | hy4 <;>
    first | exact Prod.ext hx hy | (exfalso; omega)

private lemma torusIncidentRhombi_filter_eq {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C)
    (u : ZMod R) (v : ZMod C) {p₀ : ℤ × ℤ} (hp₀ : p₀ ∈ baseIncidentRhombi.biUnion id) :
    (torusIncidentRhombi R C u v).filter (fun e ↦ torusShift R C u v p₀ ∈ e) =
      (baseIncidentRhombi.filter (p₀ ∈ ·)).image (Finset.image (torusShift R C u v)) := by
  ext e; simp only [torusIncidentRhombi, Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, hMem⟩; obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hMem
    exact ⟨e₀, ⟨he₀, baseIncidentRhombi_zmod_inj hR hC
      (Finset.mem_biUnion.mpr ⟨e₀, he₀, hq⟩) hp₀ hEq ▸ hq⟩, rfl⟩
  · rintro ⟨e₀, ⟨he₀, hp₀e₀⟩, rfl⟩
    exact ⟨⟨e₀, he₀, rfl⟩, Finset.mem_image_of_mem _ hp₀e₀⟩

/-- **Errata Witness**: `(0, 0)` and `(1, 1)` have codegree `5` on
`toroidalRhombusGridGame R C` ($R, C \ge 4$). -/
theorem toroidalRhombusGridGame_codegree_origin_one_one {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C) :
    (toroidalRhombusGridGame R C).codegree (0, 0) (1, 1) = 5 := by
  rw [PositionalGame.codegree_def, PositionalGame.pairWinningSets_def]
  have hInc : (toroidalRhombusGridGame R C).winningSets.filter
      (fun e ↦ ((0 : ZMod R), (0 : ZMod C)) ∈ e ∧ (1, 1) ∈ e) =
      (torusIncidentRhombi R C 0 0).filter (fun e ↦ torusShift R C 0 0 (1, 1) ∈ e) := by
    rw [← incWinningSets_toroidal_eq (by omega) (by omega) 0 0, PositionalGame.incWinningSets_def]
    ext e; simp [torusShift, and_assoc]
  have h5 : (baseIncidentRhombi.filter ((1, 1) ∈ ·)).card = 5 := by decide
  rw [hInc, torusIncidentRhombi_filter_eq hR hC 0 0 (by decide), Finset.card_image_of_injOn, h5]
  intro e₁ he₁ e₂ he₂ hEq
  have he₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
  have he₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1
  ext p; constructor <;> intro hp
  · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hp)
    rwa [← baseIncidentRhombi_zmod_inj hR hC (Finset.mem_biUnion.mpr ⟨e₂, he₂', hq⟩)
      (Finset.mem_biUnion.mpr ⟨e₁, he₁', hp⟩) hqp]
  · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem _ hp)
    rwa [← baseIncidentRhombi_zmod_inj hR hC (Finset.mem_biUnion.mpr ⟨e₁, he₁', hq⟩)
      (Finset.mem_biUnion.mpr ⟨e₂, he₂', hp⟩) hqp]

/-- `HasMaxCodegree 2` fails on `toroidalRhombusGridGame R C` ($R, C \ge 4$). -/
theorem toroidalRhombusGridGame_not_hasMaxCodegree_two {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C) :
    ¬ (toroidalRhombusGridGame R C).HasMaxCodegree 2 := by
  intro h
  have hNe : ((0 : ZMod R), (0 : ZMod C)) ≠ (1, 1) := fun hEq ↦
    zmod_intCast_ne_zero (N := R) (d := 1) (by omega) (by omega)
      (by simpa using (Prod.mk.injEq _ _ _ _ ▸ hEq).1.symm)
  have hLe := h (0, 0) (mem_torusGridBoard (by omega) (by omega) _)
    (1, 1) (mem_torusGridBoard (by omega) (by omega) _) hNe
  rw [toroidalRhombusGridGame_codegree_origin_one_one hR hC] at hLe; omega

/-- Every pair of distinct vertices on `toroidalRhombusGridGame R C` ($R, C \ge 4$) lies in at
most `5` winning rhombi: `HasMaxCodegree 5`. -/
theorem toroidalRhombusGridGame_hasMaxCodegree_five {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C) :
    (toroidalRhombusGridGame R C).HasMaxCodegree 5 := by
  intro ⟨u, v⟩ _ ⟨u', v'⟩ _ hNe
  rw [PositionalGame.codegree_def, PositionalGame.pairWinningSets_def]
  have hInc : (toroidalRhombusGridGame R C).winningSets.filter
      (fun e ↦ (u, v) ∈ e ∧ (u', v') ∈ e) =
      (torusIncidentRhombi R C u v).filter (fun e ↦ (u', v') ∈ e) := by
    rw [← incWinningSets_toroidal_eq (by omega) (by omega) u v, PositionalGame.incWinningSets_def]
    ext e; simp [and_assoc]
  rw [hInc]
  by_cases hHit : ∃ p₀ ∈ baseIncidentRhombi.biUnion id, torusShift R C u v p₀ = (u', v')
  · obtain ⟨p₀, hp₀, hEqp⟩ := hHit
    have hp₀Ne : p₀ ≠ (0, 0) := fun h0 ↦ hNe (by rw [← hEqp, h0]; simp [torusShift])
    rw [← hEqp, torusIncidentRhombi_filter_eq hR hC u v hp₀]
    exact Finset.card_image_le.trans
      ((baseIncidentRhombi_codegree_le_five p₀ hp₀).resolve_left hp₀Ne)
  · have hEmp : (torusIncidentRhombi R C u v).filter (fun e ↦ (u', v') ∈ e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro e he; rw [Finset.mem_filter] at he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he.1
      obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp he.2
      exact hHit ⟨q, Finset.mem_biUnion.mpr ⟨e₀, he₀, hq⟩, hEq⟩
    rw [hEmp, Finset.card_empty]; omega

/-- Parity-flip involution `x ↦ x ± 1` on `ZMod N` when `2 ∣ N`. -/
@[expose] def zmodFlipEven {N : ℕ} (hEven : 2 ∣ N) (x : ZMod N) : ZMod N :=
  if ZMod.castHom hEven (ZMod 2) x = 0 then x + 1 else x - 1

lemma zmodFlipEven_invol {N : ℕ} (hEven : 2 ∣ N) (x : ZMod N) :
    zmodFlipEven hEven (zmodFlipEven hEven x) = x := by
  have hCases : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  by_cases h : ZMod.castHom hEven (ZMod 2) x = 0
  · have hVal : zmodFlipEven hEven x = x + 1 := by
      rw [zmodFlipEven, ite_eq_left_iff.mpr (fun hNe ↦ absurd h hNe)]
    have hNe : ZMod.castHom hEven (ZMod 2) (x + 1) ≠ 0 := by
      rw [map_add, h, map_one, zero_add]; decide
    rw [hVal, zmodFlipEven, ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq hNe)]; ring
  · have hVal : zmodFlipEven hEven x = x - 1 := by
      rw [zmodFlipEven, ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq h)]
    have h0 : ZMod.castHom hEven (ZMod 2) (x - 1) = 0 := by
      rw [map_sub, hCases _ h, map_one, sub_self]
    rw [hVal, zmodFlipEven, ite_eq_left_iff.mpr (fun hNe ↦ absurd h0 hNe)]; ring

lemma zmodFlipEven_ne {N : ℕ} (hN : 2 ≤ N) (hEven : 2 ∣ N) (x : ZMod N) :
    zmodFlipEven hEven x ≠ x := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    simpa using zmod_intCast_ne_zero (N := N) (d := 1) (by omega) (by omega)
  rw [zmodFlipEven]; split_ifs <;> intro h
  · exact h1 (by have h' := congrArg (· - x) h; simpa using h')
  · exact h1 (by have h' := congrArg (x - ·) h; simpa using h')

private lemma zmodCastHom_two_mul {A : ℕ} (h : 2 ∣ A) (x : ZMod A) :
    ZMod.castHom h (ZMod 2) (2 * x) = 0 := by
  rw [map_mul, map_ofNat]; simp [show (2 : ZMod 2) = 0 from rfl]

lemma zmodFlipEven_two_mul {N : ℕ} (hEven : 2 ∣ N) (m : ZMod N) :
    zmodFlipEven hEven (2 * m) = 2 * m + 1 := by
  rw [zmodFlipEven, ite_eq_left_iff.mpr (fun hNe ↦ absurd (zmodCastHom_two_mul hEven m) hNe)]

lemma zmodFlipEven_two_mul_add_one {N : ℕ} (hEven : 2 ∣ N) (m : ZMod N) :
    zmodFlipEven hEven (2 * m + 1) = 2 * m := by
  have h1 : ZMod.castHom hEven (ZMod 2) (2 * m + 1) ≠ 0 := by
    rw [map_add, zmodCastHom_two_mul, map_one, zero_add]; decide
  rw [zmodFlipEven, ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq h1)]; ring

end Papers.arxiv_2603_05007
