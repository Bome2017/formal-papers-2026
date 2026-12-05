module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.TypeBModifications

/-!
# Admissible Square Coverings and Shortest Monochromatic Interval Length

This module formalizes Subsection 4.5 (`sec:overlaps`) definitions and $\ell_{\min}$ foundations
under standard Lean axioms: neighbouring and overlap predicates for `SquareArea` intervals, the
four admissible overlap types, admissible square coverings (`IsAdmissibleCovering`), list
replacement (`replaceAt3`), the shortest monochromatic interval length `lmin`, and exact `lmin`
formulas after type-$\mathrm{a}$ and type-$\mathrm{b}$ modifications.

## Main declarations

- `Papers.«arxiv-2610.28376».AreNeighbouring`, `Papers.«arxiv-2610.28376».OverlapFree`,
  `Papers.«arxiv-2610.28376».Overlaps`: ordering and overlap predicates on `SquareArea`.
- `Papers.«arxiv-2610.28376».IsBlAOverlap`, `Papers.«arxiv-2610.28376».IsABrOverlap`,
  `Papers.«arxiv-2610.28376».IsBlBlOverlap`, `Papers.«arxiv-2610.28376».IsBrBrOverlap`,
  `Papers.«arxiv-2610.28376».AdmissibleOverlap`, `Papers.«arxiv-2610.28376».AdmissiblePair`:
  the four admissible overlap configurations and admissible adjacent pairs.
- `Papers.«arxiv-2610.28376».IsAdmissibleCovering`, `Papers.«arxiv-2610.28376».replaceAt3`:
  admissible square coverings and list replacement at index `j`.
- `Papers.«arxiv-2610.28376».monoIntervalLen`, `Papers.«arxiv-2610.28376».lmin`:
  shortest monochromatic interval length (`eq:lmin`) and exact `lmin` formulas after modifications.
- `Papers.«arxiv-2610.28376».IsTypeAWit.validWit_of_lt_lmin`,
  `Papers.«arxiv-2610.28376».lmin_typeAMod`, `Papers.«arxiv-2610.28376».lmin_typeBlMod`,
  `Papers.«arxiv-2610.28376».lmin_typeBrMod`: witness-extension and exact `lmin` update lemmas.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.5 (`sec:overlaps`,
  lines 1124–1176, `eq:lmin`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Neighbourhood, overlap, and admissible square-covering definitions -/

/-- Two square areas $I_1 = [x_1, y_1]$ and $I_2 = [x_2, y_2]$ are *neighbouring* if
$x_1 < x_2 \le y_1 < y_2$. -/
def AreNeighbouring (I₁ I₂ : SquareArea) : Prop :=
  I₁.x < I₂.x ∧ I₂.x ≤ I₁.y ∧ I₁.y < I₂.y

theorem areNeighbouring_def (I₁ I₂ : SquareArea) :
    AreNeighbouring I₁ I₂ ↔ I₁.x < I₂.x ∧ I₂.x ≤ I₁.y ∧ I₁.y < I₂.y := Iff.rfl

/-- Two neighbouring square areas $I_1 = [x_1, y_1]$ and $I_2 = [x_2, y_2]$ are *overlap-free*
if $x_1 < x_2 = y_1 < y_2$. -/
def OverlapFree (I₁ I₂ : SquareArea) : Prop :=
  I₁.x < I₂.x ∧ I₂.x = I₁.y ∧ I₁.y < I₂.y

theorem overlapFree_def (I₁ I₂ : SquareArea) :
    OverlapFree I₁ I₂ ↔ I₁.x < I₂.x ∧ I₂.x = I₁.y ∧ I₁.y < I₂.y := Iff.rfl

/-- Two neighbouring square areas $I_1 = [x_1, y_1]$ and $I_2 = [x_2, y_2]$ *overlap* if
$x_1 < x_2 < y_1 < y_2$. -/
def Overlaps (I₁ I₂ : SquareArea) : Prop :=
  I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y

theorem overlaps_def (I₁ I₂ : SquareArea) :
    Overlaps I₁ I₂ ↔ I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y := Iff.rfl

/-- A $\mathrm{b}^{\mathrm{left}}$–$\mathrm{a}$ overlap: $I_1$ has type
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$, $I_2$ has type $\mathrm{a}_{Z,Y,X}$, and
$x_1 < y_1 - r_1 = x_2 < y_1 < y_2$. -/
def IsBlAOverlap (I₁ I₂ : SquareArea) : Prop :=
  ∃ r₁ : ℝ, I₁.kind = .typeBl r₁ ∧ I₂.kind = .typeA ∧
    I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
    I₁.x < I₁.y - r₁ ∧ I₁.y - r₁ = I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y

theorem isBlAOverlap_def (I₁ I₂ : SquareArea) :
    IsBlAOverlap I₁ I₂ ↔
      ∃ r₁ : ℝ, I₁.kind = .typeBl r₁ ∧ I₂.kind = .typeA ∧
        I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
        I₁.x < I₁.y - r₁ ∧ I₁.y - r₁ = I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y := Iff.rfl

/-- An $\mathrm{a}$–$\mathrm{b}^{\mathrm{right}}$ overlap: $I_1$ has type $\mathrm{a}_{X,Y,Z}$,
$I_2$ has type $\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$, and $x_1 < x_2 < y_1 = x_2 + r_2 < y_2$. -/
def IsABrOverlap (I₁ I₂ : SquareArea) : Prop :=
  ∃ r₂ : ℝ, I₁.kind = .typeA ∧ I₂.kind = .typeBr r₂ ∧
    I₂.cX = I₁.cX ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cZ ∧
    I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y = I₂.x + r₂ ∧ I₂.x + r₂ < I₂.y

theorem isABrOverlap_def (I₁ I₂ : SquareArea) :
    IsABrOverlap I₁ I₂ ↔
      ∃ r₂ : ℝ, I₁.kind = .typeA ∧ I₂.kind = .typeBr r₂ ∧
        I₂.cX = I₁.cX ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cZ ∧
        I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y = I₂.x + r₂ ∧ I₂.x + r₂ < I₂.y := Iff.rfl

/-- A $\mathrm{b}^{\mathrm{left}}$–$\mathrm{b}^{\mathrm{left}}$ overlap: $I_1$ has type
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$, $I_2$ has type $\mathrm{b}^{\mathrm{left}}_{Z,Y,X}$,
and $x_1 < y_1 - r_1 = x_2 < y_1 < y_2$. -/
def IsBlBlOverlap (I₁ I₂ : SquareArea) : Prop :=
  ∃ r₁ r₂ : ℝ, I₁.kind = .typeBl r₁ ∧ I₂.kind = .typeBl r₂ ∧
    I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
    I₁.x < I₁.y - r₁ ∧ I₁.y - r₁ = I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y

theorem isBlBlOverlap_def (I₁ I₂ : SquareArea) :
    IsBlBlOverlap I₁ I₂ ↔
      ∃ r₁ r₂ : ℝ, I₁.kind = .typeBl r₁ ∧ I₂.kind = .typeBl r₂ ∧
        I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
        I₁.x < I₁.y - r₁ ∧ I₁.y - r₁ = I₂.x ∧ I₂.x < I₁.y ∧ I₁.y < I₂.y := Iff.rfl

/-- A $\mathrm{b}^{\mathrm{right}}$–$\mathrm{b}^{\mathrm{right}}$ overlap: $I_1$ has type
$\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$, $I_2$ has type $\mathrm{b}^{\mathrm{right}}_{Z,Y,X}$,
and $x_1 < x_2 < y_1 = x_2 + r_2 < y_2$. -/
def IsBrBrOverlap (I₁ I₂ : SquareArea) : Prop :=
  ∃ r₁ r₂ : ℝ, I₁.kind = .typeBr r₁ ∧ I₂.kind = .typeBr r₂ ∧
    I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
    I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y = I₂.x + r₂ ∧ I₂.x + r₂ < I₂.y

theorem isBrBrOverlap_def (I₁ I₂ : SquareArea) :
    IsBrBrOverlap I₁ I₂ ↔
      ∃ r₁ r₂ : ℝ, I₁.kind = .typeBr r₁ ∧ I₂.kind = .typeBr r₂ ∧
        I₂.cX = I₁.cZ ∧ I₂.cY = I₁.cY ∧ I₂.cZ = I₁.cX ∧
        I₁.x < I₂.x ∧ I₂.x < I₁.y ∧ I₁.y = I₂.x + r₂ ∧ I₂.x + r₂ < I₂.y := Iff.rfl

/-- Two square areas have an *admissible overlap* if they are in one of the four admissible
overlap configurations. -/
def AdmissibleOverlap (I₁ I₂ : SquareArea) : Prop :=
  IsBlAOverlap I₁ I₂ ∨ IsABrOverlap I₁ I₂ ∨ IsBlBlOverlap I₁ I₂ ∨ IsBrBrOverlap I₁ I₂

theorem admissibleOverlap_def (I₁ I₂ : SquareArea) :
    AdmissibleOverlap I₁ I₂ ↔
      IsBlAOverlap I₁ I₂ ∨ IsABrOverlap I₁ I₂ ∨ IsBlBlOverlap I₁ I₂ ∨ IsBrBrOverlap I₁ I₂ := Iff.rfl

/-- An adjacent pair $(I_1, I_2)$ in a square covering is admissible if $I_1, I_2$ are either
overlap-free or have an admissible overlap. -/
def AdmissiblePair (I₁ I₂ : SquareArea) : Prop :=
  OverlapFree I₁ I₂ ∨ AdmissibleOverlap I₁ I₂

theorem admissiblePair_def (I₁ I₂ : SquareArea) :
    AdmissiblePair I₁ I₂ ↔ OverlapFree I₁ I₂ ∨ AdmissibleOverlap I₁ I₂ := Iff.rfl

theorem OverlapFree.areNeighbouring {I₁ I₂ : SquareArea} (h : OverlapFree I₁ I₂) :
    AreNeighbouring I₁ I₂ := ⟨h.1, h.2.1.le, h.2.2⟩

theorem Overlaps.areNeighbouring {I₁ I₂ : SquareArea} (h : Overlaps I₁ I₂) :
    AreNeighbouring I₁ I₂ := ⟨h.1, h.2.1.le, h.2.2⟩

theorem OverlapFree.not_overlaps {I₁ I₂ : SquareArea} (h : OverlapFree I₁ I₂) :
    ¬ Overlaps I₁ I₂ := fun ho ↦ by linarith [h.2.1, ho.2.1]

theorem Overlaps.not_overlapFree {I₁ I₂ : SquareArea} (h : Overlaps I₁ I₂) :
    ¬ OverlapFree I₁ I₂ := fun hf ↦ by linarith [h.2.1, hf.2.1]

theorem IsBlAOverlap.overlaps {I₁ I₂ : SquareArea} (h : IsBlAOverlap I₁ I₂) : Overlaps I₁ I₂ := by
  rcases h with ⟨_, -, -, -, -, -, h1, h2, h3, h4⟩; exact ⟨by linarith, h3, h4⟩

theorem IsABrOverlap.overlaps {I₁ I₂ : SquareArea} (h : IsABrOverlap I₁ I₂) : Overlaps I₁ I₂ := by
  rcases h with ⟨_, -, -, -, -, -, h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith⟩

theorem IsBlBlOverlap.overlaps {I₁ I₂ : SquareArea} (h : IsBlBlOverlap I₁ I₂) : Overlaps I₁ I₂ := by
  rcases h with ⟨_, _, -, -, -, -, -, h1, h2, h3, h4⟩; exact ⟨by linarith, h3, h4⟩

theorem IsBrBrOverlap.overlaps {I₁ I₂ : SquareArea} (h : IsBrBrOverlap I₁ I₂) : Overlaps I₁ I₂ := by
  rcases h with ⟨_, _, -, -, -, -, -, h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith⟩

theorem AdmissibleOverlap.overlaps {I₁ I₂ : SquareArea} (h : AdmissibleOverlap I₁ I₂) :
    Overlaps I₁ I₂ := by
  rcases h with h | h | h | h <;> exact h.overlaps

theorem AdmissibleOverlap.areNeighbouring {I₁ I₂ : SquareArea} (h : AdmissibleOverlap I₁ I₂) :
    AreNeighbouring I₁ I₂ := h.overlaps.areNeighbouring

theorem AdmissiblePair.areNeighbouring {I₁ I₂ : SquareArea} (h : AdmissiblePair I₁ I₂) :
    AreNeighbouring I₁ I₂ := by
  rcases h with h | h <;> exact h.areNeighbouring

theorem AdmissiblePair.admissibleOverlap_of_overlaps {I₁ I₂ : SquareArea}
    (hp : AdmissiblePair I₁ I₂) (ho : Overlaps I₁ I₂) : AdmissibleOverlap I₁ I₂ := by
  rcases hp with hf | ha
  · exact absurd ho hf.not_overlaps
  · exact ha

theorem IsBlAOverlap.isTypeBl_left {I₁ I₂ : SquareArea} (h : IsBlAOverlap I₁ I₂) :
    I₁.kind.isTypeBl := by
  rcases h with ⟨r₁, hk1, -⟩; rw [hk1]; exact SquareAreaKind.isTypeBl_typeBl r₁

theorem IsBlAOverlap.kind_right {I₁ I₂ : SquareArea} (h : IsBlAOverlap I₁ I₂) :
    I₂.kind = .typeA := by rcases h with ⟨_, _, hk2, -⟩; exact hk2

theorem IsABrOverlap.kind_left {I₁ I₂ : SquareArea} (h : IsABrOverlap I₁ I₂) :
    I₁.kind = .typeA := by rcases h with ⟨_, hk1, -⟩; exact hk1

theorem IsABrOverlap.isTypeBr_right {I₁ I₂ : SquareArea} (h : IsABrOverlap I₁ I₂) :
    I₂.kind.isTypeBr := by
  rcases h with ⟨r₂, _, hk2, -⟩; rw [hk2]; exact SquareAreaKind.isTypeBr_typeBr r₂

theorem IsBlBlOverlap.isTypeBl_left {I₁ I₂ : SquareArea} (h : IsBlBlOverlap I₁ I₂) :
    I₁.kind.isTypeBl := by
  rcases h with ⟨r₁, _, hk1, -⟩; rw [hk1]; exact SquareAreaKind.isTypeBl_typeBl r₁

theorem IsBlBlOverlap.isTypeBl_right {I₁ I₂ : SquareArea} (h : IsBlBlOverlap I₁ I₂) :
    I₂.kind.isTypeBl := by
  rcases h with ⟨_, r₂, _, hk2, -⟩; rw [hk2]; exact SquareAreaKind.isTypeBl_typeBl r₂

theorem IsBrBrOverlap.isTypeBr_left {I₁ I₂ : SquareArea} (h : IsBrBrOverlap I₁ I₂) :
    I₁.kind.isTypeBr := by
  rcases h with ⟨r₁, _, hk1, -⟩; rw [hk1]; exact SquareAreaKind.isTypeBr_typeBr r₁

theorem IsBrBrOverlap.isTypeBr_right {I₁ I₂ : SquareArea} (h : IsBrBrOverlap I₁ I₂) :
    I₂.kind.isTypeBr := by
  rcases h with ⟨_, r₂, _, hk2, -⟩; rw [hk2]; exact SquareAreaKind.isTypeBr_typeBr r₂

/-- An *admissible square covering* for $g$ is a list $S = [I_0, \dots, I_{n+1}]$ of valid square
areas such that $I_0$ and $I_{n+1}$ have type $\mathrm{a}$, consecutive pairs are admissible,
every $\mathrm{b}^{\mathrm{left}}$ overlaps its right neighbour, and every
$\mathrm{b}^{\mathrm{right}}$ overlaps its left neighbour. -/
def IsAdmissibleCovering (g : ℝ → Colour) (S : List SquareArea) : Prop :=
  ∃ hlen : 2 ≤ S.length,
    (∀ I ∈ S, I.Valid g) ∧
    (S[0]'(by omega)).kind = .typeA ∧
    (S[S.length - 1]'(by omega)).kind = .typeA ∧
    (∀ i (hi : i + 1 < S.length), AdmissiblePair (S[i]'(by omega)) (S[i + 1]'hi)) ∧
    (∀ i (hi : i < S.length), (S[i]'hi).kind.isTypeBl →
      ∃ h1 : i + 1 < S.length, Overlaps (S[i]'hi) (S[i + 1]'h1)) ∧
    (∀ i (hi : i < S.length), (S[i]'hi).kind.isTypeBr →
      ∃ h0 : 0 < i, Overlaps (S[i - 1]'(by omega)) (S[i]'hi))

theorem isAdmissibleCovering_def (g : ℝ → Colour) (S : List SquareArea) :
    IsAdmissibleCovering g S ↔
      ∃ hlen : 2 ≤ S.length,
        (∀ I ∈ S, I.Valid g) ∧
        (S[0]'(by omega)).kind = .typeA ∧
        (S[S.length - 1]'(by omega)).kind = .typeA ∧
        (∀ i (hi : i + 1 < S.length), AdmissiblePair (S[i]'(by omega)) (S[i + 1]'hi)) ∧
        (∀ i (hi : i < S.length), (S[i]'hi).kind.isTypeBl →
          ∃ h1 : i + 1 < S.length, Overlaps (S[i]'hi) (S[i + 1]'h1)) ∧
        (∀ i (hi : i < S.length), (S[i]'hi).kind.isTypeBr →
          ∃ h0 : 0 < i, Overlaps (S[i - 1]'(by omega)) (S[i]'hi)) := by
  rfl

namespace IsAdmissibleCovering

theorem length_ge {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S) :
    2 ≤ S.length :=
  h.1

theorem valid {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    {I : SquareArea} (hI : I ∈ S) : I.Valid g :=
  h.2.1 I hI

theorem valid_getElem {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    (i : ℕ) (hi : i < S.length) : (S[i]'hi).Valid g :=
  h.valid (List.getElem_mem hi)

theorem head_kind {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S) :
    (S[0]'(by have := h.length_ge; omega)).kind = .typeA :=
  h.2.2.1

theorem last_kind {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S) :
    (S[S.length - 1]'(by have := h.length_ge; omega)).kind = .typeA :=
  h.2.2.2.1

theorem pair {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    (i : ℕ) (hi : i + 1 < S.length) :
    AdmissiblePair (S[i]'(by omega)) (S[i + 1]'hi) :=
  h.2.2.2.2.1 i hi

theorem bl_overlaps {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    {i : ℕ} (hi : i < S.length) (hbl : (S[i]'hi).kind.isTypeBl) :
    ∃ h1 : i + 1 < S.length, Overlaps (S[i]'hi) (S[i + 1]'h1) :=
  h.2.2.2.2.2.1 i hi hbl

theorem br_overlaps {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    {i : ℕ} (hi : i < S.length) (hbr : (S[i]'hi).kind.isTypeBr) :
    ∃ h0 : 0 < i, Overlaps (S[i - 1]'(by omega)) (S[i]'hi) :=
  h.2.2.2.2.2.2 i hi hbr

theorem x_mono {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    {i k : ℕ} (hik : i ≤ k) (hk : k < S.length) :
    (S[i]'(by omega)).x ≤ (S[k]'hk).x := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h.pair m hk).areNeighbouring.1.le

theorem y_mono {g : ℝ → Colour} {S : List SquareArea} (h : IsAdmissibleCovering g S)
    {i k : ℕ} (hik : i ≤ k) (hk : k < S.length) :
    (S[i]'(by omega)).y ≤ (S[k]'hk).y := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h.pair m hk).areNeighbouring.2.2.le

end IsAdmissibleCovering

/-- Replace the entry at index `j` of a list `S` of square areas with three new square areas
`J1`, `J2`, `J3`. -/
def replaceAt3 (S : List SquareArea) (j : ℕ) (J1 J2 J3 : SquareArea) : List SquareArea :=
  S.take j ++ [J1, J2, J3] ++ S.drop (j + 1)

theorem replaceAt3_def (S : List SquareArea) (j : ℕ) (J1 J2 J3 : SquareArea) :
    replaceAt3 S j J1 J2 J3 = S.take j ++ [J1, J2, J3] ++ S.drop (j + 1) := by
  rfl

@[simp]
theorem replaceAt3_length {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3).length = S.length + 2 := by
  rw [replaceAt3_def]
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

theorem replaceAt3_getElem_lt {S : List SquareArea} {j i : ℕ} (hi : i < j)
    (hj : j < S.length) (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[i]'(by rw [replaceAt3_length hj]; omega) = S[i]'(by omega) := by
  have htake : (S.take j).length = j := by simp; omega
  have h1 : i < (S.take j ++ [J1, J2, J3]).length := by simp; omega
  simp only [replaceAt3_def]
  rw [List.getElem_append_left h1, List.getElem_append_left (by omega), List.getElem_take]

theorem replaceAt3_getElem_eq {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[j]'(by rw [replaceAt3_length hj]; omega) = J1 := by
  have htake : (S.take j).length = j := by simp; omega
  have h1 : j < (S.take j ++ [J1, J2, J3]).length := by simp; omega
  simp only [replaceAt3_def]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [htake]

theorem replaceAt3_getElem_succ {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[j + 1]'(by rw [replaceAt3_length hj]; omega) = J2 := by
  have htake : (S.take j).length = j := by simp; omega
  have h1 : j + 1 < (S.take j ++ [J1, J2, J3]).length := by simp; omega
  simp only [replaceAt3_def]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [htake]

theorem replaceAt3_getElem_add_two {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[j + 2]'(by rw [replaceAt3_length hj]; omega) = J3 := by
  have htake : (S.take j).length = j := by simp; omega
  have h1 : j + 2 < (S.take j ++ [J1, J2, J3]).length := by simp; omega
  simp only [replaceAt3_def]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [htake]

theorem replaceAt3_getElem_ge {S : List SquareArea} {j i : ℕ} (hj : j < S.length)
    (hi : j + 3 ≤ i) (hi_len : i < S.length + 2) (J1 J2 J3 : SquareArea) :
    (replaceAt3 S j J1 J2 J3)[i]'(by rw [replaceAt3_length hj]; exact hi_len) =
      S[i - 2]'(by omega) := by
  have hlen : (S.take j ++ [J1, J2, J3]).length = j + 3 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  simp only [replaceAt3_def]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

theorem mem_replaceAt3_iff {S : List SquareArea} {j : ℕ} (hj : j < S.length)
    {J1 J2 J3 I : SquareArea} :
    I ∈ replaceAt3 S j J1 J2 J3 ↔
      I = J1 ∨ I = J2 ∨ I = J3 ∨ ∃ k, ∃ (hk : k < S.length), k ≠ j ∧ S[k]'hk = I := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi_len, rfl⟩
    rw [replaceAt3_length hj] at hi_len
    by_cases hlt : i < j
    · refine Or.inr (Or.inr (Or.inr ⟨i, by omega, by omega, ?_⟩))
      exact (replaceAt3_getElem_lt hlt hj J1 J2 J3).symm
    · by_cases heq0 : i = j
      · subst heq0; exact Or.inl (replaceAt3_getElem_eq hj J1 J2 J3)
      · by_cases heq1 : i = j + 1
        · subst heq1; exact Or.inr (Or.inl (replaceAt3_getElem_succ hj J1 J2 J3))
        · by_cases heq2 : i = j + 2
          · subst heq2; exact Or.inr (Or.inr (Or.inl (replaceAt3_getElem_add_two hj J1 J2 J3)))
          · refine Or.inr (Or.inr (Or.inr ⟨i - 2, by omega, by omega, ?_⟩))
            exact (replaceAt3_getElem_ge hj (by omega) hi_len J1 J2 J3).symm
  · rintro (rfl | rfl | rfl | ⟨k, hk, hne, rfl⟩)
    · exact ⟨j, by rw [replaceAt3_length hj]; omega, replaceAt3_getElem_eq hj _ _ _⟩
    · exact ⟨j + 1, by rw [replaceAt3_length hj]; omega, replaceAt3_getElem_succ hj _ _ _⟩
    · exact ⟨j + 2, by rw [replaceAt3_length hj]; omega, replaceAt3_getElem_add_two hj _ _ _⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨k, by rw [replaceAt3_length hj]; omega, replaceAt3_getElem_lt hlt hj _ _ _⟩
      · exact ⟨k + 2, by rw [replaceAt3_length hj]; omega,
          replaceAt3_getElem_ge hj (by omega) (by omega) _ _ _⟩

/-! ### Shortest monochromatic interval length `lmin` (`eq:lmin`) -/

/-- Supremum of Lebesgue measures of intervals (`OrdConnected` sets) containing `x` on which
`g` is constantly `g x`. -/
noncomputable def monoIntervalLen (g : ℝ → Colour) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : OrdConnected I) (_ : x ∈ I) (_ : ∀ t ∈ I, g t = g x), volume I

theorem monoIntervalLen_def (g : ℝ → Colour) (x : ℝ) :
    monoIntervalLen g x =
      ⨆ (I : Set ℝ) (_ : OrdConnected I) (_ : x ∈ I) (_ : ∀ t ∈ I, g t = g x), volume I := by
  rfl

/-- Length $\ell_{\min}(g)$ of the shortest monochromatic interval of a colouring $g$
(`eq:lmin`). -/
noncomputable def lmin (g : ℝ → Colour) : ℝ≥0∞ :=
  ⨅ x : ℝ, monoIntervalLen g x

theorem lmin_def (g : ℝ → Colour) : lmin g = ⨅ x : ℝ, monoIntervalLen g x := by
  rfl

theorem le_monoIntervalLen {g : ℝ → Colour} {x : ℝ} {I : Set ℝ} {L : ℝ≥0∞}
    (hI : OrdConnected I) (hx : x ∈ I) (hcol : ∀ t ∈ I, g t = g x) (hL : L ≤ volume I) :
    L ≤ monoIntervalLen g x := by
  rw [monoIntervalLen_def]
  exact le_trans hL (le_iSup_of_le I (le_iSup_of_le hI (le_iSup_of_le hx
    (le_iSup_of_le hcol le_rfl))))

theorem lmin_le_monoIntervalLen (g : ℝ → Colour) (x : ℝ) : lmin g ≤ monoIntervalLen g x :=
  iInf_le _ x

theorem le_lmin_of_cover {g : ℝ → Colour} {L : ℝ≥0∞}
    (h : ∀ x : ℝ, ∃ I : Set ℝ, OrdConnected I ∧ x ∈ I ∧ (∀ t ∈ I, g t = g x) ∧ L ≤ volume I) :
    L ≤ lmin g := by
  rw [lmin_def]
  refine le_iInf fun x ↦ ?_
  obtain ⟨I, hI, hx, hcol, hL⟩ := h x
  exact le_monoIntervalLen hI hx hcol hL

theorem lmin_le_of_maximal_Ico {g : ℝ → Colour} {a b : ℝ} {c : Colour}
    (hab : a < b) (hIco : ∀ t ∈ Ico a b, g t = c)
    (hmax : ∃ η > 0, (∀ t ∈ Ico (a - η) a, g t ≠ c) ∧ (∀ t ∈ Ico b (b + η), g t ≠ c)) :
    lmin g ≤ ENNReal.ofReal (b - a) := by
  obtain ⟨η, hη_pos, hleft, hright⟩ := hmax
  refine (lmin_le_monoIntervalLen g a).trans ?_
  rw [monoIntervalLen_def]
  refine iSup_le fun I ↦ iSup_le fun hI ↦ iSup_le fun ha ↦ iSup_le fun hcol ↦ ?_
  have hga : g a = c := hIco a ⟨le_rfl, hab⟩
  have hsub : I ⊆ Ico a b := by
    intro s hs
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      let t := max s (a - η / 2)
      have hts : s ≤ t := le_max_left _ _
      have hta : t ≤ a := max_le hlt.le (by linarith)
      have ht_mem : t ∈ I := hI.out hs ha ⟨hts, hta⟩
      have ht_ico : t ∈ Ico (a - η) a := ⟨by linarith [le_max_right s (a - η / 2)],
        max_lt hlt (by linarith)⟩
      exact hleft t ht_ico ((hcol t ht_mem).trans hga)
    · by_contra hle
      push Not at hle
      have hb_mem : b ∈ I := hI.out ha hs ⟨hab.le, hle⟩
      exact hright b ⟨le_rfl, by linarith⟩ ((hcol b hb_mem).trans hga)
  exact (measure_mono hsub).trans_eq Real.volume_Ico

theorem IsTypeAWit.lmin_le_length {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) : lmin g ≤ ENNReal.ofReal (y - x) := by
  have hperm := hA.isColourPerm
  rw [isColourPerm_iff] at hperm
  refine lmin_le_of_maximal_Ico hA.lt (fun t ht ↦ hA.eq_Y ht) ⟨ε, hA.eps_pos, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [hA.eq_X ht]; exact hperm.1
  · rw [hA.eq_Z ht]; exact hperm.2.1.symm

theorem IsTypeBlWit.lmin_le_r {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) : lmin g ≤ ENNReal.ofReal r := by
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  let η := min ε ((y - r) - (x + r))
  have hη : 0 < η := lt_min hB.eps_pos (sub_pos.mpr hB.u_lt_v)
  have hsub : lmin g ≤ ENNReal.ofReal ((x + r) - x) := by
    refine lmin_le_of_maximal_Ico (by linarith [hB.r_pos]) (fun t ht ↦ hB.eq_Y_left ht)
      ⟨η, hη, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hB.eq_X ⟨by linarith [ht.1, min_le_left ε ((y - r) - (x + r))], ht.2⟩]
      exact hperm.1
    · rw [hB.eq_Z ⟨ht.1, by linarith [ht.2, min_le_right ε ((y - r) - (x + r))]⟩]
      exact hperm.2.1.symm
  simpa using hsub

theorem IsTypeBlWit.lmin_le_inner {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) : lmin g ≤ ENNReal.ofReal ((y - r) - (x + r)) := by
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  refine lmin_le_of_maximal_Ico hB.u_lt_v (fun t ht ↦ hB.eq_Z ht)
    ⟨r, hB.r_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hB.eq_Y_left ⟨by linarith [ht.1], ht.2⟩]; exact hperm.2.1
  · rw [hB.eq_Y_right ⟨ht.1, by linarith [ht.2, hB.eps_pos]⟩]; exact hperm.2.1

theorem IsTypeBrWit.lmin_le_r {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) : lmin g ≤ ENNReal.ofReal r := by
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  let η := min ε ((y - r) - (x + r))
  have hη : 0 < η := lt_min hB.eps_pos (sub_pos.mpr hB.u_lt_v)
  have hsub : lmin g ≤ ENNReal.ofReal (y - (y - r)) := by
    refine lmin_le_of_maximal_Ico (by linarith [hB.r_pos]) (fun t ht ↦ hB.eq_Y_right ht)
      ⟨η, hη, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hB.eq_Z ⟨by linarith [ht.1, min_le_right ε ((y - r) - (x + r))], ht.2⟩]
      exact hperm.2.1.symm
    · rw [hB.eq_X ⟨ht.1, by linarith [ht.2, min_le_left ε ((y - r) - (x + r))]⟩]
      exact hperm.1
  simpa using hsub

theorem IsTypeBrWit.lmin_le_inner {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) : lmin g ≤ ENNReal.ofReal ((y - r) - (x + r)) := by
  have hperm := hB.isColourPerm
  rw [isColourPerm_iff] at hperm
  refine lmin_le_of_maximal_Ico hB.u_lt_v (fun t ht ↦ hB.eq_Z ht)
    ⟨r, hB.r_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hB.eq_Y_left ⟨by linarith [ht.1, hB.eps_pos], ht.2⟩]; exact hperm.2.1
  · rw [hB.eq_Y_right ⟨ht.1, by linarith [ht.2]⟩]; exact hperm.2.1

theorem IsTypeAWit.validWit_of_lt_lmin {g : ℝ → Colour} {x y ε₀ μ : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε₀ X Y Z) (hμ_pos : 0 < μ) (hμ_lt : ENNReal.ofReal μ < lmin g) :
    IsTypeAWit g x y μ X Y Z := by
  have hperm := hA.isColourPerm
  rw [isColourPerm_iff] at hperm
  rw [isTypeAWit_def]
  refine ⟨hA.isColourPerm, hA.lt, hμ_pos, fun t ht ↦ ?_, fun t ht ↦ hA.eq_Y ht, fun t ht ↦ ?_⟩
  · let x' := x - min ε₀ μ / 2
    have hx'_eq : x' = x - min ε₀ μ / 2 := rfl
    have hx' : x' ∈ Ico (x - ε₀) x :=
      ⟨by linarith [min_le_left ε₀ μ, hA.eps_pos, hμ_pos],
        by linarith [lt_min hA.eps_pos hμ_pos]⟩
    have hgx' : g x' = X := hA.eq_X hx'
    have hmono : ENNReal.ofReal μ < monoIntervalLen g x' :=
      hμ_lt.trans_le (lmin_le_monoIntervalLen g x')
    rw [monoIntervalLen_def] at hmono
    obtain ⟨I, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hI, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hx'I, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hcol, hvol⟩ := lt_iSup_iff.mp hmono
    have hlt_x : ∀ s ∈ I, s < x := by
      intro s hs
      by_contra hle
      push Not at hle
      have hxI : x ∈ I := hI.out hx'I hs ⟨hx'.2.le, hle⟩
      exact hperm.1 (((hcol x hxI).trans hgx').symm.trans (hA.eq_Y ⟨le_rfl, hA.lt⟩))
    have hex_left : ∃ s ∈ I, s < x - μ := by
      by_contra hnot
      push Not at hnot
      have hsub : I ⊆ Ico (x - μ) x := fun s hs ↦ ⟨hnot s hs, hlt_x s hs⟩
      have hle := (measure_mono hsub).trans_eq Real.volume_Ico
      rw [show x - (x - μ) = μ by ring] at hle
      exact not_lt_of_ge hle hvol
    obtain ⟨s, hsI, hs_lt⟩ := hex_left
    rcases lt_or_ge t x' with htx' | hx't
    · have htI : t ∈ I := hI.out hsI hx'I ⟨by linarith [ht.1], htx'.le⟩
      exact (hcol t htI).trans hgx'
    · exact hA.eq_X ⟨hx'.1.trans hx't, ht.2⟩
  · have hgy : g y = Z := hA.eq_Z ⟨le_rfl, by linarith [hA.eps_pos]⟩
    have hmono : ENNReal.ofReal μ < monoIntervalLen g y :=
      hμ_lt.trans_le (lmin_le_monoIntervalLen g y)
    rw [monoIntervalLen_def] at hmono
    obtain ⟨I, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hI, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hyI, hmono⟩ := lt_iSup_iff.mp hmono
    obtain ⟨hcol, hvol⟩ := lt_iSup_iff.mp hmono
    have hge_y : ∀ s ∈ I, y ≤ s := by
      intro s hs
      by_contra hlt
      push Not at hlt
      rcases le_or_gt x s with hxs | hsx
      · exact hperm.2.1 (((hA.eq_Y ⟨hxs, hlt⟩).symm.trans (hcol s hs)).trans hgy)
      · have hxI : x ∈ I := hI.out hs hyI ⟨hsx.le, hA.lt.le⟩
        exact hperm.2.1 (((hA.eq_Y ⟨le_rfl, hA.lt⟩).symm.trans (hcol x hxI)).trans hgy)
    have hex_right : ∃ s ∈ I, y + μ ≤ s := by
      by_contra hnot
      push Not at hnot
      have hsub : I ⊆ Ico y (y + μ) := fun s hs ↦ ⟨hge_y s hs, hnot s hs⟩
      have hle := (measure_mono hsub).trans_eq Real.volume_Ico
      rw [show y + μ - y = μ by ring] at hle
      exact not_lt_of_ge hle hvol
    obtain ⟨s, hsI, hs_ge⟩ := hex_right
    have htI : t ∈ I := hI.out hyI hsI ⟨ht.1, by linarith [ht.2]⟩
    exact (hcol t htI).trans hgy

private lemma le_monoIntervalLen_of_Iio {g g' : ℝ → Colour} {x₀ x₁ cut L : ℝ}
    (hx₀ : x₀ < x₁) (hx₁ : x₁ < cut) (hL_pos : 0 < L) (hL_le : L ≤ cut - x₁)
    (hL_lmin : ENNReal.ofReal L ≤ lmin g) (hcongr : ∀ t < cut, g' t = g t) :
    ENNReal.ofReal L ≤ monoIntervalLen g' x₀ := by
  by_contra hlt
  push Not at hlt
  let b := (monoIntervalLen g' x₀).toReal
  let μ := (b + L) / 2
  have hμ_eq : μ = (b + L) / 2 := rfl
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_lt_L : b < L := by
    have h1 : ENNReal.ofReal b < ENNReal.ofReal L := by
      rwa [ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
    exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp h1
  have hμ_pos : 0 < μ := by linarith
  have hμ_lt_L : μ < L := by linarith
  have hlt_μ : monoIntervalLen g' x₀ < ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
    exact (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mpr (by linarith)
  have hmono_g : ENNReal.ofReal μ < monoIntervalLen g x₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hμ_lt_L).trans_le
      (hL_lmin.trans (lmin_le_monoIntervalLen g x₀))
  rw [monoIntervalLen_def] at hmono_g
  obtain ⟨I, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hI, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hx₀I, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hcol, hvol⟩ := lt_iSup_iff.mp hmono_g
  let I' := I ∩ Iio cut
  have hI' : OrdConnected I' := hI.inter ordConnected_Iio
  have hx₀' : x₀ ∈ I' := ⟨hx₀I, hx₀.trans hx₁⟩
  have hcol' : ∀ t ∈ I', g' t = g' x₀ := fun t ⟨htI, ht_cut⟩ ↦ by
    rw [hcongr t ht_cut, hcongr x₀ (hx₀.trans hx₁), hcol t htI]
  have hvol' : ENNReal.ofReal μ ≤ volume I' := by
    by_cases hsub : I ⊆ Iio cut
    · have heq : I' = I := inter_eq_left.mpr hsub; rw [heq]; exact hvol.le
    · rw [not_subset] at hsub
      obtain ⟨s, hsI, hs_not⟩ := hsub
      have hIco : Ico x₁ cut ⊆ I' := fun t ht ↦
        ⟨hI.out hx₀I hsI ⟨hx₀.le.trans ht.1, ht.2.le.trans (not_lt.mp hs_not)⟩, ht.2⟩
      refine (ENNReal.ofReal_le_ofReal (hμ_lt_L.le.trans hL_le)).trans ?_
      rw [← Real.volume_Ico]; exact measure_mono hIco
  exact not_lt_of_ge (le_monoIntervalLen hI' hx₀' hcol' hvol') hlt_μ

private lemma le_monoIntervalLen_of_Ici {g g' : ℝ → Colour} {x₀ x₂ cut L : ℝ}
    (hcut : cut < x₂) (hx₂ : x₂ ≤ x₀) (hL_pos : 0 < L) (hL_le : L ≤ x₂ - cut)
    (hL_lmin : ENNReal.ofReal L ≤ lmin g) (hcongr : ∀ t ≥ cut, g' t = g t) :
    ENNReal.ofReal L ≤ monoIntervalLen g' x₀ := by
  by_contra hlt
  push Not at hlt
  let b := (monoIntervalLen g' x₀).toReal
  let μ := (b + L) / 2
  have hμ_eq : μ = (b + L) / 2 := rfl
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_lt_L : b < L := by
    have h1 : ENNReal.ofReal b < ENNReal.ofReal L := by
      rwa [ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
    exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp h1
  have hμ_pos : 0 < μ := by linarith
  have hμ_lt_L : μ < L := by linarith
  have hlt_μ : monoIntervalLen g' x₀ < ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
    exact (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mpr (by linarith)
  have hmono_g : ENNReal.ofReal μ < monoIntervalLen g x₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hμ_lt_L).trans_le
      (hL_lmin.trans (lmin_le_monoIntervalLen g x₀))
  rw [monoIntervalLen_def] at hmono_g
  obtain ⟨I, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hI, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hx₀I, hmono_g⟩ := lt_iSup_iff.mp hmono_g
  obtain ⟨hcol, hvol⟩ := lt_iSup_iff.mp hmono_g
  let I' := I ∩ Ici cut
  have hI' : OrdConnected I' := hI.inter ordConnected_Ici
  have hx₀' : x₀ ∈ I' := ⟨hx₀I, hcut.le.trans hx₂⟩
  have hcol' : ∀ t ∈ I', g' t = g' x₀ := fun t ⟨htI, ht_cut⟩ ↦ by
    rw [hcongr t ht_cut, hcongr x₀ (hcut.le.trans hx₂), hcol t htI]
  have hvol' : ENNReal.ofReal μ ≤ volume I' := by
    by_cases hsub : I ⊆ Ici cut
    · have heq : I' = I := inter_eq_left.mpr hsub; rw [heq]; exact hvol.le
    · rw [not_subset] at hsub
      obtain ⟨s, hsI, hs_not⟩ := hsub
      have hIco : Ico cut x₂ ⊆ I' := fun t ht ↦
        ⟨hI.out hsI hx₀I ⟨(not_le.mp hs_not).le.trans ht.1, ht.2.le.trans hx₂⟩, ht.1⟩
      refine (ENNReal.ofReal_le_ofReal (hμ_lt_L.le.trans hL_le)).trans ?_
      rw [← Real.volume_Ico]; exact measure_mono hIco
  exact not_lt_of_ge (le_monoIntervalLen hI' hx₀' hcol' hvol') hlt_μ

theorem lmin_typeAMod {g : ℝ → Colour} {x y ε δ : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) (hδ_pos : 0 < δ)
    (hδ_lmin : ENNReal.ofReal (9 * δ / 4) ≤ lmin g) :
    lmin (typeAMod g x y X Z δ) = ENNReal.ofReal (δ / 4) := by
  let g' := typeAMod g x y X Z δ
  let p := x + (y - x) / 3
  have hp : p = x + (y - x) / 3 := rfl
  have hperm := hA.isColourPerm
  rw [isColourPerm_iff] at hperm
  have hlen : 9 * δ / 4 ≤ y - x :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hA.lt.le)).mp (hδ_lmin.trans hA.lmin_le_length)
  have hδ4_lmin : ENNReal.ofReal (δ / 4) ≤ lmin g :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hδ_lmin
  apply le_antisymm
  · have hsub : lmin g' ≤ ENNReal.ofReal ((p + δ / 4) - p) := by
      refine lmin_le_of_maximal_Ico (by linarith) (fun t ht ↦ typeAMod_eq_Z ht)
        ⟨δ / 4, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [g']; rw [typeAMod_eq_X_left ⟨by linarith [ht.1, hp], ht.2⟩]; exact hperm.2.2
      · dsimp only [g']; rw [typeAMod_eq_X_right ⟨ht.1, by linarith [ht.2, hp]⟩]; exact hperm.2.2
    simpa [g'] using hsub
  · rw [lmin_def]
    refine le_iInf fun x₀ ↦ ?_
    by_cases h1 : x₀ < x
    · exact le_monoIntervalLen_of_Iio (x₁ := x) (cut := p - δ / 2) h1 (by linarith [hp])
        (by linarith) (by linarith [hp]) hδ4_lmin fun t ht ↦
          typeAMod_eq_self_of_lt (by linarith [ht, hp])
    · push Not at h1
      by_cases h2 : x₀ < p - δ / 2
      · refine le_monoIntervalLen ordConnected_Ico ⟨h1, h2⟩ (fun t ht ↦ ?_) ?_
        · rw [typeAMod_eq_self_of_lt (by linarith [ht.2, hp]),
            typeAMod_eq_self_of_lt (by linarith [h2, hp]),
            hA.eq_Y ⟨ht.1, by linarith [ht.2, hp]⟩, hA.eq_Y ⟨h1, by linarith [h2, hp]⟩]
        · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith [hp])
      · push Not at h2
        by_cases h3 : x₀ < p
        · refine le_monoIntervalLen ordConnected_Ico ⟨h2, h3⟩
            (fun t ht ↦ by rw [typeAMod_eq_X_left ht, typeAMod_eq_X_left ⟨h2, h3⟩])
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith))
        · push Not at h3
          by_cases h4 : x₀ < p + δ / 4
          · refine le_monoIntervalLen ordConnected_Ico ⟨h3, h4⟩
              (fun t ht ↦ by rw [typeAMod_eq_Z ht, typeAMod_eq_Z ⟨h3, h4⟩])
              (by rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith))
          · push Not at h4
            by_cases h5 : x₀ < p + δ / 2
            · refine le_monoIntervalLen ordConnected_Ico ⟨h4, h5⟩
                (fun t ht ↦ by rw [typeAMod_eq_X_right ht, typeAMod_eq_X_right ⟨h4, h5⟩])
                (by rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith))
            · push Not at h5
              by_cases h6 : x₀ < y
              · refine le_monoIntervalLen ordConnected_Ico ⟨h5, h6⟩ (fun t ht ↦ ?_) ?_
                · rw [typeAMod_eq_self_of_le (by linarith [ht.1, hp]),
                    typeAMod_eq_self_of_le (by linarith [h5, hp]),
                    hA.eq_Y ⟨by linarith [ht.1, hp], ht.2⟩, hA.eq_Y ⟨by linarith [h5, hp], h6⟩]
                · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith [hp])
              · push Not at h6
                exact le_monoIntervalLen_of_Ici (x₂ := y) (cut := p + δ / 2) (by linarith [hp])
                  h6 (by linarith) (by linarith [hp]) hδ4_lmin fun t ht ↦
                    typeAMod_eq_self_of_le (by linarith [ht, hp])

private lemma lmin_singleFlip_eq {g g' : ℝ → Colour} {u v p δ : ℝ} {X Z : Colour}
    (hXZ : X ≠ Z) (hδ_pos : 0 < δ) (hL_le : δ ≤ (p - δ / 2) - u)
    (hR_le : δ ≤ v - (p + δ / 2)) (hδ_lmin : ENNReal.ofReal δ ≤ lmin g)
    (hZ : ∀ t ∈ Ico u v, g t = Z) (hX : ∀ t ∈ Ico (p - δ / 2) (p + δ / 2), g' t = X)
    (h_lt : ∀ t < p - δ / 2, g' t = g t) (h_ge : ∀ t ≥ p + δ / 2, g' t = g t) :
    lmin g' = ENNReal.ofReal δ := by
  apply le_antisymm
  · have hsub : lmin g' ≤ ENNReal.ofReal ((p + δ / 2) - (p - δ / 2)) := by
      refine lmin_le_of_maximal_Ico (by linarith) hX ⟨δ, hδ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rw [h_lt t ht.2, hZ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hXZ.symm
      · rw [h_ge t ht.1, hZ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hXZ.symm
    simpa using hsub
  · rw [lmin_def]
    refine le_iInf fun x₀ ↦ ?_
    by_cases h1 : x₀ < u
    · exact le_monoIntervalLen_of_Iio (x₁ := u) (cut := p - δ / 2) h1 (by linarith) hδ_pos
        hL_le hδ_lmin h_lt
    · push Not at h1
      by_cases h2 : x₀ < p - δ / 2
      · refine le_monoIntervalLen ordConnected_Ico ⟨h1, h2⟩ (fun t ht ↦ ?_) ?_
        · rw [h_lt t ht.2, h_lt x₀ h2, hZ t ⟨ht.1, by linarith [ht.2]⟩,
            hZ x₀ ⟨h1, by linarith [h2]⟩]
        · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal hL_le
      · push Not at h2
        by_cases h3 : x₀ < p + δ / 2
        · refine le_monoIntervalLen ordConnected_Ico ⟨h2, h3⟩
            (fun t ht ↦ by rw [hX t ht, hX x₀ ⟨h2, h3⟩])
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by linarith))
        · push Not at h3
          by_cases h4 : x₀ < v
          · refine le_monoIntervalLen ordConnected_Ico ⟨h3, h4⟩ (fun t ht ↦ ?_) ?_
            · rw [h_ge t ht.1, h_ge x₀ h3, hZ t ⟨by linarith [ht.1], ht.2⟩,
                hZ x₀ ⟨by linarith [h3], h4⟩]
            · rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal hR_le
          · push Not at h4
            exact le_monoIntervalLen_of_Ici (x₂ := v) (cut := p + δ / 2) (by linarith) h4
              hδ_pos hR_le hδ_lmin h_ge

theorem lmin_typeBlMod {g : ℝ → Colour} {x y ε r δ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lmin : ENNReal.ofReal (9 * δ / 2) ≤ lmin g) :
    lmin (typeBlMod g x y r X δ) = ENNReal.ofReal δ := by
  have hinner : 9 * δ / 2 ≤ (y - r) - (x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hB.u_lt_v.le)).mp
      (hδ_lmin.trans hB.lmin_le_inner)
  exact lmin_singleFlip_eq (isColourPerm_iff.mp hB.isColourPerm).2.2 hδ_pos
    (by linarith) (by linarith) ((ENNReal.ofReal_le_ofReal (by linarith)).trans hδ_lmin)
    (fun t ht ↦ hB.eq_Z ht) (fun t ht ↦ typeBlMod_eq_X ht)
    (fun t ht ↦ typeBlMod_eq_self_of_lt ht) (fun t ht ↦ typeBlMod_eq_self_of_le ht)

theorem lmin_typeBrMod {g : ℝ → Colour} {x y ε r δ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lmin : ENNReal.ofReal (9 * δ / 2) ≤ lmin g) :
    lmin (typeBrMod g x y r X δ) = ENNReal.ofReal δ := by
  have hinner : 9 * δ / 2 ≤ (y - r) - (x + r) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hB.u_lt_v.le)).mp
      (hδ_lmin.trans hB.lmin_le_inner)
  exact lmin_singleFlip_eq (isColourPerm_iff.mp hB.isColourPerm).2.2 hδ_pos
    (by linarith) (by linarith) ((ENNReal.ofReal_le_ofReal (by linarith)).trans hδ_lmin)
    (fun t ht ↦ hB.eq_Z ht) (fun t ht ↦ typeBrMod_eq_X ht)
    (fun t ht ↦ typeBrMod_eq_self_of_lt ht) (fun t ht ↦ typeBrMod_eq_self_of_le ht)

end Papers.arxiv_2610_28376

