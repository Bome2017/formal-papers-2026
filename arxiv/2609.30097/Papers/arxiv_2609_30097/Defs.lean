module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino

/-!
# Fibonacci Polyominoes: Lattice Definitions and Column-Height Equivalence

This module defines Fibonacci polyominoes from Jean-Luc Baril, José L. Ramírez, and Samuel
Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections* (`arXiv:2609.30097`),
directly on planar lattice polyominoes in $\mathbb{Z} \times \mathbb{Z}$ via
`Combinatorics.Grid.IsPolyomino` and `Combinatorics.Grid.projX`.

A Fibonacci polyomino configuration is a connected, column-convex finite set of lattice squares
whose occupied $x$-coordinates form a nonempty contiguous interval $[x_0, x_0 + m)$ and whose
column minima form a unit-step staircase $y_0 + k$. Up to unique lattice translation, every such
configuration is represented by a normalized `Papers.arxiv_2609_30097.FibonacciPolyomino`
anchored at $(0, 0)$, which is canonically parameterized by its column-height list.

## Main declarations
- `Papers.arxiv_2609_30097.IsFibColumnConvex`,
  `Papers.arxiv_2609_30097.IsFibonacciPolyominoConfig`,
  `Papers.arxiv_2609_30097.IsNormalizedFibPolyomino`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino`: lattice convexity, staircase configurations,
  translation invariance, normalization, and the normalized carrier type.
- `Papers.arxiv_2609_30097.isFibonacciPolyominoConfig_iff_exists_translate`,
  `Papers.arxiv_2609_30097.eq_of_translate_eq`: existence and uniqueness of translation
  normalization.
- `Papers.arxiv_2609_30097.FibonacciPolyomino.numCols`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.colHeight`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.two_le_colHeight`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.heights`,
  `Papers.arxiv_2609_30097.IsFibHeights`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.ofHeights`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.heightsEquiv`: column-height extraction,
  connectedness bound $h_k \ge 2$ for non-terminal columns, and canonical bijection with valid
  height lists.

## Source correspondence
- `main-2.tex`:
  - Section 1 (`lines 173–175`): lattice definition of Fibonacci polyominoes via column convexity
    and unit-step staircase lower boundaries (`IsFibColumnConvex`, `IsFibonacciPolyominoConfig`,
    `FibonacciPolyomino`).
  - Section 2 (`lines 293–296`): non-terminal column height bound $h_i \ge 2$
    (`FibonacciPolyomino.two_le_colHeight`) and column-height encoding (`IsFibHeights`,
    `FibonacciPolyomino.heightsEquiv`).

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics.Grid

namespace Papers.arxiv_2609_30097

section LatticeGeometry

/-- A finite lattice configuration $Q \subseteq \mathbb{Z} \times \mathbb{Z}$ is *column-convex*
if every vertical segment between two cells of $Q$ in the same column is entirely contained in
$Q$. -/
def IsFibColumnConvex (Q : Finset (ℤ × ℤ)) : Prop :=
  ∀ x y₁ y₂ y₃ : ℤ, (x, y₁) ∈ Q → (x, y₃) ∈ Q → y₁ ≤ y₂ → y₂ ≤ y₃ → (x, y₂) ∈ Q

/-- Definitional unfolding of `IsFibColumnConvex`. -/
lemma isFibColumnConvex_def (Q : Finset (ℤ × ℤ)) : IsFibColumnConvex Q ↔
    ∀ x y₁ y₂ y₃ : ℤ, (x, y₁) ∈ Q → (x, y₃) ∈ Q → y₁ ≤ y₂ → y₂ ≤ y₃ → (x, y₂) ∈ Q := Iff.rfl

private lemma mem_map_translate_iff {t : ℤ × ℤ} {Q : Finset (ℤ × ℤ)} {u : ℤ × ℤ} :
    u ∈ Q.map (gridTranslateIso t).toEquiv.toEmbedding ↔ (u.1 - t.1, u.2 - t.2) ∈ Q := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, gridTranslateIso_apply]
  exact ⟨fun ⟨_, hv, hv'⟩ ↦ by simpa [Prod.ext_iff, ← hv'] using hv,
    fun huv ↦ ⟨(u.1 - t.1, u.2 - t.2), huv, Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩⟩

/-- Lattice translation preserves `IsFibColumnConvex`. -/
@[simp, grind =] lemma isFibColumnConvex_translate_iff (t : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    IsFibColumnConvex (Q.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsFibColumnConvex Q := by
  simp only [isFibColumnConvex_def, mem_map_translate_iff]
  constructor
  · intro h x y₁ y₂ y₃ h₁ h₃ _ _
    simpa using h (x + t.1) (y₁ + t.2) (y₂ + t.2) (y₃ + t.2)
      (by simpa using h₁) (by simpa using h₃) (by omega) (by omega)
  · intro h x y₁ y₂ y₃ h₁ h₃ _ _
    exact h (x - t.1) (y₁ - t.2) (y₂ - t.2) (y₃ - t.2) h₁ h₃ (by omega) (by omega)

/-- A finite lattice configuration $Q \subseteq \mathbb{Z} \times \mathbb{Z}$ is a
*Fibonacci polyomino configuration* if it is a column-convex polyomino whose $x$-projection is a
nonempty contiguous interval $[x_0, x_0 + m)$ and whose minimum $y$-coordinate in column
$x_0 + k$ is $y_0 + k$ for every $0 \le k < m$. -/
def IsFibonacciPolyominoConfig (Q : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino Q ∧ IsFibColumnConvex Q ∧
    ∃ x₀ y₀ : ℤ, ∃ m : ℕ, 1 ≤ m ∧
      projX Q = (Finset.range m).image (fun k : ℕ ↦ x₀ + (k : ℤ)) ∧
      ∀ k : ℕ, k < m →
        (x₀ + (k : ℤ), y₀ + (k : ℤ)) ∈ Q ∧ ∀ y : ℤ, (x₀ + (k : ℤ), y) ∈ Q → y₀ + (k : ℤ) ≤ y

/-- Definitional unfolding of `IsFibonacciPolyominoConfig`. -/
lemma isFibonacciPolyominoConfig_def (Q : Finset (ℤ × ℤ)) :
    IsFibonacciPolyominoConfig Q ↔
      IsPolyomino Q ∧ IsFibColumnConvex Q ∧ ∃ x₀ y₀ : ℤ, ∃ m : ℕ, 1 ≤ m ∧
        projX Q = (Finset.range m).image (fun k : ℕ ↦ x₀ + (k : ℤ)) ∧ ∀ k : ℕ, k < m →
          (x₀ + (k : ℤ), y₀ + (k : ℤ)) ∈ Q ∧ ∀ y : ℤ, (x₀ + (k : ℤ), y) ∈ Q → y₀ + (k : ℤ) ≤ y :=
  Iff.rfl

/-- Every Fibonacci polyomino configuration is a lattice polyomino. -/
lemma IsFibonacciPolyominoConfig.isPolyomino {Q : Finset (ℤ × ℤ)}
    (hQ : IsFibonacciPolyominoConfig Q) : IsPolyomino Q := hQ.1

/-- Every Fibonacci polyomino configuration is column-convex. -/
lemma IsFibonacciPolyominoConfig.columnConvex {Q : Finset (ℤ × ℤ)}
    (hQ : IsFibonacciPolyominoConfig Q) : IsFibColumnConvex Q := hQ.2.1

private lemma projX_map_translate (t : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    projX (Q.map (gridTranslateIso t).toEquiv.toEmbedding) =
      (projX Q).image (fun x ↦ x + t.1) := by
  ext x; simp only [mem_projX, Finset.mem_image, mem_map_translate_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨x - t.1, ⟨y - t.2, hy⟩, sub_add_cancel x t.1⟩,
    fun ⟨_, ⟨y', hy'⟩, hx⟩ ↦ hx ▸ ⟨y' + t.2, by simpa using hy'⟩⟩

private lemma isFibonacciPolyominoConfig_map_translate {Q : Finset (ℤ × ℤ)}
    (hQ : IsFibonacciPolyominoConfig Q) (t : ℤ × ℤ) :
    IsFibonacciPolyominoConfig (Q.map (gridTranslateIso t).toEquiv.toEmbedding) := by
  rcases hQ with ⟨hpoly, hconv, x₀, y₀, m, hm, hproj, hcol⟩
  refine ⟨(isPolyomino_map_iff _ _).mpr hpoly,
    (isFibColumnConvex_translate_iff t Q).mpr hconv, x₀ + t.1, y₀ + t.2, m, hm, ?_, ?_⟩
  · rw [projX_map_translate, hproj, Finset.image_image]
    exact Finset.image_congr fun k _ ↦ by dsimp only [Function.comp_apply]; omega
  · intro k hk; obtain ⟨hbot, hmin⟩ := hcol k hk
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [mem_map_translate_iff]
      rwa [show (x₀ + t.1 + (k : ℤ) - t.1, y₀ + t.2 + (k : ℤ) - t.2) =
        (x₀ + (k : ℤ), y₀ + (k : ℤ)) from Prod.ext (by omega) (by omega)]
    · rw [mem_map_translate_iff] at hy
      rw [show ((x₀ + t.1 + (k : ℤ), y).1 - t.1, (x₀ + t.1 + (k : ℤ), y).2 - t.2) =
        (x₀ + (k : ℤ), y - t.2) from Prod.ext (by omega) rfl] at hy
      have hle := hmin (y - t.2) hy; omega

/-- Lattice translation preserves `IsFibonacciPolyominoConfig`. -/
@[simp, grind =] lemma isFibonacciPolyominoConfig_translate_iff (t : ℤ × ℤ)
    (Q : Finset (ℤ × ℤ)) :
    IsFibonacciPolyominoConfig (Q.map (gridTranslateIso t).toEquiv.toEmbedding) ↔
      IsFibonacciPolyominoConfig Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFibonacciPolyominoConfig_map_translate h t⟩
  have hneg := isFibonacciPolyominoConfig_map_translate h (-t)
  have hback : (Q.map (gridTranslateIso t).toEquiv.toEmbedding).map
      (gridTranslateIso (-t)).toEquiv.toEmbedding = Q := by
    ext u; rw [mem_map_translate_iff, mem_map_translate_iff]; simp only [Prod.fst_neg, Prod.snd_neg]
    exact iff_of_eq (congrArg (· ∈ Q) (Prod.ext (by omega) (by omega)))
  rwa [hback] at hneg

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *normalized
Fibonacci polyomino* if it is a Fibonacci polyomino configuration anchored at $(x_0, y_0) = (0, 0)$,
with $x$-projection $\{0, \dots, m - 1\}$ and staircase bottom cells $(k, k)$. -/
def IsNormalizedFibPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ IsFibColumnConvex P ∧
    ∃ m : ℕ, 1 ≤ m ∧
      projX P = (Finset.range m).image (fun k : ℕ ↦ (k : ℤ)) ∧
      ∀ k : ℕ, k < m →
        ((k : ℤ), (k : ℤ)) ∈ P ∧
        ∀ y : ℤ, ((k : ℤ), y) ∈ P → (k : ℤ) ≤ y

/-- Definitional unfolding of `IsNormalizedFibPolyomino`. -/
lemma isNormalizedFibPolyomino_def (P : Finset (ℤ × ℤ)) :
    IsNormalizedFibPolyomino P ↔
      IsPolyomino P ∧ IsFibColumnConvex P ∧
        ∃ m : ℕ, 1 ≤ m ∧
          projX P = (Finset.range m).image (fun k : ℕ ↦ (k : ℤ)) ∧
          ∀ k : ℕ, k < m →
            ((k : ℤ), (k : ℤ)) ∈ P ∧
            ∀ y : ℤ, ((k : ℤ), y) ∈ P → (k : ℤ) ≤ y :=
  Iff.rfl

/-- Every normalized Fibonacci polyomino is a Fibonacci polyomino configuration. -/
lemma IsNormalizedFibPolyomino.isFibonacciPolyominoConfig {P : Finset (ℤ × ℤ)}
    (hP : IsNormalizedFibPolyomino P) : IsFibonacciPolyominoConfig P := by
  rcases hP with ⟨hpoly, hconv, m, hm, hproj, hcol⟩
  refine ⟨hpoly, hconv, 0, 0, m, hm, ?_, ?_⟩ <;> simpa using ‹_›

/-- A normalized Fibonacci polyomino, represented concretely as a finite set of lattice cells
`cells : Finset (ℤ × ℤ)` anchored at $(0, 0)$ satisfying `IsNormalizedFibPolyomino`. -/
@[ext] structure FibonacciPolyomino where
  /-- The finite set of lattice cells belonging to the polyomino. -/
  cells : Finset (ℤ × ℤ)
  /-- Proof that `cells` is a normalized Fibonacci polyomino anchored at $(0, 0)$. -/
  normalized : IsNormalizedFibPolyomino cells

instance : DecidableEq FibonacciPolyomino :=
  fun P Q ↦ decidable_of_iff (P.cells = Q.cells) FibonacciPolyomino.ext_iff.symm

/-- A finite lattice set is a Fibonacci polyomino configuration if and only if it is a translate
of a normalized `FibonacciPolyomino`. -/
theorem isFibonacciPolyominoConfig_iff_exists_translate (Q : Finset (ℤ × ℤ)) :
    IsFibonacciPolyominoConfig Q ↔
      ∃ (P : FibonacciPolyomino) (t : ℤ × ℤ),
        Q = P.cells.map (gridTranslateIso t).toEquiv.toEmbedding := by
  constructor
  · rintro ⟨hpoly, hconv, x₀, y₀, m, hm, hproj, hcol⟩
    let Pcells : Finset (ℤ × ℤ) := Q.map (gridTranslateIso (-x₀, -y₀)).toEquiv.toEmbedding
    have hPnorm : IsNormalizedFibPolyomino Pcells := by
      refine ⟨(isPolyomino_map_iff _ _).mpr hpoly,
        (isFibColumnConvex_translate_iff (-x₀, -y₀) Q).mpr hconv, m, hm, ?_, ?_⟩
      · rw [projX_map_translate, hproj, Finset.image_image]
        exact Finset.image_congr fun k _ ↦ by dsimp only [Function.comp_apply]; omega
      · intro k hk; obtain ⟨hbot, hmin⟩ := hcol k hk
        refine ⟨by rw [mem_map_translate_iff]; simpa [add_comm] using hbot, fun y hy ↦ ?_⟩
        rw [mem_map_translate_iff] at hy
        have hle := hmin (y + y₀) (by simpa [sub_neg_eq_add, add_comm] using hy); omega
    refine ⟨⟨Pcells, hPnorm⟩, (x₀, y₀), ?_⟩
    ext u; rw [mem_map_translate_iff]; dsimp only [Pcells]; rw [mem_map_translate_iff]
    exact iff_of_eq (congrArg (· ∈ Q) (Prod.ext (by omega) (by omega)))
  · rintro ⟨P, t, rfl⟩
    rw [isFibonacciPolyominoConfig_translate_iff]; exact P.normalized.isFibonacciPolyominoConfig

/-- Uniqueness of translation normalization: if two translated normalized Fibonacci polyominoes
coincide as sets of lattice cells, then both the translation vectors and the normalized
polyominoes are equal. -/
theorem eq_of_translate_eq {P₁ P₂ : FibonacciPolyomino} {t₁ t₂ : ℤ × ℤ}
    (h : P₁.cells.map (gridTranslateIso t₁).toEquiv.toEmbedding =
      P₂.cells.map (gridTranslateIso t₂).toEquiv.toEmbedding) :
    t₁ = t₂ ∧ P₁ = P₂ := by
  have ht_le : ∀ (A B : FibonacciPolyomino) (s₁ s₂ : ℤ × ℤ),
      A.cells.map (gridTranslateIso s₁).toEquiv.toEmbedding =
        B.cells.map (gridTranslateIso s₂).toEquiv.toEmbedding → s₁.1 ≤ s₂.1 := by
    intro A B s₁ s₂ hAB
    rcases A.normalized with ⟨_, _, _, _, hprojA, _⟩
    rcases B.normalized with ⟨_, _, _, hmB, _, hcolB⟩
    have hs2_mem : s₂ ∈ A.cells.map (gridTranslateIso s₁).toEquiv.toEmbedding := by
      rw [hAB, mem_map_translate_iff]; simpa using (hcolB 0 hmB).1
    rw [mem_map_translate_iff] at hs2_mem
    have hx_mem : s₂.1 - s₁.1 ∈ projX A.cells := mem_projX.mpr ⟨s₂.2 - s₁.2, hs2_mem⟩
    rw [hprojA] at hx_mem; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx_mem; omega
  have hx_eq : t₁.1 = t₂.1 := le_antisymm (ht_le P₁ P₂ t₁ t₂ h) (ht_le P₂ P₁ t₂ t₁ h.symm)
  have hy_le : ∀ (A B : FibonacciPolyomino) (s₁ s₂ : ℤ × ℤ), s₁.1 = s₂.1 →
      A.cells.map (gridTranslateIso s₁).toEquiv.toEmbedding =
        B.cells.map (gridTranslateIso s₂).toEquiv.toEmbedding → s₂.2 ≤ s₁.2 := by
    intro A B s₁ s₂ hx hAB
    rcases A.normalized with ⟨_, _, _, hmA, _, hcolA⟩
    rcases B.normalized with ⟨_, _, _, hmB, _, hcolB⟩
    have hs1_mem : s₁ ∈ B.cells.map (gridTranslateIso s₂).toEquiv.toEmbedding := by
      rw [← hAB, mem_map_translate_iff]; simpa using (hcolA 0 hmA).1
    rw [mem_map_translate_iff, hx, sub_self] at hs1_mem
    have hle := (hcolB 0 hmB).2 (s₁.2 - s₂.2) (by simpa using hs1_mem); omega
  have hy_eq : t₁.2 = t₂.2 :=
    le_antisymm (hy_le P₂ P₁ t₂ t₁ hx_eq.symm h.symm) (hy_le P₁ P₂ t₁ t₂ hx_eq h)
  have ht : t₁ = t₂ := Prod.ext hx_eq hy_eq; subst ht
  refine ⟨rfl, FibonacciPolyomino.ext ?_⟩; ext u
  have hu := congrArg (fun S : Finset (ℤ × ℤ) ↦ (u.1 + t₁.1, u.2 + t₁.2) ∈ S) h
  rw [mem_map_translate_iff, mem_map_translate_iff] at hu; simpa using hu

end LatticeGeometry

section ColumnHeights

/-- The number of columns of a normalized Fibonacci polyomino `P`, equal to the cardinality of
its horizontal projection `projX P.cells`. -/
def FibonacciPolyomino.numCols (P : FibonacciPolyomino) : ℕ := (projX P.cells).card

/-- Definitional unfolding of `FibonacciPolyomino.numCols`. -/
lemma FibonacciPolyomino.numCols_def (P : FibonacciPolyomino) :
    P.numCols = (projX P.cells).card := rfl

private lemma normalized_witness_eq_numCols (P : FibonacciPolyomino) :
    1 ≤ P.numCols ∧
      projX P.cells = (Finset.range P.numCols).image (fun k : ℕ ↦ (k : ℤ)) ∧
      ∀ k : ℕ, k < P.numCols →
        ((k : ℤ), (k : ℤ)) ∈ P.cells ∧ ∀ y : ℤ, ((k : ℤ), y) ∈ P.cells → (k : ℤ) ≤ y := by
  rcases P.normalized with ⟨_, _, m, hm, hproj, hcol⟩
  have hm_eq : m = P.numCols := by
    rw [FibonacciPolyomino.numCols_def, hproj, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]
  subst hm_eq; exact ⟨hm, hproj, hcol⟩

/-- The $x$-projection of a normalized Fibonacci polyomino `P` is the integer image of
`Finset.range P.numCols`. -/
lemma FibonacciPolyomino.projX_cells (P : FibonacciPolyomino) :
    projX P.cells = (Finset.range P.numCols).image (fun k : ℕ ↦ (k : ℤ)) :=
  (normalized_witness_eq_numCols P).2.1

/-- Every normalized Fibonacci polyomino has at least one column. -/
lemma FibonacciPolyomino.one_le_numCols (P : FibonacciPolyomino) : 1 ≤ P.numCols :=
  (normalized_witness_eq_numCols P).1

/-- Every normalized Fibonacci polyomino has a positive number of columns. -/
lemma FibonacciPolyomino.numCols_pos (P : FibonacciPolyomino) : 0 < P.numCols :=
  P.one_le_numCols

/-- For every column index `k < P.numCols`, the bottom staircase cell `(k, k)` lies in `P.cells`. -/
lemma FibonacciPolyomino.staircase_mem {P : FibonacciPolyomino} {k : ℕ} (hk : k < P.numCols) :
    ((k : ℤ), (k : ℤ)) ∈ P.cells :=
  ((normalized_witness_eq_numCols P).2.2 k hk).1

/-- For every column index `k < P.numCols`, every cell `((k : ℤ), y)` in `P.cells` satisfies
`(k : ℤ) ≤ y`. -/
lemma FibonacciPolyomino.staircase_le {P : FibonacciPolyomino} {k : ℕ} (hk : k < P.numCols)
    {y : ℤ} (hy : ((k : ℤ), y) ∈ P.cells) : (k : ℤ) ≤ y :=
  ((normalized_witness_eq_numCols P).2.2 k hk).2 y hy

/-- The height (number of cells) of column `k` in a normalized Fibonacci polyomino `P`. -/
def FibonacciPolyomino.colHeight (P : FibonacciPolyomino) (k : ℕ) : ℕ :=
  (P.cells.filter fun u ↦ u.1 = (k : ℤ)).card

/-- Definitional unfolding of `FibonacciPolyomino.colHeight`. -/
lemma FibonacciPolyomino.colHeight_def (P : FibonacciPolyomino) (k : ℕ) :
    P.colHeight k = (P.cells.filter fun u ↦ u.1 = (k : ℤ)).card := rfl

private lemma exists_adj_fst_le_lt {Q : Finset (ℤ × ℤ)} {u v : Q} (k : ℤ)
    (hu : u.1.1 ≤ k) (hv : k < v.1.1) (p : (polyominoGraph Q).Walk u v) :
    ∃ a b : Q, (polyominoGraph Q).Adj a b ∧ a.1.1 ≤ k ∧ k < b.1.1 := by
  induction p with
  | nil => omega
  | @cons a b c hadj p ih =>
    by_cases hb : k < b.1.1
    · exact ⟨a, b, hadj, hu, hb⟩
    · exact ih (by omega) hv

/-- By lattice connectedness and the unit-step staircase lower boundary, every non-terminal column
`k` (with `k + 1 < P.numCols`) of a Fibonacci polyomino has height at least `2`. -/
theorem FibonacciPolyomino.two_le_colHeight {P : FibonacciPolyomino} {k : ℕ}
    (hk : k + 1 < P.numCols) : 2 ≤ P.colHeight k := by
  have hk0 : k < P.numCols := by omega
  have hu : ((k : ℤ), (k : ℤ)) ∈ P.cells := P.staircase_mem hk0
  have hv_mem : (((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)) ∈ P.cells := P.staircase_mem hk
  obtain ⟨w⟩ := P.normalized.1.connected ⟨_, hu⟩ ⟨_, hv_mem⟩
  have hv_lt : (k : ℤ) < (⟨(((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)), hv_mem⟩ : P.cells).1.1 := by
    dsimp only; omega
  obtain ⟨a, b, hadj, ha, hb⟩ := exists_adj_fst_le_lt (k : ℤ) (le_refl _) hv_lt w
  rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at hadj
  have ha_eq : a.1.1 = (k : ℤ) ∧ b.1.1 = (k : ℤ) + 1 ∧ a.1.2 = b.1.2 := by omega
  have hb_mem : (((k + 1 : ℕ) : ℤ), a.1.2) ∈ P.cells := by
    have hb_eq : b.1 = (((k + 1 : ℕ) : ℤ), a.1.2) := Prod.ext (by omega) ha_eq.2.2.symm
    exact hb_eq ▸ b.2
  have hyle : (k : ℤ) + 1 ≤ a.1.2 := by have h := P.staircase_le hk hb_mem; omega
  have ha_eq' : ((k : ℤ), a.1.2) = a.1 := Prod.ext ha_eq.1.symm rfl
  have ha_mem : ((k : ℤ), a.1.2) ∈ P.cells := ha_eq' ▸ a.2
  have hsub : {((k : ℤ), (k : ℤ)), ((k : ℤ), a.1.2)} ⊆ P.cells.filter fun u ↦ u.1 = (k : ℤ) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨hu, rfl⟩
    · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨ha_mem, rfl⟩
  have hne : ((k : ℤ), (k : ℤ)) ≠ ((k : ℤ), a.1.2) := by
    intro heq; have heq2 : (k : ℤ) = a.1.2 := congrArg Prod.snd heq; omega
  calc
    2 = ({((k : ℤ), (k : ℤ)), ((k : ℤ), a.1.2)} : Finset (ℤ × ℤ)).card :=
        (Finset.card_pair hne).symm
    _ ≤ P.colHeight k := Finset.card_le_card hsub

/-- Every occupied column `k < P.numCols` of a Fibonacci polyomino has height at least `1`. -/
lemma FibonacciPolyomino.one_le_colHeight {P : FibonacciPolyomino} {k : ℕ}
    (hk : k < P.numCols) : 1 ≤ P.colHeight k :=
  Finset.one_le_card.mpr ⟨((k : ℤ), (k : ℤ)), Finset.mem_filter.mpr ⟨P.staircase_mem hk, rfl⟩⟩

/-- Columns beyond `P.numCols` are empty and have height `0`. -/
lemma FibonacciPolyomino.colHeight_eq_zero_of_le {P : FibonacciPolyomino} {k : ℕ}
    (hk : P.numCols ≤ k) : P.colHeight k = 0 := by
  rw [colHeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu hux
  have hx : (k : ℤ) ∈ projX P.cells := mem_projX.mpr ⟨u.2, hux ▸ hu⟩
  rw [P.projX_cells] at hx
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hj; omega

/-- Exact column-interval characterization of cell membership in `P.cells`. -/
lemma FibonacciPolyomino.mem_cells_coord_iff {P : FibonacciPolyomino} {k : ℕ} {y : ℤ} :
    ((k : ℤ), y) ∈ P.cells ↔ k < P.numCols ∧ (k : ℤ) ≤ y ∧ y < (k : ℤ) + P.colHeight k := by
  let S : Finset (ℤ × ℤ) := P.cells.filter fun u ↦ u.1 = (k : ℤ)
  by_cases hk : k < P.numCols
  · have hbot : ((k : ℤ), (k : ℤ)) ∈ S := Finset.mem_filter.mpr ⟨P.staircase_mem hk, rfl⟩
    have hYne : (S.image Prod.snd).Nonempty := ⟨(k : ℤ), Finset.mem_image_of_mem _ hbot⟩
    let ymax : ℤ := (S.image Prod.snd).max' hYne
    have hymax_mem : ((k : ℤ), ymax) ∈ P.cells := by
      obtain ⟨u, huS, huy⟩ := Finset.mem_image.mp (Finset.max'_mem _ hYne)
      obtain ⟨huP, hux⟩ := Finset.mem_filter.mp huS
      exact (Prod.ext hux.symm huy.symm : ((k : ℤ), ymax) = u) ▸ huP
    have hS_sub : S = (Finset.Icc (k : ℤ) ymax).image (fun z ↦ ((k : ℤ), z)) := by
      ext u; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨huP, hux⟩; have hu_eq : u = ((k : ℤ), u.2) := Prod.ext hux rfl
        refine ⟨u.2, ⟨P.staircase_le hk (hu_eq ▸ huP), Finset.le_max' _ u.2
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huP, hux⟩))⟩, hu_eq.symm⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        exact ⟨P.normalized.2.1 (k : ℤ) (k : ℤ) z ymax (P.staircase_mem hk) hymax_mem hz1 hz2, rfl⟩
    have hkle : (k : ℤ) ≤ ymax := P.staircase_le hk hymax_mem
    have hcard : P.colHeight k = (ymax - (k : ℤ) + 1).toNat := by
      rw [colHeight_def, show (P.cells.filter fun u ↦ u.1 = (k : ℤ)) = S from rfl, hS_sub,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Int.card_Icc]; omega
    constructor
    · intro hmem
      have huS : ((k : ℤ), y) ∈ S := Finset.mem_filter.mpr ⟨hmem, rfl⟩
      rw [hS_sub] at huS
      obtain ⟨z, hz, hzu⟩ := Finset.mem_image.mp huS
      obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
      have hzy : z = y := (Prod.mk.inj hzu).2; subst hzy; exact ⟨hk, hz1, by omega⟩
    · rintro ⟨_, hy1, hy2⟩
      exact (Finset.mem_filter.mp (hS_sub ▸ Finset.mem_image.mpr
        ⟨y, Finset.mem_Icc.mpr ⟨hy1, by omega⟩, rfl⟩)).1
  · refine ⟨fun hmem ↦ ?_, fun h ↦ absurd h.1 hk⟩
    have hx : (k : ℤ) ∈ projX P.cells := mem_projX.mpr ⟨y, hmem⟩
    rw [P.projX_cells] at hx; obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj; omega

/-- Characterization of cell membership in `P.cells` via column indices and vertical offsets. -/
lemma FibonacciPolyomino.mem_cells_iff {P : FibonacciPolyomino} {u : ℤ × ℤ} :
    u ∈ P.cells ↔
      ∃ k d : ℕ, k < P.numCols ∧ d < P.colHeight k ∧ u = ((k : ℤ), (k : ℤ) + (d : ℤ)) := by
  constructor
  · intro hu; have hx : u.1 ∈ projX P.cells := mem_projX.mpr ⟨u.2, hu⟩
    rw [P.projX_cells] at hx; obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    have hu_eq : u = ((k : ℤ), u.2) := Prod.ext hkx.symm rfl
    obtain ⟨_, hy1, hy2⟩ := P.mem_cells_coord_iff.mp (hu_eq ▸ hu)
    exact ⟨k, (u.2 - (k : ℤ)).toNat, hk, by omega, Prod.ext hkx.symm (by omega)⟩
  · rintro ⟨k, d, hk, hd, rfl⟩; exact P.mem_cells_coord_iff.mpr ⟨hk, by omega, by omega⟩

/-- The list of column heights `(h₀, h₁, ..., h_{m-1})` of a normalized Fibonacci polyomino `P`. -/
def FibonacciPolyomino.heights (P : FibonacciPolyomino) : List ℕ :=
  List.ofFn fun k : Fin P.numCols ↦ P.colHeight k.1

/-- Definitional unfolding of `FibonacciPolyomino.heights`. -/
lemma FibonacciPolyomino.heights_def (P : FibonacciPolyomino) :
    P.heights = List.ofFn fun k : Fin P.numCols ↦ P.colHeight k.1 := rfl

@[simp, grind =] lemma FibonacciPolyomino.length_heights (P : FibonacciPolyomino) :
    P.heights.length = P.numCols := by simp [heights_def]

/-- The height list of a Fibonacci polyomino is nonempty. -/
lemma FibonacciPolyomino.heights_ne_nil (P : FibonacciPolyomino) : P.heights ≠ [] := by
  intro hnil; have hlen : P.heights.length = 0 := by simp [hnil]
  have hpos := P.numCols_pos; rw [P.length_heights] at hlen; omega

@[simp, grind =] lemma FibonacciPolyomino.getElem_heights {P : FibonacciPolyomino} {k : ℕ}
    (hk : k < P.heights.length) : P.heights[k] = P.colHeight k := by
  simp only [heights_def, List.getElem_ofFn]

/-- Characterization of cell membership in `P.cells` in terms of `P.heights`. -/
lemma FibonacciPolyomino.mem_cells_iff_heights {P : FibonacciPolyomino} {u : ℤ × ℤ} :
    u ∈ P.cells ↔
      ∃ k : ℕ, ∃ hk : k < P.heights.length,
        ∃ d : ℕ, d < P.heights[k] ∧ u = ((k : ℤ), (k : ℤ) + (d : ℤ)) := by
  rw [P.mem_cells_iff]
  refine ⟨fun ⟨k, d, hk, hd, hu⟩ ↦ ?_, fun ⟨k, hk, d, hd, hu⟩ ↦ ?_⟩
  · have hk' : k < P.heights.length := by simpa using hk
    exact ⟨k, hk', d, by simpa [P.getElem_heights hk'] using hd, hu⟩
  · exact ⟨k, d, by simpa using hk, by simpa [P.getElem_heights hk] using hd, hu⟩

/-- Coordinate inequality characterization of cell membership in `P.cells` via `P.heights`. -/
lemma FibonacciPolyomino.mem_cells_iff_heights_bounds {P : FibonacciPolyomino} {u : ℤ × ℤ} :
    u ∈ P.cells ↔
      ∃ k : ℕ, ∃ hk : k < P.heights.length,
        u.1 = (k : ℤ) ∧ (k : ℤ) ≤ u.2 ∧ u.2 < (k : ℤ) + P.heights[k] := by
  rw [P.mem_cells_iff_heights]
  exact ⟨fun ⟨k, hk, d, hd, hu⟩ ↦ by subst hu; exact ⟨k, hk, rfl, by omega, by omega⟩,
    fun ⟨k, hk, hx, hy1, hy2⟩ ↦ ⟨k, hk, (u.2 - (k : ℤ)).toNat, by omega, Prod.ext hx (by omega)⟩⟩

/-- Predicate characterizing valid column-height lists of normalized Fibonacci polyominoes:
nonempty, every entry is at least `1`, and every non-terminal entry is at least `2`. -/
def IsFibHeights (h : List ℕ) : Prop :=
  h ≠ [] ∧ (∀ i (hi : i + 1 < h.length), 2 ≤ h[i]) ∧ ∀ a ∈ h, 1 ≤ a

/-- Definitional unfolding of `IsFibHeights`. -/
lemma isFibHeights_def (h : List ℕ) :
    IsFibHeights h ↔ h ≠ [] ∧ (∀ i (hi : i + 1 < h.length), 2 ≤ h[i]) ∧ ∀ a ∈ h, 1 ≤ a :=
  Iff.rfl

/-- Characterization of `IsFibHeights`. -/
lemma isFibHeights_iff {h : List ℕ} :
    IsFibHeights h ↔ h ≠ [] ∧ (∀ i (hi : i + 1 < h.length), 2 ≤ h[i]) ∧ ∀ a ∈ h, 1 ≤ a :=
  Iff.rfl

instance instDecidableIsFibHeights (h : List ℕ) : Decidable (IsFibHeights h) :=
  decidable_of_iff
    (h ≠ [] ∧ (∀ i : Fin h.length, i.1 + 1 < h.length → 2 ≤ h[i]) ∧ ∀ a ∈ h, 1 ≤ a)
    (by
      rw [isFibHeights_iff]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
      exact ⟨fun hf i hi ↦ hf ⟨i, by omega⟩ hi, fun hf i hi ↦ hf i.1 hi⟩)

/-- The column-height list `P.heights` of any Fibonacci polyomino satisfies `IsFibHeights`. -/
lemma FibonacciPolyomino.isFibHeights_heights (P : FibonacciPolyomino) :
    IsFibHeights P.heights := by
  refine ⟨P.heights_ne_nil, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
  · rw [P.getElem_heights (by omega)]; exact P.two_le_colHeight (by simpa using hi)
  · rw [List.mem_iff_getElem] at ha; obtain ⟨k, hk, rfl⟩ := ha
    rw [P.getElem_heights hk]; exact P.one_le_colHeight (by simpa using hk)

private lemma mem_cellsOfHeights_iff {h : List ℕ} {u : ℤ × ℤ} :
    u ∈ ((Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
        (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ))) ↔
      ∃ k : ℕ, ∃ hk : k < h.length, ∃ d : ℕ, d < h[k] ∧ u = ((k : ℤ), (k : ℤ) + (d : ℤ)) := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
    Fin.exists_iff]
  exact ⟨fun ⟨k, hk, d, hd, h⟩ ↦ ⟨k, hk, d, hd, h.symm⟩,
    fun ⟨k, hk, d, hd, h⟩ ↦ ⟨k, hk, d, hd, h.symm⟩⟩

private lemma isPolyomino_cellsOfHeights {h : List ℕ} (hh : IsFibHeights h) :
    IsPolyomino ((Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
      (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ))) := by
  let C := (Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
    (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ))
  change IsPolyomino C
  have hmem : ∀ {u : ℤ × ℤ}, u ∈ C ↔
      ∃ k : ℕ, ∃ hk : k < h.length, ∃ d : ℕ, d < h[k] ∧ u = ((k : ℤ), (k : ℤ) + (d : ℤ)) :=
    mem_cellsOfHeights_iff
  rcases hh with ⟨hne, htwo, hone⟩
  have hlen : 0 < h.length := List.length_pos_of_ne_nil hne
  have hv0 : ((0 : ℤ), (0 : ℤ)) ∈ C :=
    hmem.mpr ⟨0, hlen, 0, hone h[0] (List.getElem_mem hlen), rfl⟩
  refine ⟨⟨_, hv0⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨⟨_, hv0⟩, ?_⟩
  have hreach_base : ∀ (k : ℕ) (hk : k < h.length), (polyominoGraph C).Reachable ⟨_, hv0⟩
      ⟨((k : ℤ), (k : ℤ)), hmem.mpr ⟨k, hk, 0, hone h[k] (List.getElem_mem hk), rfl⟩⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk_lt : k < h.length := (by omega)
      have h2k : 2 ≤ h[k] := htwo k hk
      have hadj1 : (polyominoGraph C).Adj
          ⟨((k : ℤ), (k : ℤ)), hmem.mpr ⟨k, hk_lt, 0, by omega, rfl⟩⟩
          ⟨((k : ℤ), (k : ℤ) + 1), hmem.mpr ⟨k, hk_lt, 1, by omega, rfl⟩⟩ := by
        simp only [polyominoGraph_adj, gridGraphZ2_adj]; omega
      have hadj2 : (polyominoGraph C).Adj
          ⟨((k : ℤ), (k : ℤ) + 1), hmem.mpr ⟨k, hk_lt, 1, by omega, rfl⟩⟩
          ⟨(((k + 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)),
            hmem.mpr ⟨k + 1, hk, 0, hone h[k + 1] (List.getElem_mem hk), rfl⟩⟩ := by
        simp only [polyominoGraph_adj, gridGraphZ2_adj]; omega
      exact (ih hk_lt).trans (hadj1.reachable.trans hadj2.reachable)
  have hreach_col : ∀ (k : ℕ) (hk : k < h.length) (d : ℕ) (hd : d < h[k]),
      (polyominoGraph C).Reachable
        ⟨((k : ℤ), (k : ℤ)), hmem.mpr ⟨k, hk, 0, hone h[k] (List.getElem_mem hk), rfl⟩⟩
        ⟨((k : ℤ), (k : ℤ) + (d : ℤ)), hmem.mpr ⟨k, hk, d, hd, rfl⟩⟩ := by
    intro k hk d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; have hd_lt : d < h[k] := by omega
      have hadj : (polyominoGraph C).Adj
          ⟨((k : ℤ), (k : ℤ) + (d : ℤ)), hmem.mpr ⟨k, hk, d, hd_lt, rfl⟩⟩
          ⟨((k : ℤ), (k : ℤ) + ((d + 1 : ℕ) : ℤ)), hmem.mpr ⟨k, hk, d + 1, hd, rfl⟩⟩ := by
        simp only [polyominoGraph_adj, gridGraphZ2_adj]; omega
      exact (ih hd_lt).trans hadj.reachable
  rintro ⟨u, hu⟩; obtain ⟨k, hk, d, hd, rfl⟩ := hmem.mp hu
  exact (hreach_base k hk).trans (hreach_col k hk d hd)

/-- Verification that the explicit cell union built from `IsFibHeights h` is a normalized
Fibonacci polyomino. -/
lemma isNormalizedFibPolyomino_ofHeights {h : List ℕ} (hh : IsFibHeights h) :
    IsNormalizedFibPolyomino
      ((Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
        (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ))) := by
  have hpoly := isPolyomino_cellsOfHeights hh; rcases hh with ⟨hne, _, hone⟩
  refine ⟨hpoly, ?_, h.length, List.length_pos_of_ne_nil hne, ?_, ?_⟩
  · intro x y₁ y₂ y₃ h₁ h₃ hy₁₂ hy₂₃
    obtain ⟨k₁, hk₁, d₁, hd₁, hxy₁⟩ := mem_cellsOfHeights_iff.mp h₁
    obtain ⟨k₃, hk₃, d₃, hd₃, hxy₃⟩ := mem_cellsOfHeights_iff.mp h₃
    obtain ⟨rfl, hy₁_eq⟩ := Prod.mk.inj hxy₁
    have hk_eq : k₁ = k₃ := by have hkx : (k₁ : ℤ) = (k₃ : ℤ) := (Prod.mk.inj hxy₃).1; omega
    subst hk_eq; have hy₃_eq : y₃ = (k₁ : ℤ) + (d₃ : ℤ) := (Prod.mk.inj hxy₃).2
    exact mem_cellsOfHeights_iff.mpr
      ⟨k₁, hk₁, (y₂ - (k₁ : ℤ)).toNat, by omega, Prod.ext rfl (by omega)⟩
  · ext x; simp only [mem_projX, mem_cellsOfHeights_iff, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, k, hk, _, _, hxy⟩ ↦ ⟨k, hk, (Prod.mk.inj hxy).1.symm⟩,
      fun ⟨k, hk, hkx⟩ ↦ hkx ▸ ⟨(k : ℤ), k, hk, 0, hone h[k] (List.getElem_mem hk), rfl⟩⟩
  · intro k hk
    refine ⟨mem_cellsOfHeights_iff.mpr ⟨k, hk, 0, hone h[k] (List.getElem_mem hk), rfl⟩, ?_⟩
    intro y hy; obtain ⟨_, _, _, _, hxy⟩ := mem_cellsOfHeights_iff.mp hy
    obtain ⟨hx, hy'⟩ := Prod.mk.inj hxy; omega

/-- Constructs the normalized `FibonacciPolyomino` corresponding to a valid column-height list
`h : List ℕ` satisfying `IsFibHeights`. -/
def FibonacciPolyomino.ofHeights (h : List ℕ) (hh : IsFibHeights h) : FibonacciPolyomino :=
  ⟨(Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
      (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ)),
    isNormalizedFibPolyomino_ofHeights hh⟩

/-- Definitional unfolding of `(ofHeights h hh).cells`. -/
lemma FibonacciPolyomino.cells_ofHeights (h : List ℕ) (hh : IsFibHeights h) :
    (ofHeights h hh).cells = (Finset.univ : Finset (Fin h.length)).biUnion fun k ↦
      (Finset.range h[k]).image fun d : ℕ ↦ ((k.1 : ℤ), (k.1 : ℤ) + (d : ℤ)) := rfl

@[simp, grind =] lemma FibonacciPolyomino.mem_cells_ofHeights {h : List ℕ}
    (hh : IsFibHeights h) {u : ℤ × ℤ} :
    u ∈ (ofHeights h hh).cells ↔
      ∃ k : ℕ, ∃ hk : k < h.length, ∃ d : ℕ, d < h[k] ∧ u = ((k : ℤ), (k : ℤ) + (d : ℤ)) :=
  mem_cellsOfHeights_iff

private lemma list_getD_eq_getElem :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem t k (by simpa using hk)

private lemma list_getD_eq_default :
    ∀ (l : List ℕ) (k : ℕ), l.length ≤ k → l.getD k 0 = 0
  | [], _, _ => by simp
  | _ :: t, k + 1, hk => list_getD_eq_default t k (by simpa using hk)

@[simp, grind =] lemma FibonacciPolyomino.numCols_ofHeights (h : List ℕ) (hh : IsFibHeights h) :
    (ofHeights h hh).numCols = h.length := by
  rw [numCols_def]
  have hproj : projX (ofHeights h hh).cells =
      (Finset.range h.length).image (fun k : ℕ ↦ (k : ℤ)) := by
    ext x; simp only [mem_projX, mem_cells_ofHeights, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, k, hk, _, _, hxy⟩ ↦ ⟨k, hk, (Prod.mk.inj hxy).1.symm⟩,
      fun ⟨k, hk, hkx⟩ ↦ hkx ▸ ⟨(k : ℤ), k, hk, 0, hh.2.2 h[k] (List.getElem_mem hk), rfl⟩⟩
  rw [hproj, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

@[simp, grind =] lemma FibonacciPolyomino.colHeight_ofHeights (h : List ℕ) (hh : IsFibHeights h)
    (k : ℕ) : (ofHeights h hh).colHeight k = h.getD k 0 := by
  by_cases hk : k < h.length
  · rw [list_getD_eq_getElem h k hk, colHeight_def]
    have hfilt : (ofHeights h hh).cells.filter (fun u ↦ u.1 = (k : ℤ)) =
        (Finset.range h[k]).image fun d : ℕ ↦ ((k : ℤ), (k : ℤ) + (d : ℤ)) := by
      ext u; simp only [Finset.mem_filter, mem_cells_ofHeights, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨k', hk', d, hd, rfl⟩, hux⟩
        have hkk : k' = k := by omega
        subst hkk; exact ⟨d, hd, rfl⟩
      · rintro ⟨d, hd, rfl⟩; exact ⟨⟨k, hk, d, hd, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun d₁ d₂ h12 ↦ by
      have hsnd : (k : ℤ) + (d₁ : ℤ) = (k : ℤ) + (d₂ : ℤ) := (Prod.mk.inj h12).2; omega),
      Finset.card_range]
  · rw [list_getD_eq_default h k (Nat.le_of_not_lt hk)]
    exact colHeight_eq_zero_of_le (by simpa [numCols_ofHeights] using Nat.le_of_not_lt hk)

/-- For `k < h.length`, column `k` of `ofHeights h hh` has height `h[k]`. -/
lemma FibonacciPolyomino.colHeight_ofHeights_of_lt {h : List ℕ} (hh : IsFibHeights h) {k : ℕ}
    (hk : k < h.length) : (ofHeights h hh).colHeight k = h[k] := by
  rw [colHeight_ofHeights, list_getD_eq_getElem h k hk]

@[simp, grind =] lemma FibonacciPolyomino.heights_ofHeights (h : List ℕ) (hh : IsFibHeights h) :
    (ofHeights h hh).heights = h :=
  List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
    rw [getElem_heights hi₁, colHeight_ofHeights_of_lt hh hi₂]

@[simp, grind =] lemma FibonacciPolyomino.ofHeights_heights (P : FibonacciPolyomino) :
    ofHeights P.heights P.isFibHeights_heights = P := by
  ext u; rw [mem_cells_ofHeights, P.mem_cells_iff_heights]

/-- Extracting column heights is injective on `FibonacciPolyomino`. -/
lemma FibonacciPolyomino.heights_injective : Function.Injective FibonacciPolyomino.heights := by
  intro P₁ P₂ h
  have h' : ofHeights P₁.heights P₁.isFibHeights_heights =
      ofHeights P₂.heights P₂.isFibHeights_heights := by congr 1
  simpa using h'

/-- Canonical equivalence between normalized Fibonacci polyominoes and valid column-height lists
satisfying `IsFibHeights`. -/
def FibonacciPolyomino.heightsEquiv : FibonacciPolyomino ≃ { h : List ℕ // IsFibHeights h } where
  toFun P := ⟨P.heights, P.isFibHeights_heights⟩
  invFun h := ofHeights h.1 h.2
  left_inv P := P.ofHeights_heights
  right_inv h := Subtype.ext (FibonacciPolyomino.heights_ofHeights h.1 h.2)

@[simp, grind =] lemma FibonacciPolyomino.heightsEquiv_apply (P : FibonacciPolyomino) :
    FibonacciPolyomino.heightsEquiv P = ⟨P.heights, P.isFibHeights_heights⟩ := rfl

@[simp, grind =] lemma FibonacciPolyomino.heightsEquiv_symm_apply
    (h : { h : List ℕ // IsFibHeights h }) :
    FibonacciPolyomino.heightsEquiv.symm h = ofHeights h.1 h.2 := rfl

/-- Default single-cell Fibonacci polyomino. -/
instance : Inhabited FibonacciPolyomino where
  default := FibonacciPolyomino.ofHeights [1] (by decide)

/-- There exist distinct normalized Fibonacci polyominoes (`FibonacciPolyomino` is nontrivial). -/
instance : Nontrivial FibonacciPolyomino where
  exists_pair_ne :=
    ⟨FibonacciPolyomino.ofHeights [2] (by decide),
      FibonacciPolyomino.ofHeights [2, 1] (by decide),
      fun h ↦ by have hlen := congrArg FibonacciPolyomino.numCols h; simp at hlen⟩

end ColumnHeights

end Papers.arxiv_2609_30097
