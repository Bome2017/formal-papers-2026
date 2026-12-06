module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Tommaso Cremaschi, "The
   Asayama-Matsumoto conjecture and a refined discrepancy bound", arXiv:2608.21585,
   https://arxiv.org/abs/2608.21585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21585.ModSixFiveConjecture
public import Papers.arxiv_2608_21585.UniversalBound

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Parity Invariance and Exact Small-Order Discrepancies ($3 \le n \le 12$)

Establishes universal parity invariance of polychromatic discrepancy, exact discrepancy values for
all sphere triangulations of orders $3 \le n \le 9$, the `{0, 2}` dichotomy at $n \in \{10, 12\}$,
and the `{1, 3}` dichotomy at the first open order $n = 11$:

1. **Parity invariance and odd-order lower bound**:
   `rotationDiscrepancy_mod_two_eq`, `surfaceDiscrepancy_mod_two_eq`,
   `one_le_rotationDiscrepancy_of_odd`, and `one_le_surfaceDiscrepancy_of_odd`.
2. **Exact small-order discrepancies ($3 \le n \le 9$)**:
   every sphere triangulation has discrepancy `0` for $n \in \{4, 6, 8\}$
   (`rotationDiscrepancy_eq_zero_of_card`, `surfaceDiscrepancy_eq_zero_of_card`) and `1` for
   $n \in \{3, 5, 7, 9\}$ (`rotationDiscrepancy_eq_one_of_card`,
   `surfaceDiscrepancy_eq_one_of_card`).
3. **Dichotomies at $n \in \{10, 12\}$ and at $n = 11$**:
   every sphere triangulation of order $10$ or $12$ has discrepancy in `{0, 2}`
   (`rotationDiscrepancy_eq_zero_or_two_of_card`, `surfaceDiscrepancy_eq_zero_or_two_of_card`),
   while every sphere triangulation of order $11$ has discrepancy in `{1, 3}`
   (`rotationDiscrepancy_eq_one_or_three_of_eleven`,
   `surfaceDiscrepancy_eq_one_or_three_of_eleven`), attaining `1` universally if and only if
   `RefinedDiscrepancyModSixFiveAt 11` (`forall_surfaceDiscrepancy_eleven_eq_one_iff`,
   `forall_surfaceDiscrepancy_eq_one_of_eleven_iff`,
   `forall_rotationDiscrepancy_eq_one_of_eleven_iff`).

## Main declarations

* `Papers.arxiv_2608_21585.rotationDiscrepancy_mod_two_eq`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_mod_two_eq`,
  `Papers.arxiv_2608_21585.one_le_rotationDiscrepancy_of_odd`,
  `Papers.arxiv_2608_21585.one_le_surfaceDiscrepancy_of_odd`.
* `Papers.arxiv_2608_21585.rotationDiscrepancy_eq_zero_of_card`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_eq_zero_of_card`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_eq_one_of_card`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_eq_one_of_card`.
* `Papers.arxiv_2608_21585.rotationDiscrepancy_eq_zero_or_two_of_card`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_eq_zero_or_two_of_card`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_eq_one_or_three_of_eleven`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_eq_one_or_three_of_eleven`,
  `Papers.arxiv_2608_21585.forall_surfaceDiscrepancy_eleven_eq_one_iff`,
  `Papers.arxiv_2608_21585.forall_surfaceDiscrepancy_eq_one_of_eleven_iff`,
  `Papers.arxiv_2608_21585.forall_rotationDiscrepancy_eq_one_of_eleven_iff`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`),
Section 3 (`\label{tab:census}`, lines 322--359).

## Formalization Notes

None.
-/

public section

universe u w

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Parity Invariance and Odd-Order Lower Bound -/

section Parity

/-- For any connected finite graph on at least `3` vertices with a triangular planar rotation `P`,
`rotationDiscrepancy P` has the same parity as `Fintype.card V`. -/
theorem rotationDiscrepancy_mod_two_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    rotationDiscrepancy P % 2 = Fintype.card V % 2 := by
  obtain ⟨c, -, hdisc⟩ := exists_isRotationPolychromatic_eq_discrepancy
    (rotationDiscrepancySet_nonempty hconn hP hn)
  rw [← hdisc]
  exact coloringDiscrepancy_mod_two_eq c

/-- For any genus-`0` triangulated closed 2-cell surface embedding `Φ` on at least `3` vertices,
`surfaceDiscrepancy Φ` has the same parity as `Fintype.card V`. -/
theorem surfaceDiscrepancy_mod_two_eq {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    surfaceDiscrepancy Φ % 2 = Fintype.card V % 2 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_mod_two_eq
    (Φ.toPlanarRotation hg) Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

/-- For any connected triangular planar rotation `P` on an odd number `n ≥ 3` of vertices,
`1 ≤ rotationDiscrepancy P`. -/
theorem one_le_rotationDiscrepancy_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) (hodd : Fintype.card V % 2 = 1) :
    1 ≤ rotationDiscrepancy P := by
  have hmod := rotationDiscrepancy_mod_two_eq P hconn hP hn
  omega

/-- For any genus-`0` triangulated closed 2-cell surface embedding `Φ` on an odd number `n ≥ 3`
of vertices, `1 ≤ surfaceDiscrepancy Φ`. -/
theorem one_le_surfaceDiscrepancy_of_odd {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V)
    (hodd : Fintype.card V % 2 = 1) :
    1 ≤ surfaceDiscrepancy Φ := by
  have hmod := surfaceDiscrepancy_mod_two_eq Φ hg htri hn
  omega

end Parity

/-! ### 2. Small-Order Exact Discrepancies and Dichotomies at $n \in \{10, 11, 12\}$ -/

section SmallOrders

/-- Every connected triangular planar rotation on `4`, `6`, or `8` vertices has polychromatic
discrepancy `0`. -/
theorem rotationDiscrepancy_eq_zero_of_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation)
    (hcard : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8) :
    rotationDiscrepancy P = 0 := by
  rcases hcard with h4 | h6 | h8
  · have hle := (rotationDiscrepancy_le_baselineBound hconn hP (by omega)).1
    rw [h4, baselineBound_eq] at hle
    omega
  · have hle := rotationDiscrepancy_le_refinedBound P hconn hP (by omega) (by omega)
    rw [h6, refinedBound_eq] at hle
    omega
  · have hle := rotationDiscrepancy_le_refinedBound P hconn hP (by omega) (by omega)
    rw [h8, refinedBound_eq] at hle
    omega

/-- Every genus-`0` triangulated closed 2-cell surface embedding on `4`, `6`, or `8` vertices has
polychromatic discrepancy `0`. -/
theorem surfaceDiscrepancy_eq_zero_of_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hcard : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8) :
    surfaceDiscrepancy Φ = 0 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_eq_zero_of_card
    (Φ.toPlanarRotation hg) Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri)
    hcard

/-- Every connected triangular planar rotation on `3`, `5`, `7`, or `9` vertices has polychromatic
discrepancy `1`. -/
theorem rotationDiscrepancy_eq_one_of_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation)
    (hcard : Fintype.card V = 3 ∨ Fintype.card V = 5 ∨
      Fintype.card V = 7 ∨ Fintype.card V = 9) :
    rotationDiscrepancy P = 1 := by
  have hlo : 1 ≤ rotationDiscrepancy P :=
    one_le_rotationDiscrepancy_of_odd P hconn hP (by omega) (by omega)
  rcases hcard with h3 | h5 | h7 | h9
  · have hle := (rotationDiscrepancy_le_baselineBound hconn hP (by omega)).1
    rw [h3, baselineBound_eq] at hle
    omega
  · have hle := (rotationDiscrepancy_le_baselineBound hconn hP (by omega)).1
    rw [h5, baselineBound_eq] at hle
    omega
  · have hle := rotationDiscrepancy_le_refinedBound P hconn hP (by omega) (by omega)
    rw [h7, refinedBound_eq] at hle
    omega
  · have hle := rotationDiscrepancy_le_refinedBound P hconn hP (by omega) (by omega)
    rw [h9, refinedBound_eq] at hle
    omega

/-- Every genus-`0` triangulated closed 2-cell surface embedding on `3`, `5`, `7`, or `9` vertices
has polychromatic discrepancy `1`. -/
theorem surfaceDiscrepancy_eq_one_of_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hcard : Fintype.card V = 3 ∨ Fintype.card V = 5 ∨
      Fintype.card V = 7 ∨ Fintype.card V = 9) :
    surfaceDiscrepancy Φ = 1 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_eq_one_of_card
    (Φ.toPlanarRotation hg) Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri)
    hcard

/-- Every connected triangular planar rotation on `10` or `12` vertices has polychromatic
discrepancy either `0` or `2`. -/
theorem rotationDiscrepancy_eq_zero_or_two_of_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation) (hcard : Fintype.card V = 10 ∨ Fintype.card V = 12) :
    rotationDiscrepancy P = 0 ∨ rotationDiscrepancy P = 2 := by
  have hmod := rotationDiscrepancy_mod_two_eq P hconn hP (by omega)
  have hle := rotationDiscrepancy_le_refinedBound P hconn hP (by omega) (by omega)
  rcases hcard with h10 | h12
  · rw [h10, refinedBound_eq] at hle
    omega
  · rw [h12, refinedBound_eq] at hle
    omega

/-- Every genus-`0` triangulated closed 2-cell surface embedding on `10` or `12` vertices has
polychromatic discrepancy either `0` or `2`. -/
theorem surfaceDiscrepancy_eq_zero_or_two_of_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hcard : Fintype.card V = 10 ∨ Fintype.card V = 12) :
    surfaceDiscrepancy Φ = 0 ∨ surfaceDiscrepancy Φ = 2 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_eq_zero_or_two_of_card
    (Φ.toPlanarRotation hg) Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri)
    hcard

/-- Every connected triangular planar rotation on `11` vertices has polychromatic discrepancy
either `1` or `3`. -/
theorem rotationDiscrepancy_eq_one_or_three_of_eleven {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : G.PlanarRotation) (hconn : G.Connected)
    (hP : P.IsTriangularRotation) (hcard : Fintype.card V = 11) :
    rotationDiscrepancy P = 1 ∨ rotationDiscrepancy P = 3 := by
  have hmod := rotationDiscrepancy_mod_two_eq P hconn hP (by omega)
  have hle := (rotationDiscrepancy_le_baselineBound hconn hP (by omega)).1
  rw [hcard, baselineBound_eq] at hle
  omega

/-- Every genus-`0` triangulated closed 2-cell surface embedding on `11` vertices has polychromatic
discrepancy either `1` or `3`. -/
theorem surfaceDiscrepancy_eq_one_or_three_of_eleven {V : Type u} [Fintype V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hcard : Fintype.card V = 11) :
    surfaceDiscrepancy Φ = 1 ∨ surfaceDiscrepancy Φ = 3 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_eq_one_or_three_of_eleven
    (Φ.toPlanarRotation hg) Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri)
    hcard

/-- Every genus-`0` surface triangulation on `Fin 11` has polychromatic discrepancy `1` if and
only if `RefinedDiscrepancyModSixFiveAt 11`. -/
theorem forall_surfaceDiscrepancy_eleven_eq_one_iff :
    (∀ (G : SimpleGraph (Fin 11)) (Φ : G.SurfaceEmbedding.{0, 0}),
      Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) → surfaceDiscrepancy Φ = 1) ↔
      RefinedDiscrepancyModSixFiveAt 11 := by
  rw [refinedDiscrepancyModSixFiveAt_iff]
  have hrb : refinedBound 11 = 1 := by rw [refinedBound_eq]
  rw [hrb]
  refine ⟨fun h G Φ hg htri ↦ le_of_eq (h G Φ hg htri), fun h G Φ hg htri ↦ ?_⟩
  have hle := h G Φ hg htri
  have hlo := one_le_surfaceDiscrepancy_of_odd Φ hg htri
    (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin])
  omega

/-- Universe-polymorphic equivalence at `n = 11`: every genus-`0` closed 2-cell surface
triangulation on `11` vertices has polychromatic discrepancy `1` if and only if
`RefinedDiscrepancyModSixFiveAt 11`. -/
theorem forall_surfaceDiscrepancy_eq_one_of_eleven_iff :
    (∀ (V : Type u) [Fintype V], Fintype.card V = 11 →
      ∀ (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{u, w}),
        Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) → surfaceDiscrepancy Φ = 1) ↔
      RefinedDiscrepancyModSixFiveAt 11 := by
  rw [refinedDiscrepancyModSixFiveAt_iff_fintype.{u, w}]
  have hrb : refinedBound 11 = 1 := by rw [refinedBound_eq]
  rw [hrb]
  refine ⟨fun h V _ hcard G Φ hg htri ↦ le_of_eq (h V hcard G Φ hg htri),
    fun h V _ hcard G Φ hg htri ↦ ?_⟩
  have hle := h V hcard G Φ hg htri
  have hlo := one_le_surfaceDiscrepancy_of_odd Φ hg htri (by omega) (by omega)
  omega

/-- Universe-polymorphic planar-rotation equivalence at `n = 11`: every connected triangular planar
rotation on `11` vertices has polychromatic discrepancy `1` if and only if
`RefinedDiscrepancyModSixFiveAt 11`. -/
theorem forall_rotationDiscrepancy_eq_one_of_eleven_iff :
    (∀ (V : Type u) [Fintype V], Fintype.card V = 11 →
      ∀ (G : SimpleGraph V) (P : G.PlanarRotation),
        G.Connected → P.IsTriangularRotation → rotationDiscrepancy P = 1) ↔
      RefinedDiscrepancyModSixFiveAt 11 := by
  rw [← forall_surfaceDiscrepancy_eq_one_of_eleven_iff.{u, u}]
  constructor
  · intro h V _ hcard G Φ hg htri
    rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
    exact h V hcard G (Φ.toPlanarRotation hg) Φ.graph_connected
      (Φ.isTriangularRotation_toPlanarRotation hg htri)
  · intro h V _ hcard G P hconn hP
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
    let hne : Nonempty G.Dart := ⟨⟨(u, v), hadj⟩⟩
    rw [← rotationDiscrepancy_toSurfaceEmbedding P hP hconn hne]
    exact h V hcard G (P.toSurfaceEmbedding hconn hne)
      (P.genus_toSurfaceEmbedding hconn hne)
      (P.sides_toSurfaceEmbedding_eq_three hP hconn hne)

end SmallOrders

end Papers.arxiv_2608_21585
