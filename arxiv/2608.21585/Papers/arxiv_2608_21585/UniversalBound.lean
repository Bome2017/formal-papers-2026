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

public import PaperLib.Combinatorics.StructuralDecomposition.BalancedFourColor
public import Papers.arxiv_2608_21585.Bounds

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Universal Discrepancy Bound and the Asayama--Matsumoto Conjecture

Formalizes the universal polychromatic discrepancy bound $\mathrm{disc}(T) \le B(n) =
n - 2 \lceil n / 3 \rceil \le \lfloor n / 3 \rfloor$ and its consequence $\mathrm{disc}(T) \le
n / 3$ (the Asayama--Matsumoto conjecture) for all plane triangulations on $n \ge 3$ vertices, by
applying `twoPlusTwoMerge` to a balanced proper $4$-coloring from
`SimpleGraph.IsWagnerPlanar.exists_balanced_coloring_four`:

1. **Planar-rotation formulation (`SimpleGraph.PlanarRotation`)**:
   existence of a polychromatic Boolean coloring with discrepancy at most `baselineBound`,
   nonemptiness of `rotationDiscrepancySet`, `rotationDiscrepancy ≤ baselineBound n ≤ n / 3`,
   the exact `ℤ`-cast bound, real and `ℤ`-floor forms, and the `ℕ∞` bound.
2. **Genus-`0` closed 2-cell surface-embedding formulation (`SimpleGraph.SurfaceEmbedding`)**:
   automatic vertex lower bound `3 ≤ Fintype.card V` for any triangulated closed 2-cell surface
   embedding (`three_le_card_of_forall_sides_eq_three`), together with existence, nonemptiness,
   `ℕ`, exact `ℤ`-cast, `ℝ`, `ℤ`-floor, and `ℕ∞` bounds.
3. **Triangle-polychromatic planar graph formulation (`IsTrianglePolychromatic`)**:
   the stronger bound covering all `3`-cliques simultaneously on every finite Wagner-planar or
   topologically planar graph on at least `3` vertices.
4. **Joint non-vacuity on plane triangulations**:
   constructive existence of genuine strong orientable genus-`0` surface triangulations satisfying
   all universal-bound hypotheses for every order $n \ge 3$.

## Main declarations

* `Papers.arxiv_2608_21585.rotation_exists_polychromatic_le_baselineBound`,
  `Papers.arxiv_2608_21585.rotationDiscrepancySet_nonempty`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_le_baselineBound`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_cast_int_le_universal`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_cast_le_div_three`,
  `Papers.arxiv_2608_21585.enatRotationDiscrepancy_le_baselineBound`.
* `Papers.arxiv_2608_21585.three_le_card_of_forall_sides_eq_three`,
  `Papers.arxiv_2608_21585.surface_exists_polychromatic_le_baselineBound`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancySet_nonempty`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_le_baselineBound`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_cast_int_le_universal`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_cast_le_div_three`,
  `Papers.arxiv_2608_21585.enatSurfaceDiscrepancy_le_baselineBound`.
* `Papers.arxiv_2608_21585.wagnerPlanar_exists_polychromatic_le_baselineBound`,
  `Papers.arxiv_2608_21585.topologicallyPlanar_exists_polychromatic_le_baselineBound`,
  `Papers.arxiv_2608_21585.exists_triangulation_attaining_universal_hypotheses`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`),
Section 1 and Section 2.

## Formalization Notes

None.
-/

public section

universe u w

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Planar-Rotation Formulation -/

section PlanarRotationUniversal

/-- Every connected finite simple graph on `3 ≤ Fintype.card V` vertices equipped with a
triangular planar rotation `P` admits a `P`-polychromatic Boolean vertex coloring of discrepancy
at most `baselineBound (Fintype.card V)`. -/
theorem rotation_exists_polychromatic_le_baselineBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    ∃ c : V → Bool, IsRotationPolychromatic P c ∧
      coloringDiscrepancy c ≤ baselineBound (Fintype.card V) := by
  obtain ⟨d₀, -, -, -⟩ :=
    hP.exists_triangular_face_dart hconn (by rwa [Nat.card_eq_fintype_card])
  have hW : G.IsWagnerPlanar := P.isWagnerPlanar hconn ⟨d₀⟩
  obtain ⟨χ, hanti, hlt, -, -, -⟩ := hW.exists_balanced_coloring_four hn
  exact ⟨twoPlusTwoMerge χ,
    (isTrianglePolychromatic_twoPlusTwoMerge χ).rotation hP,
    (twoPlusTwoMerge_bounds χ hanti hlt).2.2.2.2⟩

/-- Nonemptiness of `rotationDiscrepancySet P` for any triangular planar rotation `P` on
a connected finite graph with `3 ≤ Fintype.card V`, ensuring `rotationDiscrepancy P`
avoids the totalized `0` fallback of `sInf`. -/
theorem rotationDiscrepancySet_nonempty
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    (rotationDiscrepancySet P).Nonempty := by
  obtain ⟨c, hc, -⟩ := rotation_exists_polychromatic_le_baselineBound hconn hP hn
  exact rotationDiscrepancySet_nonempty_iff.mpr ⟨c, hc⟩

/-- Universal discrepancy bound for triangular planar rotations: for any connected finite simple
graph on `n = Fintype.card V ≥ 3` vertices with triangular planar rotation `P`,
`rotationDiscrepancy P ≤ baselineBound n ∧ baselineBound n ≤ n / 3`. -/
theorem rotationDiscrepancy_le_baselineBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    rotationDiscrepancy P ≤ baselineBound (Fintype.card V) ∧
      baselineBound (Fintype.card V) ≤ Fintype.card V / 3 := by
  obtain ⟨c, hc, hle⟩ := rotation_exists_polychromatic_le_baselineBound hconn hP hn
  exact ⟨(rotationDiscrepancy_le_of_isPolychromatic hc).trans hle,
    baselineBound_le_div_three (Fintype.card V)⟩

/-- Exact integer-ceiling and integer-floor form of the universal discrepancy bound for triangular
planar rotations: `(rotationDiscrepancy P : ℤ) ≤ n - 2 * ⌈(n : ℝ) / 3⌉ ≤ ⌊(n : ℝ) / 3⌋` for
`n = Fintype.card V ≥ 3`. -/
theorem rotationDiscrepancy_cast_int_le_universal
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    (rotationDiscrepancy P : ℤ) ≤
        (Fintype.card V : ℤ) - 2 * ⌈(Fintype.card V : ℝ) / 3⌉ ∧
      (Fintype.card V : ℤ) - 2 * ⌈(Fintype.card V : ℝ) / 3⌉ ≤
        ⌊(Fintype.card V : ℝ) / 3⌋ := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  rw [← baselineBound_cast_int_eq hn2]
  exact ⟨Nat.cast_le.mpr (rotationDiscrepancy_le_baselineBound hconn hP hn).1,
    baselineBound_le_floor_div_three hn2⟩

/-- Real and integer-floor forms of the discrepancy bound for triangular planar rotations:
`(rotationDiscrepancy P : ℝ) ≤ (Fintype.card V : ℝ) / 3` and
`(rotationDiscrepancy P : ℤ) ≤ ⌊(Fintype.card V : ℝ) / 3⌋`. -/
theorem rotationDiscrepancy_cast_le_div_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    (rotationDiscrepancy P : ℝ) ≤ (Fintype.card V : ℝ) / 3 ∧
      (rotationDiscrepancy P : ℤ) ≤ ⌊(Fintype.card V : ℝ) / 3⌋ := by
  have hbase := (rotationDiscrepancy_le_baselineBound hconn hP hn).1
  have hn2 : 2 ≤ Fintype.card V := by omega
  exact ⟨(Nat.cast_le.mpr hbase).trans (baselineBound_cast_le_div_three hn2),
    (Nat.cast_le.mpr hbase).trans (baselineBound_le_floor_div_three hn2)⟩

/-- Extended-natural discrepancy bound for triangular planar rotations:
`enatRotationDiscrepancy P ≤ (baselineBound (Fintype.card V) : ℕ∞)`. -/
theorem enatRotationDiscrepancy_le_baselineBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} {P : G.PlanarRotation}
    (hconn : G.Connected) (hP : P.IsTriangularRotation) (hn : 3 ≤ Fintype.card V) :
    enatRotationDiscrepancy P ≤ (baselineBound (Fintype.card V) : ℕ∞) := by
  rw [enatRotationDiscrepancy_eq_coe_of_nonempty (rotationDiscrepancySet_nonempty hconn hP hn)]
  exact Nat.cast_le.mpr (rotationDiscrepancy_le_baselineBound hconn hP hn).1

end PlanarRotationUniversal

/-! ### 2. Genus-Zero Closed 2-Cell Surface-Embedding Formulation -/

section SurfaceEmbeddingUniversal

/-- Every closed 2-cell surface embedding whose faces all have length `3` has at least `3`
vertices. -/
theorem three_le_card_of_forall_sides_eq_three
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) :
    3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := Φ.graph_connected.nonempty
  obtain ⟨-, hconn, -⟩ :=
    (Φ.toSurfaceModel.hasSurfaceLink_iff v).mp (Φ.toSurfaceModel.hasSurfaceLink v)
  obtain ⟨⟨⟨e, _⟩⟩, -⟩ := (Φ.toSurfaceModel.vertexLink v).connected_iff.mp hconn
  obtain ⟨⟨f, _⟩, -⟩ := Φ.toSurfaceModel.exists_outgoing_eq e
  have hinj : Function.Injective (Φ.faceVertex f) :=
    (Φ.isStrong_iff.mp (Φ.isStrong_of_forall_sides_eq_three htri) f).2
  have hle : Fintype.card (Fin (Φ.sides f)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective (Φ.faceVertex f) hinj
  rwa [Fintype.card_fin, htri f] at hle

/-- Every genus-`0` closed 2-cell surface embedding `Φ` on `3 ≤ Fintype.card V` vertices whose
faces are all triangles admits a `Φ`-polychromatic Boolean vertex coloring of discrepancy at most
`baselineBound (Fintype.card V)`. -/
theorem surface_exists_polychromatic_le_baselineBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧
      coloringDiscrepancy c ≤ baselineBound (Fintype.card V) := by
  obtain ⟨c, hc, hle⟩ := rotation_exists_polychromatic_le_baselineBound
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn
  exact ⟨c, (isSurfacePolychromatic_toPlanarRotation_iff Φ hg htri c).mp hc, hle⟩

/-- Nonemptiness of `surfaceDiscrepancySet Φ` for any genus-`0` triangulated closed
2-cell surface embedding `Φ` on `3 ≤ Fintype.card V` vertices. -/
theorem surfaceDiscrepancySet_nonempty
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    (surfaceDiscrepancySet Φ).Nonempty := by
  rw [← surfaceDiscrepancySet_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancySet_nonempty
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

/-- Universal discrepancy bound for genus-`0` triangulated closed 2-cell surface embeddings:
`surfaceDiscrepancy Φ ≤ baselineBound n ∧ baselineBound n ≤ n / 3` where
`n = Fintype.card V ≥ 3`. -/
theorem surfaceDiscrepancy_le_baselineBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    surfaceDiscrepancy Φ ≤ baselineBound (Fintype.card V) ∧
      baselineBound (Fintype.card V) ≤ Fintype.card V / 3 := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_le_baselineBound
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

/-- Exact integer-ceiling and integer-floor form of the universal discrepancy bound for genus-`0`
triangulated closed 2-cell surface embeddings:
`(surfaceDiscrepancy Φ : ℤ) ≤ n - 2 * ⌈(n : ℝ) / 3⌉ ≤ ⌊(n : ℝ) / 3⌋` for
`n = Fintype.card V ≥ 3`. -/
theorem surfaceDiscrepancy_cast_int_le_universal
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    (surfaceDiscrepancy Φ : ℤ) ≤
        (Fintype.card V : ℤ) - 2 * ⌈(Fintype.card V : ℝ) / 3⌉ ∧
      (Fintype.card V : ℤ) - 2 * ⌈(Fintype.card V : ℝ) / 3⌉ ≤
        ⌊(Fintype.card V : ℝ) / 3⌋ := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_cast_int_le_universal
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

/-- Real and integer-floor forms of the discrepancy bound for genus-`0` triangulated closed
2-cell surface embeddings: `(surfaceDiscrepancy Φ : ℝ) ≤ (Fintype.card V : ℝ) / 3` and
`(surfaceDiscrepancy Φ : ℤ) ≤ ⌊(Fintype.card V : ℝ) / 3⌋`. -/
theorem surfaceDiscrepancy_cast_le_div_three
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    (surfaceDiscrepancy Φ : ℝ) ≤ (Fintype.card V : ℝ) / 3 ∧
      (surfaceDiscrepancy Φ : ℤ) ≤ ⌊(Fintype.card V : ℝ) / 3⌋ := by
  rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact rotationDiscrepancy_cast_le_div_three
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

/-- Extended-natural discrepancy bound for genus-`0` triangulated closed 2-cell surface
embeddings: `enatSurfaceDiscrepancy Φ ≤ (baselineBound (Fintype.card V) : ℕ∞)`. -/
theorem enatSurfaceDiscrepancy_le_baselineBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3) (hn : 3 ≤ Fintype.card V) :
    enatSurfaceDiscrepancy Φ ≤ (baselineBound (Fintype.card V) : ℕ∞) := by
  rw [← enatSurfaceDiscrepancy_toPlanarRotation Φ hg htri]
  exact enatRotationDiscrepancy_le_baselineBound
    Φ.graph_connected (Φ.isTriangularRotation_toPlanarRotation hg htri) hn

end SurfaceEmbeddingUniversal

/-! ### 3. Triangle-Polychromatic Planar Graph Formulation -/

section TrianglePolychromaticUniversal

/-- Every finite Wagner-planar simple graph on `n = Fintype.card V ≥ 3` vertices admits a
triangle-polychromatic Boolean vertex coloring (meeting both `true` and `false` on every
`3`-clique of `G`) with discrepancy at most `baselineBound n`. -/
theorem wagnerPlanar_exists_polychromatic_le_baselineBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar)
    (hn : 3 ≤ Fintype.card V) :
    ∃ c : V → Bool,
      IsTrianglePolychromatic G c ∧ coloringDiscrepancy c ≤ baselineBound (Fintype.card V) := by
  obtain ⟨χ, hanti, hlt, -, -, -⟩ := hG.exists_balanced_coloring_four hn
  exact ⟨twoPlusTwoMerge χ, isTrianglePolychromatic_twoPlusTwoMerge χ,
    (twoPlusTwoMerge_bounds χ hanti hlt).2.2.2.2⟩

/-- Every finite topologically planar simple graph on `n = Fintype.card V ≥ 3` vertices admits
a triangle-polychromatic Boolean vertex coloring (meeting both `true` and `false` on every
`3`-clique of `G`) with discrepancy at most `baselineBound n`. -/
theorem topologicallyPlanar_exists_polychromatic_le_baselineBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hn : 3 ≤ Fintype.card V) :
    ∃ c : V → Bool,
      IsTrianglePolychromatic G c ∧ coloringDiscrepancy c ≤ baselineBound (Fintype.card V) :=
  wagnerPlanar_exists_polychromatic_le_baselineBound
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG) hn

end TrianglePolychromaticUniversal

/-! ### 4. Joint Non-Vacuity on Plane Triangulations -/

section NonVacuity

/-- Joint non-vacuity check: for every `n ≥ 3`, there exists a connected topologically planar
simple graph `G` on `Fin n` and an orientable strong genus-`0` closed 2-cell surface triangulation
`Φ : G.SurfaceEmbedding.{0, 0}` with `Φ.sides f = 3` for all faces `f`, nonempty
`surfaceDiscrepancySet Φ`, and `surfaceDiscrepancy Φ ≤ baselineBound n`. -/
theorem exists_triangulation_attaining_universal_hypotheses :
    ∀ n ≥ 3, ∃ (G : SimpleGraph (Fin n)) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsTopologicallyPlanar ∧ (4 ≤ n → G.IsVertexConnected 3) ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        (surfaceDiscrepancySet Φ).Nonempty ∧ surfaceDiscrepancy Φ ≤ baselineBound n := by
  intro n hn
  obtain ⟨G, P, hconn, hP, htop, -, h3⟩ := exists_triangulation_planarRotation hn
  obtain ⟨d₀, -, -, -⟩ := hP.exists_triangular_face_dart hconn (by rw [Nat.card_fin]; exact hn)
  let Φ : G.SurfaceEmbedding.{0, 0} := P.toSurfaceEmbedding hconn ⟨d₀⟩
  have ho : Φ.IsOrientable := P.isOrientable_toSurfaceEmbedding hconn ⟨d₀⟩
  have hg : Φ.genus = 0 := P.genus_toSurfaceEmbedding hconn ⟨d₀⟩
  have hstrong : Φ.IsStrong := P.isStrong_toSurfaceEmbedding hP hconn ⟨d₀⟩
  have htri : ∀ f : Φ.Face, Φ.sides f = 3 := P.sides_toSurfaceEmbedding_eq_three hP hconn ⟨d₀⟩
  have hcard : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hne : (surfaceDiscrepancySet Φ).Nonempty :=
    surfaceDiscrepancySet_nonempty Φ hg htri hcard
  have hbd : surfaceDiscrepancy Φ ≤ baselineBound n := by
    simpa [Fintype.card_fin] using (surfaceDiscrepancy_le_baselineBound Φ hg htri hcard).1
  exact ⟨G, Φ, hconn, htop, h3, ho, hg, hstrong, htri, hne, hbd⟩

end NonVacuity

end Papers.arxiv_2608_21585
