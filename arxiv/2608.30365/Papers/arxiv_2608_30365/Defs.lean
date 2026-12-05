module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Hiyoshi, "Continuity of the magnitude
   for finite metric spaces with nonnegative weightings", arXiv:2608.30365,
   https://arxiv.org/abs/2608.30365. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricMagnitude.Ultrametric
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Finite Metric Spaces with Nonnegative Weightings and Graph Carriers

Foundational definitions and carrier constructions for Yuki Hiyoshi, *Continuity of the magnitude
for finite metric spaces with nonnegative weightings* (`arXiv:2608.30365`): the metric space
`FMetNonneg` of isometry classes of nonempty finite metric spaces admitting a nonnegative
unit-scale weighting, the embedding of nonempty finite ultrametric spaces into `FMetNonneg`
together with magnitude bounds and a concrete two-point ultrametric witness, and the scaled
connected graph metric carrier `ScaledGraph`.

## Main declarations

* `IsFMetNonneg`, `isFMetNonneg_def`, `isFMetNonneg_iff`, `FMetNonneg`, `fMetNonneg_ext`,
  `instMetricSpaceFMetNonneg`, `dist_fMetNonneg_eq`, `toFMetNonneg`, `FMetNonneg.mag`,
  `mag_toFMetNonneg`, `dist_toFMetNonneg`, `one_le_mag`, `mag_pos`, `toFMetNonneg_eq_iff`.
* `ultrametric_hasNonnegWeighting`, `ultrametricToFMetNonneg`,
  `ultrametricToFMetNonneg_mag_bounds`, `twoPointUltrametricFMet`.
* `ScaledGraph`, `scaledGraphEquiv`, `instDecidableEqScaledGraph`, `instFintypeScaledGraph`,
  `instNonemptyScaledGraph`, `instMetricSpaceScaledGraph`, `scaledGraph_dist_eq`.

## Source correspondence

* Formalizes the definition of $\mathrm{FMet}_{\ge 0}$, the ultrametric membership and magnitude
  bounds example, and the scaled connected graph metric space construction from
  `arXiv:2608.30365`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_30365

/-! ### The metric space $\mathrm{FMet}_{\ge 0}$ -/

section FMetNonneg

/-- A point `p` in Gromov--Hausdorff space represents a finite metric space admitting a
nonnegative unit-scale weighting. -/
def IsFMetNonneg (p : GromovHausdorff.GHSpace) : Prop :=
  Finite p.Rep ∧ ∀ [Fintype p.Rep], Metric.HasNonnegWeighting (Finset.univ : Finset p.Rep)

/-- Definitional unfolding of `IsFMetNonneg`. -/
lemma isFMetNonneg_def (p : GromovHausdorff.GHSpace) :
    IsFMetNonneg p ↔
      Finite p.Rep ∧ ∀ [Fintype p.Rep], Metric.HasNonnegWeighting (Finset.univ : Finset p.Rep) :=
  Iff.rfl

/-- Characterization of `IsFMetNonneg`. -/
@[simp, grind =]
lemma isFMetNonneg_iff (p : GromovHausdorff.GHSpace) :
    IsFMetNonneg p ↔
      Finite p.Rep ∧ ∀ [Fintype p.Rep], Metric.HasNonnegWeighting (Finset.univ : Finset p.Rep) :=
  Iff.rfl

/-- The metric space of isometry classes of nonempty finite metric spaces admitting a nonnegative
unit-scale weighting, realized as a subtype of `GromovHausdorff.GHSpace`. -/
def FMetNonneg : Type :=
  { p : GromovHausdorff.GHSpace // IsFMetNonneg p }

/-- Extensionality for `FMetNonneg`: two spaces are equal if their underlying points in
`GromovHausdorff.GHSpace` coincide. -/
@[ext]
theorem fMetNonneg_ext {X Y : FMetNonneg} (h : X.1 = Y.1) : X = Y :=
  Subtype.ext h

/-- The Gromov--Hausdorff metric space structure on `FMetNonneg`. -/
noncomputable instance instMetricSpaceFMetNonneg : MetricSpace FMetNonneg :=
  Subtype.metricSpace

/-- Distance in `FMetNonneg` equals the Gromov--Hausdorff distance between the canonical
representatives. -/
theorem dist_fMetNonneg_eq (X Y : FMetNonneg) :
    dist X Y = GromovHausdorff.ghDist X.1.Rep Y.1.Rep :=
  (Subtype.dist_eq X Y).trans (GromovHausdorff.dist_ghDist X.1 Y.1)

private lemma exists_isometryEquiv_toGHSpace_rep (X : Type*) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : Nonempty ((GromovHausdorff.toGHSpace X).Rep ≃ᵢ X) :=
  GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (GromovHausdorff.GHSpace.toGHSpace_rep (GromovHausdorff.toGHSpace X))

/-- Embed a nonempty finite metric space admitting a nonnegative unit-scale weighting into
`FMetNonneg`. -/
noncomputable def toFMetNonneg (X : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    (hX : Metric.HasNonnegWeighting (Finset.univ : Finset X)) : FMetNonneg :=
  ⟨GromovHausdorff.toGHSpace X, by
    obtain ⟨e⟩ := exists_isometryEquiv_toGHSpace_rep X
    exact ⟨Finite.of_equiv X e.symm.toEquiv, e.hasNonnegWeighting_univ_iff.mpr hX⟩⟩

/-- Unit-scale magnitude of a space `X : FMetNonneg`, evaluated on its canonical representative
`X.1.Rep`. -/
noncomputable def FMetNonneg.mag (X : FMetNonneg) : ℝ :=
  let _ : Finite X.1.Rep := X.2.1
  let _ : Fintype X.1.Rep := Fintype.ofFinite X.1.Rep
  Metric.finiteMag (Finset.univ : Finset X.1.Rep)

/-- For any nonempty finite metric space `X` with a nonnegative weighting, `(toFMetNonneg X hX).mag`
equals `Metric.finiteMag (Finset.univ : Finset X)`. -/
theorem mag_toFMetNonneg (X : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    (hX : Metric.HasNonnegWeighting (Finset.univ : Finset X)) :
    (toFMetNonneg X hX).mag = Metric.finiteMag (Finset.univ : Finset X) := by
  obtain ⟨e⟩ := exists_isometryEquiv_toGHSpace_rep X
  let _ : Finite (GromovHausdorff.toGHSpace X).Rep := Finite.of_equiv X e.symm.toEquiv
  let _ : Fintype (GromovHausdorff.toGHSpace X).Rep :=
    Fintype.ofFinite (GromovHausdorff.toGHSpace X).Rep
  exact e.finiteMag_univ_eq

/-- The distance between `toFMetNonneg X hX` and `toFMetNonneg Y hY` equals the Gromov--Hausdorff
distance between `X` and `Y`. -/
theorem dist_toFMetNonneg (X Y : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    [MetricSpace Y] [Fintype Y] [Nonempty Y]
    (hX : Metric.HasNonnegWeighting (Finset.univ : Finset X))
    (hY : Metric.HasNonnegWeighting (Finset.univ : Finset Y)) :
    dist (toFMetNonneg X hX) (toFMetNonneg Y hY) = GromovHausdorff.ghDist X Y :=
  Subtype.dist_eq (toFMetNonneg X hX) (toFMetNonneg Y hY)

/-- Every space `X : FMetNonneg` has unit-scale magnitude at least `1`. -/
theorem one_le_mag (X : FMetNonneg) : 1 ≤ X.mag := by
  let _ : Finite X.1.Rep := X.2.1
  let _ : Fintype X.1.Rep := Fintype.ofFinite X.1.Rep
  exact Metric.one_le_finiteMag_of_hasNonnegWeighting Finset.univ_nonempty X.2.2

/-- Every space `X : FMetNonneg` has strictly positive unit-scale magnitude. -/
theorem mag_pos (X : FMetNonneg) : 0 < X.mag :=
  zero_lt_one.trans_le (one_le_mag X)

/-- Two spaces in `FMetNonneg` arising from `toFMetNonneg` are equal if and only if the
underlying metric spaces are isometric. -/
theorem toFMetNonneg_eq_iff (X Y : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    [MetricSpace Y] [Fintype Y] [Nonempty Y]
    (hX : Metric.HasNonnegWeighting (Finset.univ : Finset X))
    (hY : Metric.HasNonnegWeighting (Finset.univ : Finset Y)) :
    toFMetNonneg X hX = toFMetNonneg Y hY ↔ Nonempty (X ≃ᵢ Y) :=
  ⟨fun h ↦ GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (congrArg Subtype.val h), fun h ↦ fMetNonneg_ext
    (GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr h)⟩

end FMetNonneg

/-! ### Ultrametric spaces in $\mathrm{FMet}_{\ge 0}$ -/

section Ultrametric

/-- Every finite ultrametric space admits a nonnegative unit-scale weighting. -/
theorem ultrametric_hasNonnegWeighting (X : Type*) [MetricSpace X] [IsUltrametricDist X]
    [Fintype X] : Metric.HasNonnegWeighting (Finset.univ : Finset X) :=
  Metric.hasNonnegWeighting_of_isUltrametricDist X

/-- Embed any nonempty finite ultrametric space into `FMetNonneg`. -/
noncomputable def ultrametricToFMetNonneg (X : Type*) [MetricSpace X] [IsUltrametricDist X]
    [Fintype X] [Nonempty X] : FMetNonneg :=
  toFMetNonneg X (ultrametric_hasNonnegWeighting X)

/-- Any nonempty finite ultrametric space satisfies `1 ≤ mag(X) ≤ exp (diam X)` in
`FMetNonneg`. -/
theorem ultrametricToFMetNonneg_mag_bounds (X : Type*) [MetricSpace X] [IsUltrametricDist X]
    [Fintype X] [Nonempty X] :
    1 ≤ (ultrametricToFMetNonneg X).mag ∧
      (ultrametricToFMetNonneg X).mag ≤ Real.exp (Metric.diam (Set.univ : Set X)) := by
  rw [ultrametricToFMetNonneg, mag_toFMetNonneg]
  exact ⟨Metric.one_le_finiteMag_univ_of_isUltrametricDist X,
    Metric.finiteMag_univ_le_exp_diam_of_isUltrametricDist X⟩

/-- Concrete witness in `FMetNonneg` given by the two-point unit-distance ultrametric space. -/
noncomputable def twoPointUltrametricFMet : FMetNonneg :=
  ultrametricToFMetNonneg Metric.TwoPointUltrametric

end Ultrametric

/-! ### Scaled connected graph metric spaces -/

section ScaledGraph

/-- A vertex of a connected simple graph `G` equipped with the shortest-path metric scaled by a
positive real factor `c`. -/
@[ext]
structure ScaledGraph {V : Type*} (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hconn : G.Connected) where
  /-- Underlying vertex of `G`. -/
  vertex : V

/-- Equivalence between `ScaledGraph G c hc hconn` and its vertex type `V`. -/
def scaledGraphEquiv {V : Type*} (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hconn : G.Connected) : ScaledGraph G c hc hconn ≃ V where
  toFun u := u.vertex
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `ScaledGraph G c hc hconn` inherited from `V`. -/
instance instDecidableEqScaledGraph {V : Type*} (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hconn : G.Connected) [DecidableEq V] :
    DecidableEq (ScaledGraph G c hc hconn) :=
  fun u v ↦ decidable_of_iff (u.vertex = v.vertex)
    ⟨ScaledGraph.ext, congrArg ScaledGraph.vertex⟩

/-- Fintype instance on `ScaledGraph G c hc hconn` when `V` is finite. -/
noncomputable instance instFintypeScaledGraph {V : Type*} (G : SimpleGraph V) (c : ℝ)
    (hc : 0 < c) (hconn : G.Connected) [Fintype V] :
    Fintype (ScaledGraph G c hc hconn) :=
  Fintype.ofEquiv V (scaledGraphEquiv G c hc hconn).symm

/-- Nonempty instance on `ScaledGraph G c hc hconn` when `V` is nonempty. -/
instance instNonemptyScaledGraph {V : Type*} (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hconn : G.Connected) [Nonempty V] :
    Nonempty (ScaledGraph G c hc hconn) :=
  Nonempty.map (scaledGraphEquiv G c hc hconn).symm inferInstance

/-- Metric space structure on `ScaledGraph G c hc hconn` given by `c` times the graph distance in
`G`. -/
noncomputable instance instMetricSpaceScaledGraph {V : Type*} (G : SimpleGraph V) (c : ℝ)
    (hc : 0 < c) (hconn : G.Connected) :
    MetricSpace (ScaledGraph G c hc hconn) where
  dist u v := c * (G.dist u.vertex v.vertex : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    have htri : (G.dist u.vertex w.vertex : ℝ) ≤
        (G.dist u.vertex v.vertex : ℝ) + (G.dist v.vertex w.vertex : ℝ) := by
      exact_mod_cast hconn.dist_triangle (u := u.vertex) (v := v.vertex) (w := w.vertex)
    calc
      c * (G.dist u.vertex w.vertex : ℝ)
          ≤ c * ((G.dist u.vertex v.vertex : ℝ) + (G.dist v.vertex w.vertex : ℝ)) :=
            mul_le_mul_of_nonneg_left htri hc.le
      _ = c * (G.dist u.vertex v.vertex : ℝ) + c * (G.dist v.vertex w.vertex : ℝ) :=
            mul_add _ _ _
  eq_of_dist_eq_zero {u v} h := by
    rcases mul_eq_zero.mp h with hc0 | hdist0
    · exact absurd hc0 hc.ne'
    · exact ScaledGraph.ext (hconn.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hdist0))

/-- Distance formula in `ScaledGraph G c hc hconn`. -/
@[simp]
theorem scaledGraph_dist_eq {V : Type*} (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hconn : G.Connected) (u v : ScaledGraph G c hc hconn) :
    dist u v = c * (G.dist u.vertex v.vertex : ℝ) :=
  rfl

end ScaledGraph

end Papers.arxiv_2608_30365
