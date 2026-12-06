module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.CurvesAndSurfaces
public import Papers.arxiv_2607_03112.VoronoiRealization

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Compactness.Compact

/-!
# Ambient `ℝ^d` Polygonal-Curve Voronoi Traversals (Section 4.2, Proposition 5)

This module lifts the parameter-space Voronoi traversal theory of `VoronoiTraversals` and
`VoronoiRealization` directly to ambient polygonal curves `f, g : [0, 1] → ℝ^d` (`PolygonalCurve`)
and ambient curve homeomorphisms `H : Set.range f.toFun ≃ₜ Set.range g.toFun` fixing
`H(f(0)) = g(0)` (Proposition 5, `main.tex:419-446`):

- **Intrinsic (arc-length) Voronoi cells** (`intrinsicCurveVoronoiCell`,
  `intrinsicInducedTraversal`): for any injective polygonal curves `f, g` with strictly increasing
  knots (`m', m'' ≥ 2`), `intrinsicInducedTraversal` satisfies Proposition 5, Part 1
  (`intrinsicInducedTraversal_isTraversalSet`), the sharp Part 2 characterization
  (`exists_curveHomeo_intrinsicInducedTraversal_eq_iff`: realizable iff `|T| ≤ m' + m'' - 2`),
  and exact discrete Fréchet and `q`-DTW optimality (`discreteFrechet_intrinsicInduced_eq`,
  `discreteDTW_intrinsicInduced_eq`).
- **Ambient Euclidean Voronoi cells** (`ambientCurveVoronoiCell`, `ambientInducedTraversal`):
  coincides with `inducedTraversal` on metric-compatible straight-line curves
  (`ambientInducedTraversal_eq_inducedTraversal_of_metric_compat`), while on bent injective
  curves in `ℝ^2` ambient Euclidean Voronoi cells can fail to form contiguous parameter intervals
  and violate Condition 3 (`ambientInducedTraversal_not_isTraversalSet`), explaining why the proof
  in `main.tex:441` assumes single interval boundaries between consecutive cells.
-/

public section

open Finset Set

namespace Papers.arxiv_2607_03112

/-! ### Ambient curve homeomorphisms -/

/-- Homeomorphism `[0, 1] ≃ₜ Set.range f.toFun` induced by an injective polygonal curve
`f : [0, 1] → ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def PolygonalCurve.rangeHomeomorph {d m : ℕ} (f : PolygonalCurve d m)
    (hf : Function.Injective f.toFun) : unitInterval ≃ₜ Set.range f.toFun :=
  (f.continuous_toFun.subtype_mk (fun r => ⟨r, rfl⟩)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Set.rangeFactorization f.toFun)
      ⟨fun _ _ h => hf (congrArg Subtype.val h), Set.rangeFactorization_surjective⟩)

@[simp]
theorem PolygonalCurve.rangeHomeomorph_apply {d m : ℕ} (f : PolygonalCurve d m)
    (hf : Function.Injective f.toFun) (r : unitInterval) :
    (f.rangeHomeomorph hf r : EuclideanSpace ℝ (Fin d)) = f.toFun r := by rfl

@[simp]
theorem PolygonalCurve.rangeHomeomorph_symm_apply {d m : ℕ} (f : PolygonalCurve d m)
    (hf : Function.Injective f.toFun) (r : unitInterval) :
    (f.rangeHomeomorph hf).symm ⟨f.toFun r, r, rfl⟩ = r :=
  (f.rangeHomeomorph hf).symm_apply_apply r

/-- An **orientable homeomorphism between polygonal curves `f, g : [0, 1] → ℝ^d`** satisfying
`H(f(0)) = g(0)` (Proposition 5, `main.tex:423-425`). -/
@[ext]
structure OrientableCurveHomeo {d m' m'' : ℕ}
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'') where
  /-- The underlying ambient homeomorphism between curve images. -/
  toHomeomorph : Set.range f.toFun ≃ₜ Set.range g.toFun
  /-- Starting-point preservation `H(f(0)) = g(0)`. -/
  map_start : toHomeomorph ⟨f.toFun 0, 0, rfl⟩ = ⟨g.toFun 0, 0, rfl⟩

attribute [nolint defsWithUnderscore] OrientableCurveHomeo.toHomeomorph

namespace OrientableCurveHomeo

/-- Pull back an ambient curve homeomorphism `H : range f ≃ₜ range g` along injective
parameterizations `f, g` to an `OrientableIntervalHomeo`. -/
@[nolint defsWithUnderscore]
noncomputable def toIntervalHomeo {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) : OrientableIntervalHomeo where
  toHomeomorph := (f.rangeHomeomorph hf).trans (H.toHomeomorph.trans (g.rangeHomeomorph hg).symm)
  map_zero := by
    simp only [Homeomorph.trans_apply]
    change (g.rangeHomeomorph hg).symm (H.toHomeomorph ⟨f.toFun 0, 0, rfl⟩) = 0
    rw [H.map_start, PolygonalCurve.rangeHomeomorph_symm_apply]

/-- Push forward an `OrientableIntervalHomeo` along injective polygonal curves `f, g` to an
ambient `OrientableCurveHomeo f g`. -/
@[nolint defsWithUnderscore]
noncomputable def ofIntervalHomeo {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (h : OrientableIntervalHomeo) : OrientableCurveHomeo f g where
  toHomeomorph := (f.rangeHomeomorph hf).symm.trans (h.toHomeomorph.trans (g.rangeHomeomorph hg))
  map_start := by
    simp only [Homeomorph.trans_apply, PolygonalCurve.rangeHomeomorph_symm_apply, h.map_zero]
    rfl

@[simp]
theorem toIntervalHomeo_ofIntervalHomeo {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (h : OrientableIntervalHomeo) :
    (ofIntervalHomeo hf hg h).toIntervalHomeo hf hg = h := by
  refine OrientableIntervalHomeo.ext (Homeomorph.ext fun r => ?_)
  change (g.rangeHomeomorph hg).symm ((g.rangeHomeomorph hg)
    (h.toHomeomorph ((f.rangeHomeomorph hf).symm ((f.rangeHomeomorph hf) r)))) =
    h.toHomeomorph r
  simp

@[simp]
theorem ofIntervalHomeo_toIntervalHomeo {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) :
    ofIntervalHomeo hf hg (H.toIntervalHomeo hf hg) = H := by
  refine OrientableCurveHomeo.ext (Homeomorph.ext fun x => ?_)
  change (g.rangeHomeomorph hg) ((g.rangeHomeomorph hg).symm
    (H.toHomeomorph ((f.rangeHomeomorph hf) ((f.rangeHomeomorph hf).symm x)))) =
    H.toHomeomorph x
  simp

/-- Canonical bijection `OrientableCurveHomeo f g ≃ OrientableIntervalHomeo` for injective
polygonal curves `f, g : [0, 1] → ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def equivIntervalHomeo {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun) :
    OrientableCurveHomeo f g ≃ OrientableIntervalHomeo where
  toFun := toIntervalHomeo hf hg
  invFun := ofIntervalHomeo hf hg
  left_inv := ofIntervalHomeo_toIntervalHomeo hf hg
  right_inv := toIntervalHomeo_ofIntervalHomeo hf hg

theorem toHomeomorph_apply_eq {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) (r : unitInterval) :
    (H.toHomeomorph ⟨f.toFun r, r, rfl⟩ : EuclideanSpace ℝ (Fin d)) =
      g.toFun ((H.toIntervalHomeo hf hg).toHomeomorph r) := by
  have h1 : (g.rangeHomeomorph hg) ((H.toIntervalHomeo hf hg).toHomeomorph r) =
      H.toHomeomorph ⟨f.toFun r, r, rfl⟩ := by
    simp [toIntervalHomeo]
    rfl
  exact (congrArg Subtype.val h1).symm

theorem toHomeomorph_symm_apply_eq {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) (s : unitInterval) :
    (H.toHomeomorph.symm ⟨g.toFun s, s, rfl⟩ : EuclideanSpace ℝ (Fin d)) =
      f.toFun ((H.toIntervalHomeo hf hg).toHomeomorph.symm s) := by
  have h1 : (f.rangeHomeomorph hf) ((H.toIntervalHomeo hf hg).toHomeomorph.symm s) =
      H.toHomeomorph.symm ⟨g.toFun s, s, rfl⟩ := by
    simp [toIntervalHomeo]
    rfl
  exact (congrArg Subtype.val h1).symm

end OrientableCurveHomeo

/-! ### Intrinsic (arc-length) curve Voronoi cells on `PolygonalCurve` -/

/-- Cumulative Euclidean arc-length of a polygonal curve `f` along its first `k` segments. -/
@[nolint defsWithUnderscore]
noncomputable def cumArcLen {d m : ℕ} (f : PolygonalCurve d m) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    if hj : j + 1 < m then ‖f.vertex ⟨j + 1, hj⟩ - f.vertex ⟨j, Nat.lt_of_succ_lt hj⟩‖ else 0

theorem cumArcLen_zero {d m : ℕ} (f : PolygonalCurve d m) : cumArcLen f 0 = 0 := by
  change ∑ j ∈ Finset.range 0,
    (if hj : j + 1 < m then ‖f.vertex ⟨j + 1, hj⟩ - f.vertex ⟨j, Nat.lt_of_succ_lt hj⟩‖ else 0) =
    0
  exact Finset.sum_range_zero _

theorem cumArcLen_nonneg {d m : ℕ} (f : PolygonalCurve d m) (k : ℕ) : 0 ≤ cumArcLen f k := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs with hj
  · exact norm_nonneg (f.vertex ⟨j + 1, hj⟩ - f.vertex ⟨j, Nat.lt_of_succ_lt hj⟩)
  · exact le_rfl

theorem cumArcLen_strictMono {d m : ℕ} {f : PolygonalCurve d m}
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) :
    StrictMono (fun i : Fin m => cumArcLen f i.1) := by
  have hstep : ∀ (j : ℕ) (hj : j + 1 < m), cumArcLen f j < cumArcLen f (j + 1) := by
    intro j hj
    dsimp only [cumArcLen]
    rw [Finset.sum_range_succ]
    simp only [hj, ↓reduceDIte]
    have hne : f.vertex ⟨j + 1, hj⟩ ≠ f.vertex ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      intro heq
      rw [f.vertex_def, f.vertex_def] at heq
      have hknot := hf heq
      have hlt := hs (show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m) < ⟨j + 1, hj⟩ by simp)
      exact hlt.ne hknot.symm
    linarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]
  intro a b hab
  have hlt : a.1 < b.1 := hab
  have haux : ∀ (k : ℕ) (hb : a.1 + k + 1 < m),
      cumArcLen f a.1 < cumArcLen f (a.1 + k + 1) := by
    intro k
    induction k with
    | zero => intro hb; exact hstep a.1 hb
    | succ k ih =>
      intro hb
      exact lt_trans (ih (Nat.lt_of_succ_lt hb)) (hstep (a.1 + k + 1) hb)
  have hsub : b.1 = a.1 + (b.1 - a.1 - 1) + 1 := by omega
  change cumArcLen f a.1 < cumArcLen f b.1
  rw [hsub]
  exact haux (b.1 - a.1 - 1) (by omega)

/-- Normalized arc-length knot positions in `[0, 1]` for an injective polygonal curve
`f : [0, 1] → ℝ^d` with strictly increasing knots (`m ≥ 2`). -/
@[nolint defsWithUnderscore]
noncomputable def arcLenKnots {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) : Fin m → unitInterval :=
  fun i =>
    ⟨cumArcLen f i.1 / cumArcLen f (m - 1),
      div_nonneg (cumArcLen_nonneg f i.1) (cumArcLen_nonneg f (m - 1)),
      by
        have htot : 0 < cumArcLen f (m - 1) := by
          have := cumArcLen_strictMono hs hf
            (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by
              change 0 < m - 1; omega)
          simpa [cumArcLen_zero] using this
        refine (div_le_one htot).2 ?_
        by_cases hi : i.1 = m - 1
        · rw [hi]
        · exact (cumArcLen_strictMono hs hf
            (show i < ⟨m - 1, by omega⟩ by change i.1 < m - 1; have := i.2; omega)).le⟩

theorem arcLenKnots_strictMono {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) :
    StrictMono (arcLenKnots hm f hs hf) := by
  have htot : 0 < cumArcLen f (m - 1) := by
    have := cumArcLen_strictMono hs hf
      (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by change 0 < m - 1; omega)
    simpa [cumArcLen_zero] using this
  intro i j hij
  change cumArcLen f i.1 / cumArcLen f (m - 1) < cumArcLen f j.1 / cumArcLen f (m - 1)
  exact div_lt_div_of_pos_right (cumArcLen_strictMono hs hf hij) htot

theorem arcLenKnots_zero {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) :
    arcLenKnots hm f hs hf ⟨0, by omega⟩ = 0 := by
  ext
  change cumArcLen f 0 / cumArcLen f (m - 1) = 0
  rw [cumArcLen_zero f, zero_div]

theorem arcLenKnots_last {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) :
    arcLenKnots hm f hs hf ⟨m - 1, by omega⟩ = 1 := by
  have htot : 0 < cumArcLen f (m - 1) := by
    have := cumArcLen_strictMono hs hf
      (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by change 0 < m - 1; omega)
    simpa [cumArcLen_zero] using this
  ext; simp [arcLenKnots, div_self htot.ne']

/-- Constant-speed arc-length reparameterization `f.knots i ↦ arcLenKnots hm f hs hf i`. -/
@[nolint defsWithUnderscore]
noncomputable def arcLenHomeo {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) : OrientableIntervalHomeo :=
  OrientableIntervalHomeo.ofKnots hm f.knots (arcLenKnots hm f hs hf)
    hs (arcLenKnots_strictMono hm f hs hf)
    (by convert f.knots_zero) (f.knots_last (by omega))
    (arcLenKnots_zero hm f hs hf) (arcLenKnots_last hm f hs hf)

theorem arcLenHomeo_knot {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) (i : Fin m) :
    (arcLenHomeo hm f hs hf).toHomeomorph (f.knots i) = arcLenKnots hm f hs hf i :=
  OrientableIntervalHomeo.ofKnots_apply hm f.knots (arcLenKnots hm f hs hf)
    hs (arcLenKnots_strictMono hm f hs hf)
    (by convert f.knots_zero) (f.knots_last (by omega))
    (arcLenKnots_zero hm f hs hf) (arcLenKnots_last hm f hs hf) i

/-- **Intrinsic (arc-length) Voronoi cell** `V(u_i)` of vertex `u_i` within `Set.range f.toFun`
for an injective polygonal curve `f : [0, 1] → ℝ^d`, with lexicographic tie-breaking. -/
@[nolint defsWithUnderscore]
def intrinsicCurveVoronoiCell {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Set.range f.toFun | ∃ r : unitInterval, f.toFun r = p ∧
    ((arcLenHomeo hm f hs hf).toHomeomorph r : ℝ) ∈
      curveVoronoiCell (arcLenKnots hm f hs hf) i}

theorem mem_intrinsicCurveVoronoiCell_apply {d m : ℕ} (hm : 2 ≤ m) (f : PolygonalCurve d m)
    (hs : StrictMono f.knots) (hf : Function.Injective f.toFun) (i : Fin m) (r : unitInterval) :
    f.toFun r ∈ intrinsicCurveVoronoiCell hm f hs hf i ↔
      ((arcLenHomeo hm f hs hf).toHomeomorph r : ℝ) ∈
        curveVoronoiCell (arcLenKnots hm f hs hf) i := by
  constructor
  · rintro ⟨_, s, hs_eq, hs_mem⟩
    have := hf hs_eq
    subst this
    exact hs_mem
  · intro hr
    exact ⟨⟨r, rfl⟩, r, rfl, hr⟩

/-- **Intrinsic discrete traversal** `T_H` induced by an ambient curve homeomorphism
`H : OrientableCurveHomeo f g` between injective polygonal curves `f, g : [0, 1] → ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def intrinsicInducedTraversal {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) : Finset (Fin m' × Fin m'') := by
  classical
  exact Finset.univ.filter fun p =>
    (H.toHomeomorph ⟨f.vertex p.1, f.knots p.1, (f.vertex_def p.1).symm⟩ :
      EuclideanSpace ℝ (Fin d)) ∈ intrinsicCurveVoronoiCell hm'' g hsg hg p.2 ∨
    (H.toHomeomorph.symm ⟨g.vertex p.2, g.knots p.2, (g.vertex_def p.2).symm⟩ :
      EuclideanSpace ℝ (Fin d)) ∈ intrinsicCurveVoronoiCell hm' f hsf hf p.1

theorem mem_intrinsicInducedTraversal_iff {d m' m'' : ℕ}
    {hm' : 2 ≤ m'} {hm'' : 2 ≤ m''}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    {hsf : StrictMono f.knots} {hsg : StrictMono g.knots}
    {hf : Function.Injective f.toFun} {hg : Function.Injective g.toFun}
    {H : OrientableCurveHomeo f g} {p : Fin m' × Fin m''} :
    p ∈ intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H ↔
      (H.toHomeomorph ⟨f.vertex p.1, f.knots p.1, (f.vertex_def p.1).symm⟩ :
        EuclideanSpace ℝ (Fin d)) ∈ intrinsicCurveVoronoiCell hm'' g hsg hg p.2 ∨
      (H.toHomeomorph.symm ⟨g.vertex p.2, g.knots p.2, (g.vertex_def p.2).symm⟩ :
        EuclideanSpace ℝ (Fin d)) ∈ intrinsicCurveVoronoiCell hm' f hsf hf p.1 := by
  simp [intrinsicInducedTraversal]

/-- Conjugation of `H : OrientableCurveHomeo f g` by the normalized arc-length homeomorphisms
of `f` and `g`. -/
@[nolint defsWithUnderscore]
noncomputable def OrientableCurveHomeo.toArcIntervalHomeo {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) : OrientableIntervalHomeo :=
  (arcLenHomeo hm'' g hsg hg).comp
    ((H.toIntervalHomeo hf hg).comp (arcLenHomeo hm' f hsf hf).symm)

/-- Inverse of `toArcIntervalHomeo`, realizing any `h : OrientableIntervalHomeo` as an ambient
curve homeomorphism `OrientableCurveHomeo f g`. -/
@[nolint defsWithUnderscore]
noncomputable def OrientableCurveHomeo.ofArcIntervalHomeo {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (h : OrientableIntervalHomeo) : OrientableCurveHomeo f g :=
  OrientableCurveHomeo.ofIntervalHomeo hf hg
    (((arcLenHomeo hm'' g hsg hg).symm.comp h).comp (arcLenHomeo hm' f hsf hf))

@[simp]
theorem OrientableCurveHomeo.toArcIntervalHomeo_ofArcIntervalHomeo {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (h : OrientableIntervalHomeo) :
    (OrientableCurveHomeo.ofArcIntervalHomeo hm' hm'' hsf hsg hf hg h).toArcIntervalHomeo
      hm' hm'' hsf hsg hf hg = h := by
  refine OrientableIntervalHomeo.ext (Homeomorph.ext fun r => ?_)
  simp only [toArcIntervalHomeo, ofArcIntervalHomeo, toIntervalHomeo_ofIntervalHomeo,
    OrientableIntervalHomeo.comp_apply, OrientableIntervalHomeo.symm_apply]
  rw [(arcLenHomeo hm' f hsf hf).toHomeomorph.apply_symm_apply r,
    (arcLenHomeo hm'' g hsg hg).toHomeomorph.apply_symm_apply (h.toHomeomorph r)]

theorem intrinsicInducedTraversal_eq_inducedTraversal {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) :
    intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H =
      inducedTraversal (arcLenKnots hm' f hsf hf) (arcLenKnots hm'' g hsg hg)
        (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg) := by
  ext ⟨i, j⟩
  rw [mem_intrinsicInducedTraversal_iff, mem_inducedTraversal_iff]
  have hf_eq : (⟨f.vertex i, f.knots i, (f.vertex_def i).symm⟩ : Set.range f.toFun) =
      ⟨f.toFun (f.knots i), f.knots i, rfl⟩ := Subtype.ext (f.vertex_def i)
  have hg_eq : (⟨g.vertex j, g.knots j, (g.vertex_def j).symm⟩ : Set.range g.toFun) =
      ⟨g.toFun (g.knots j), g.knots j, rfl⟩ := Subtype.ext (g.vertex_def j)
  rw [hf_eq, hg_eq, H.toHomeomorph_apply_eq hf hg (f.knots i),
    H.toHomeomorph_symm_apply_eq hf hg (g.knots j),
    mem_intrinsicCurveVoronoiCell_apply, mem_intrinsicCurveVoronoiCell_apply]
  have hL : (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg).toHomeomorph
      (arcLenKnots hm' f hsf hf i) =
      (arcLenHomeo hm'' g hsg hg).toHomeomorph
        ((H.toIntervalHomeo hf hg).toHomeomorph (f.knots i)) := by
    simp [OrientableCurveHomeo.toArcIntervalHomeo, ← arcLenHomeo_knot hm' f hsf hf i]
  have hR : (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg).toHomeomorph.symm
      (arcLenKnots hm'' g hsg hg j) =
      (arcLenHomeo hm' f hsf hf).toHomeomorph
        ((H.toIntervalHomeo hf hg).toHomeomorph.symm (g.knots j)) := by
    apply (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg).toHomeomorph.injective
    simp only [Homeomorph.apply_symm_apply]
    simp [OrientableCurveHomeo.toArcIntervalHomeo, ← arcLenHomeo_knot hm'' g hsg hg j]
  rw [hL, hR]

/-- **Proposition 5, Part 1 for ambient `ℝ^d` polygonal curves**: for any injective polygonal
curves `f, g : [0, 1] → ℝ^d` (`m', m'' ≥ 2`) with strictly increasing knots and any orientable
curve homeomorphism `H : range f ≃ₜ range g` fixing `f(0) ↦ g(0)`, `intrinsicInducedTraversal`
is a valid boundary-complete discrete traversal. -/
theorem intrinsicInducedTraversal_isTraversalSet {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) :
    IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'')
      (intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H) := by
  rw [intrinsicInducedTraversal_eq_inducedTraversal]
  exact inducedTraversal_isTraversalSet hm' hm''
    (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
    (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
    (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg)
    (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg)

theorem card_intrinsicInducedTraversal_le {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (H : OrientableCurveHomeo f g) :
    (intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H).card ≤ m' + m'' - 2 := by
  rw [intrinsicInducedTraversal_eq_inducedTraversal]
  exact card_inducedTraversal_le hm' hm''
    (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
    (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
    (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg)
    (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg)

/-- **Proposition 5, Part 2 (Sharp Realization) for ambient `ℝ^d` polygonal curves**:
a discrete traversal `T` equals `intrinsicInducedTraversal ... H` for some ambient curve
homeomorphism `H : OrientableCurveHomeo f g` if and only if `T.card ≤ m' + m'' - 2`. -/
theorem exists_curveHomeo_intrinsicInducedTraversal_eq_iff {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    {T : Finset (Fin m' × Fin m'')}
    (hT : IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T) :
    (∃ H : OrientableCurveHomeo f g,
      intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H = T) ↔
      T.card ≤ m' + m'' - 2 := by
  constructor
  · rintro ⟨H, rfl⟩
    exact card_intrinsicInducedTraversal_le hm' hm'' f g hsf hsg hf hg H
  · intro hcard
    obtain ⟨h, hh⟩ := (exists_homeo_inducedTraversal_eq_iff hm' hm''
      (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
      (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
      (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg) hT).2 hcard
    refine ⟨OrientableCurveHomeo.ofArcIntervalHomeo hm' hm'' hsf hsg hf hg h, ?_⟩
    rw [intrinsicInducedTraversal_eq_inducedTraversal,
      OrientableCurveHomeo.toArcIntervalHomeo_ofArcIntervalHomeo]
    exact hh

/-- **Exact equivalence of discrete Fréchet distance over `{T_H}` (`OrientableCurveHomeo f g`)
and over all discrete traversals** for injective polygonal curves `f, g : [0, 1] → ℝ^d`. -/
theorem discreteFrechet_intrinsicInduced_eq {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    (c : Fin m' × Fin m'' → ℝ) :
    (⨅ (T : {T : Finset (Fin m' × Fin m'') //
        IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}),
      T.1.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), T.2.zero_mem⟩ c) =
    (⨅ H : OrientableCurveHomeo f g,
      (intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (intrinsicInducedTraversal_isTraversalSet hm' hm'' f g hsf hsg hf hg H).zero_mem⟩ c) := by
  rw [discreteFrechet_induced_eq hm' hm''
    (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
    (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
    (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg) c]
  let H0 : OrientableCurveHomeo f g :=
    OrientableCurveHomeo.ofIntervalHomeo hf hg ⟨Homeomorph.refl _, rfl⟩
  have : Nonempty (OrientableCurveHomeo f g) := ⟨H0⟩
  have : Nonempty OrientableIntervalHomeo := ⟨⟨Homeomorph.refl _, rfl⟩⟩
  have hBdd1 : BddBelow (Set.range fun h : OrientableIntervalHomeo =>
      (inducedTraversal (arcLenKnots hm' f hsf hf) (arcLenKnots hm'' g hsg hg) h).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (inducedTraversal_isTraversalSet hm' hm''
            (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
            (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
            (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg) h).zero_mem⟩ c) :=
    ⟨c (⟨0, by omega⟩, ⟨0, by omega⟩), by
      rintro _ ⟨h, rfl⟩
      exact Finset.le_sup' c
        (inducedTraversal_isTraversalSet hm' hm''
          (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
          (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
          (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg) h).zero_mem⟩
  have hBdd2 : BddBelow (Set.range fun H : OrientableCurveHomeo f g =>
      (intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (intrinsicInducedTraversal_isTraversalSet hm' hm'' f g hsf hsg hf hg H).zero_mem⟩ c) :=
    ⟨c (⟨0, by omega⟩, ⟨0, by omega⟩), by
      rintro _ ⟨H, rfl⟩
      exact Finset.le_sup' c
        (intrinsicInducedTraversal_isTraversalSet hm' hm'' f g hsf hsg hf hg H).zero_mem⟩
  apply le_antisymm
  · refine le_ciInf fun H => ?_
    have hci := ciInf_le hBdd1 (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg)
    convert hci using 1
    simp_rw [intrinsicInducedTraversal_eq_inducedTraversal]
  · refine le_ciInf fun h => ?_
    have hci := ciInf_le hBdd2 (OrientableCurveHomeo.ofArcIntervalHomeo hm' hm'' hsf hsg hf hg h)
    convert hci using 1
    simp_rw [intrinsicInducedTraversal_eq_inducedTraversal,
      OrientableCurveHomeo.toArcIntervalHomeo_ofArcIntervalHomeo]

/-- **Exact equivalence of discrete `q`-DTW over `{T_H}` (`OrientableCurveHomeo f g`) and over
all discrete traversals** for injective polygonal curves `f, g : [0, 1] → ℝ^d`. -/
theorem discreteDTW_intrinsicInduced_eq {d m' m'' : ℕ}
    (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hsf : StrictMono f.knots) (hsg : StrictMono g.knots)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    {c : Fin m' × Fin m'' → ℝ} (hc : ∀ p, 0 ≤ c p) :
    (⨅ (T : {T : Finset (Fin m' × Fin m'') //
        IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}),
      ∑ p ∈ T.1, c p) =
    (⨅ H : OrientableCurveHomeo f g,
      ∑ p ∈ intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H, c p) := by
  rw [discreteDTW_induced_eq hm' hm''
    (arcLenKnots_strictMono hm' f hsf hf) (arcLenKnots_strictMono hm'' g hsg hg)
    (arcLenKnots_zero hm' f hsf hf) (arcLenKnots_last hm' f hsf hf)
    (arcLenKnots_zero hm'' g hsg hg) (arcLenKnots_last hm'' g hsg hg) hc]
  let H0 : OrientableCurveHomeo f g :=
    OrientableCurveHomeo.ofIntervalHomeo hf hg ⟨Homeomorph.refl _, rfl⟩
  have : Nonempty (OrientableCurveHomeo f g) := ⟨H0⟩
  have : Nonempty OrientableIntervalHomeo := ⟨⟨Homeomorph.refl _, rfl⟩⟩
  have hBdd1 : BddBelow (Set.range fun h : OrientableIntervalHomeo =>
      ∑ p ∈ inducedTraversal (arcLenKnots hm' f hsf hf) (arcLenKnots hm'' g hsg hg) h, c p) :=
    ⟨0, by rintro _ ⟨h, rfl⟩; exact Finset.sum_nonneg fun p _ => hc p⟩
  have hBdd2 : BddBelow (Set.range fun H : OrientableCurveHomeo f g =>
      ∑ p ∈ intrinsicInducedTraversal hm' hm'' f g hsf hsg hf hg H, c p) :=
    ⟨0, by rintro _ ⟨H, rfl⟩; exact Finset.sum_nonneg fun p _ => hc p⟩
  apply le_antisymm
  · refine le_ciInf fun H => ?_
    have hci := ciInf_le hBdd1 (H.toArcIntervalHomeo hm' hm'' hsf hsg hf hg)
    simpa [intrinsicInducedTraversal_eq_inducedTraversal] using hci
  · refine le_ciInf fun h => ?_
    have hci := ciInf_le hBdd2 (OrientableCurveHomeo.ofArcIntervalHomeo hm' hm'' hsf hsg hf hg h)
    simpa [intrinsicInducedTraversal_eq_inducedTraversal,
      OrientableCurveHomeo.toArcIntervalHomeo_ofArcIntervalHomeo] using hci

/-! ### Ambient Euclidean Voronoi cells in `ℝ^d` -/

/-- **Ambient Euclidean Voronoi cell** of vertex `u_i` within `Set.range f.toFun ⊆ ℝ^d` with
lexicographic tie-breaking. -/
@[nolint defsWithUnderscore]
def ambientCurveVoronoiCell {d m : ℕ} (f : PolygonalCurve d m) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Set.range f.toFun |
    (∀ j : Fin m, ‖p - f.vertex i‖ ≤ ‖p - f.vertex j‖) ∧
    (∀ j : Fin m, j < i → ‖p - f.vertex i‖ < ‖p - f.vertex j‖)}

theorem mem_ambientCurveVoronoiCell_iff {d m : ℕ} {f : PolygonalCurve d m} {i : Fin m}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ ambientCurveVoronoiCell f i ↔
      p ∈ Set.range f.toFun ∧
      (∀ j : Fin m, ‖p - f.vertex i‖ ≤ ‖p - f.vertex j‖) ∧
      (∀ j : Fin m, j < i → ‖p - f.vertex i‖ < ‖p - f.vertex j‖) := by
  rfl

/-- **Ambient Euclidean Voronoi traversal** induced by `H : OrientableCurveHomeo f g` in `ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def ambientInducedTraversal {d m' m'' : ℕ}
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (H : OrientableCurveHomeo f g) : Finset (Fin m' × Fin m'') := by
  classical
  exact Finset.univ.filter fun p =>
    (H.toHomeomorph ⟨f.vertex p.1, f.knots p.1, (f.vertex_def p.1).symm⟩ :
      EuclideanSpace ℝ (Fin d)) ∈ ambientCurveVoronoiCell g p.2 ∨
    (H.toHomeomorph.symm ⟨g.vertex p.2, g.knots p.2, (g.vertex_def p.2).symm⟩ :
      EuclideanSpace ℝ (Fin d)) ∈ ambientCurveVoronoiCell f p.1

theorem mem_ambientInducedTraversal_iff {d m' m'' : ℕ}
    {f : PolygonalCurve d m'} {g : PolygonalCurve d m''}
    {H : OrientableCurveHomeo f g} {p : Fin m' × Fin m''} :
    p ∈ ambientInducedTraversal f g H ↔
      (H.toHomeomorph ⟨f.vertex p.1, f.knots p.1, (f.vertex_def p.1).symm⟩ :
        EuclideanSpace ℝ (Fin d)) ∈ ambientCurveVoronoiCell g p.2 ∨
      (H.toHomeomorph.symm ⟨g.vertex p.2, g.knots p.2, (g.vertex_def p.2).symm⟩ :
        EuclideanSpace ℝ (Fin d)) ∈ ambientCurveVoronoiCell f p.1 := by
  simp [ambientInducedTraversal]

/-- On curves whose ambient Euclidean vertex distances match scaled parameter-space distances
(such as constant-speed straight-line curves in `ℝ^d`), `ambientInducedTraversal` coincides with
`inducedTraversal` on knots. -/
theorem ambientInducedTraversal_eq_inducedTraversal_of_metric_compat {d m' m'' : ℕ}
    (f : PolygonalCurve d m') (g : PolygonalCurve d m'')
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun)
    {cf cg : ℝ} (hcf : 0 < cf) (hcg : 0 < cg)
    (hfc : ∀ r (i : Fin m'), ‖f.toFun r - f.vertex i‖ = cf * |(r : ℝ) - (f.knots i : ℝ)|)
    (hgc : ∀ s (j : Fin m''), ‖g.toFun s - g.vertex j‖ = cg * |(s : ℝ) - (g.knots j : ℝ)|)
    (H : OrientableCurveHomeo f g) :
    ambientInducedTraversal f g H =
      inducedTraversal f.knots g.knots (H.toIntervalHomeo hf hg) := by
  have hcell_f : ∀ r (i : Fin m'),
      f.toFun r ∈ ambientCurveVoronoiCell f i ↔ (r : ℝ) ∈ curveVoronoiCell f.knots i := by
    intro r i
    rw [mem_ambientCurveVoronoiCell_iff, mem_curveVoronoiCell_iff]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨r.2, fun j => ?_, fun j hj => ?_⟩,
      fun ⟨_, h1, h2⟩ => ⟨⟨r, rfl⟩, fun j => ?_, fun j hj => ?_⟩⟩
    · exact (mul_le_mul_iff_of_pos_left hcf).1 (by simpa [hfc] using h1 j)
    · exact (mul_lt_mul_iff_of_pos_left hcf).1 (by simpa [hfc] using h2 j hj)
    · simpa [hfc] using mul_le_mul_of_nonneg_left (h1 j) hcf.le
    · simpa [hfc] using mul_lt_mul_of_pos_left (h2 j hj) hcf
  have hcell_g : ∀ s (j : Fin m''),
      g.toFun s ∈ ambientCurveVoronoiCell g j ↔ (s : ℝ) ∈ curveVoronoiCell g.knots j := by
    intro s j
    rw [mem_ambientCurveVoronoiCell_iff, mem_curveVoronoiCell_iff]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨s.2, fun k => ?_, fun k hk => ?_⟩,
      fun ⟨_, h1, h2⟩ => ⟨⟨s, rfl⟩, fun k => ?_, fun k hk => ?_⟩⟩
    · exact (mul_le_mul_iff_of_pos_left hcg).1 (by simpa [hgc] using h1 k)
    · exact (mul_lt_mul_iff_of_pos_left hcg).1 (by simpa [hgc] using h2 k hk)
    · simpa [hgc] using mul_le_mul_of_nonneg_left (h1 k) hcg.le
    · simpa [hgc] using mul_lt_mul_of_pos_left (h2 k hk) hcg
  ext ⟨i, j⟩
  rw [mem_ambientInducedTraversal_iff, mem_inducedTraversal_iff]
  have hf_eq : (⟨f.vertex i, f.knots i, (f.vertex_def i).symm⟩ : Set.range f.toFun) =
      ⟨f.toFun (f.knots i), f.knots i, rfl⟩ := Subtype.ext (f.vertex_def i)
  have hg_eq : (⟨g.vertex j, g.knots j, (g.vertex_def j).symm⟩ : Set.range g.toFun) =
      ⟨g.toFun (g.knots j), g.knots j, rfl⟩ := Subtype.ext (g.vertex_def j)
  rw [hf_eq, hg_eq, H.toHomeomorph_apply_eq hf hg (f.knots i),
    H.toHomeomorph_symm_apply_eq hf hg (g.knots j), hcell_g, hcell_f]

/-- **Counterexample showing ambient Euclidean Voronoi cells violate Proposition 5 Part 1 on bent
injective curves in `ℝ^2`**: for `f` with vertices `(0, 0), (16, 0), (10, 1)` and straight `g` with
vertices `(0, 0), (1, 0), (2, 0)`, there is an ambient `H : OrientableCurveHomeo f g` such that
both `(1, 2)` and `(2, 1)` lie in `ambientInducedTraversal f g H`, violating Condition 3. -/
theorem ambientInducedTraversal_not_isTraversalSet :
    ∃ (f g : PolygonalCurve 2 3) (H : OrientableCurveHomeo f g),
      StrictMono f.knots ∧ StrictMono g.knots ∧
      Function.Injective f.toFun ∧ Function.Injective g.toFun ∧
      ¬ IsTraversalSet (by omega : 0 < 3) (by omega : 0 < 3) (ambientInducedTraversal f g H) := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single 0 16, EuclideanSpace.single 0 10 + EuclideanSpace.single 1 1]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]
  let f : PolygonalCurve 2 3 := PolygonalCurve.ofVertices (by omega) u
  let g : PolygonalCurve 2 3 := PolygonalCurve.ofVertices (by omega) v
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let fourFifths : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
  let fiveSixteenths : unitInterval := ⟨5 / 16, by norm_num, by norm_num⟩
  have hf_knots0 : f.knots ⟨0, by omega⟩ = 0 := f.knots_zero
  have hf_knots1 : f.knots ⟨1, by omega⟩ = half := by
    ext; simp [f, PolygonalCurve.ofVertices_knots_val, half]
  have hf_knots2 : f.knots ⟨2, by omega⟩ = 1 := f.knots_last (by omega)
  have hg_knots0 : g.knots ⟨0, by omega⟩ = 0 := g.knots_zero
  have hg_knots1 : g.knots ⟨1, by omega⟩ = half := by
    ext; simp [g, PolygonalCurve.ofVertices_knots_val, half]
  have hg_knots2 : g.knots ⟨2, by omega⟩ = 1 := g.knots_last (by omega)
  have hf_seg0 : ∀ r : unitInterval, r ≤ half →
      f.toFun r = (2 * (r : ℝ)) • u 1 := by
    intro r hr
    have hseg := f.apply_segment_eq (i := 0) (by omega) (r := r)
      (by rw [hf_knots0]; exact r.2.1) (by rw [hf_knots1]; exact hr)
      (by simp [f, PolygonalCurve.ofVertices_knots_val])
    simp only [f, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
      Nat.cast_zero, zero_div, sub_zero] at hseg
    have hdiv : (r : ℝ) / (((0 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) := by
      norm_num
      ring
    rw [hseg, hdiv]
    simp [u]
  have hf_seg1 : ∀ r : unitInterval, half ≤ r →
      f.toFun r = (2 - 2 * (r : ℝ)) • u 1 + (2 * (r : ℝ) - 1) • u 2 := by
    intro r hr
    have hseg := f.apply_segment_eq (i := 1) (by omega) (r := r)
      (by rw [hf_knots1]; exact hr) (by rw [hf_knots2]; exact r.2.2)
      (by simp [f, PolygonalCurve.ofVertices_knots_val]; norm_num)
    simp only [f, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
      Nat.cast_one] at hseg
    have hdiv : ((r : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) /
        (((1 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) - 1 := by norm_num; ring
    rw [hseg, hdiv]
    have h1 : 1 - (2 * (r : ℝ) - 1) = 2 - 2 * (r : ℝ) := by ring
    rw [h1]
    rfl
  have hg_formula : ∀ r : unitInterval, g.toFun r = EuclideanSpace.single 0 (2 * (r : ℝ)) := by
    intro r
    rcases le_total r half with hr | hr
    · have hseg := g.apply_segment_eq (i := 0) (by omega) (r := r)
        (by rw [hg_knots0]; exact r.2.1) (by rw [hg_knots1]; exact hr)
        (by simp [g, PolygonalCurve.ofVertices_knots_val])
      simp only [g, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_zero, zero_div, sub_zero] at hseg
      have hdiv : (r : ℝ) / (((0 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) := by
        norm_num
        ring
      rw [hseg, hdiv]
      ext c
      fin_cases c <;> simp [v, EuclideanSpace.single]
    · have hseg := g.apply_segment_eq (i := 1) (by omega) (r := r)
        (by rw [hg_knots1]; exact hr) (by rw [hg_knots2]; exact r.2.2)
        (by simp [g, PolygonalCurve.ofVertices_knots_val]; norm_num)
      simp only [g, PolygonalCurve.ofVertices_knots_val, PolygonalCurve.ofVertices_vertex,
        Nat.cast_one] at hseg
      have hdiv : ((r : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) /
          (((1 + 1 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / ((3 - 1 : ℕ) : ℝ)) =
          2 * (r : ℝ) - 1 := by norm_num; ring
      rw [hseg, hdiv]
      ext c
      fin_cases c
      · simp [v, EuclideanSpace.single]; ring
      · simp [v, EuclideanSpace.single]
  have hf_inj : Function.Injective f.toFun := by
    intro r₁ r₂ heq
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
    have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) heq
    rcases le_total r₁ half with h₁ | h₁ <;> rcases le_total r₂ half with h₂ | h₂
    · rw [hf_seg0 r₁ h₁, hf_seg0 r₂ h₂] at hc0
      simp [u, EuclideanSpace.single] at hc0
      ext; linarith
    · rw [hf_seg0 r₁ h₁, hf_seg1 r₂ h₂] at hc0 hc1
      simp [u, EuclideanSpace.single] at hc0 hc1
      have hr2 : (r₂ : ℝ) = 1 / 2 := by linarith
      have hr1 : (r₁ : ℝ) = 1 / 2 := by linarith
      ext; linarith
    · rw [hf_seg1 r₁ h₁, hf_seg0 r₂ h₂] at hc0 hc1
      simp [u, EuclideanSpace.single] at hc0 hc1
      have hr1 : (r₁ : ℝ) = 1 / 2 := by linarith
      have hr2 : (r₂ : ℝ) = 1 / 2 := by linarith
      ext; linarith
    · rw [hf_seg1 r₁ h₁, hf_seg1 r₂ h₂] at hc1
      simp [u, EuclideanSpace.single] at hc1
      ext; linarith
  have hg_inj : Function.Injective g.toFun := by
    intro r₁ r₂ heq
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
    rw [hg_formula r₁, hg_formula r₂] at hc0
    simp [EuclideanSpace.single] at hc0
    ext; linarith
  let xk : Fin 3 → unitInterval := ![0, half, 1]
  let yk : Fin 3 → unitInterval := ![0, fourFifths, 1]
  have hxk : StrictMono xk := by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    change (xk a : ℝ) < (xk b : ℝ)
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
      dsimp only at hlt <;>
      first | omega | (dsimp [xk, half]; norm_num)
  have hyk : StrictMono yk := by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    change (yk a : ℝ) < (yk b : ℝ)
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
      dsimp only at hlt <;>
      first | omega | (dsimp [yk, fourFifths]; norm_num)
  let h : OrientableIntervalHomeo :=
    OrientableIntervalHomeo.ofKnots (by omega : 2 ≤ 3) xk yk hxk hyk rfl rfl rfl rfl
  let H : OrientableCurveHomeo f g := OrientableCurveHomeo.ofIntervalHomeo hf_inj hg_inj h
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  refine ⟨f, g, H, PolygonalCurve.ofVertices_strictMono_knots (by omega) u,
    PolygonalCurve.ofVertices_strictMono_knots (by omega) v, hf_inj, hg_inj, fun hTrav => ?_⟩
  have h12 : ((⟨1, by omega⟩ : Fin 3), (⟨2, by omega⟩ : Fin 3)) ∈
      ambientInducedTraversal f g H := by
    rw [mem_ambientInducedTraversal_iff]
    left
    have hf_eq : (⟨f.vertex ⟨1, by omega⟩, f.knots ⟨1, by omega⟩,
        (f.vertex_def ⟨1, by omega⟩).symm⟩ : Set.range f.toFun) =
        ⟨f.toFun (f.knots ⟨1, by omega⟩), f.knots ⟨1, by omega⟩, rfl⟩ :=
      Subtype.ext (f.vertex_def ⟨1, by omega⟩)
    rw [hf_eq, H.toHomeomorph_apply_eq hf_inj hg_inj]
    simp only [H, OrientableCurveHomeo.toIntervalHomeo_ofIntervalHomeo, hf_knots1]
    have h_half : h.toHomeomorph half = fourFifths := by
      simpa [xk, yk] using
        OrientableIntervalHomeo.ofKnots_apply (by omega : 2 ≤ 3) xk yk hxk hyk rfl rfl rfl rfl 1
    rw [h_half, mem_ambientCurveVoronoiCell_iff]
    refine ⟨⟨fourFifths, rfl⟩, fun j => ?_, fun j hj => ?_⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
      fin_cases j
      · simp [g, hg_formula, v, EuclideanSpace.single, fourFifths]; norm_num
      · simp [g, hg_formula, v, EuclideanSpace.single, fourFifths]; norm_num
      · exact le_rfl
    · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
      fin_cases j
      · simp [g, hg_formula, v, EuclideanSpace.single, fourFifths]; norm_num
      · simp [g, hg_formula, v, EuclideanSpace.single, fourFifths]; norm_num
      · exact absurd hj (by decide)
  have h21 : ((⟨2, by omega⟩ : Fin 3), (⟨1, by omega⟩ : Fin 3)) ∈
      ambientInducedTraversal f g H := by
    rw [mem_ambientInducedTraversal_iff]
    right
    have hg_eq : (⟨g.vertex ⟨1, by omega⟩, g.knots ⟨1, by omega⟩,
        (g.vertex_def ⟨1, by omega⟩).symm⟩ : Set.range g.toFun) =
        ⟨g.toFun (g.knots ⟨1, by omega⟩), g.knots ⟨1, by omega⟩, rfl⟩ :=
      Subtype.ext (g.vertex_def ⟨1, by omega⟩)
    rw [hg_eq, H.toHomeomorph_symm_apply_eq hf_inj hg_inj]
    simp only [H, OrientableCurveHomeo.toIntervalHomeo_ofIntervalHomeo, hg_knots1]
    have h_five : h.toHomeomorph fiveSixteenths = half := by
      have hseg := OrientableIntervalHomeo.ofKnots_apply_segment (by omega : 2 ≤ 3)
        xk yk hxk hyk rfl rfl rfl rfl (i := 0) (by omega)
        (r := fiveSixteenths) (by simp [xk])
        (by change (5 / 16 : ℝ) ≤ 1 / 2; norm_num)
      ext
      rw [show h = OrientableIntervalHomeo.ofKnots (by omega : 2 ≤ 3)
        xk yk hxk hyk rfl rfl rfl rfl from rfl, hseg]
      simp [xk, yk, half, fourFifths, fiveSixteenths]
      norm_num
    have h_symm : h.toHomeomorph.symm half = fiveSixteenths := by
      apply h.toHomeomorph.injective
      simpa using h_five.symm
    rw [h_symm, mem_ambientCurveVoronoiCell_iff]
    refine ⟨⟨fiveSixteenths, rfl⟩, fun j => ?_, fun j hj => ?_⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
      have hf5 : f.toFun fiveSixteenths = EuclideanSpace.single 0 10 := by
        rw [hf_seg0 fiveSixteenths (by change (5 / 16 : ℝ) ≤ 1 / 2; norm_num)]
        ext c
        fin_cases c
        · simp [u, EuclideanSpace.single, fiveSixteenths]; norm_num
        · simp [u, EuclideanSpace.single, fiveSixteenths]
      rw [hf5]
      fin_cases j
      · simp [f, u, EuclideanSpace.single]
      · simp [f, u, EuclideanSpace.single]; norm_num
      · exact le_rfl
    · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
      have hf5 : f.toFun fiveSixteenths = EuclideanSpace.single 0 10 := by
        rw [hf_seg0 fiveSixteenths (by change (5 / 16 : ℝ) ≤ 1 / 2; norm_num)]
        ext c
        fin_cases c
        · simp [u, EuclideanSpace.single, fiveSixteenths]; norm_num
        · simp [u, EuclideanSpace.single, fiveSixteenths]
      rw [hf5]
      fin_cases j
      · simp [f, u, EuclideanSpace.single]
      · simp [f, u, EuclideanSpace.single]; norm_num
      · exact absurd hj (by decide)
  rw [isTraversalSet_iff] at hTrav
  exact hTrav.2.2.2 1 (by omega) 1 (by omega) h12 h21

end Papers.arxiv_2607_03112
