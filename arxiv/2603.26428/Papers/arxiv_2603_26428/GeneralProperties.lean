module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Semenov, A. A. Tuzhilin, "Classical
   and continuous Gromov-Hausdorff distances", arXiv:2603.26428,
   https://arxiv.org/abs/2603.26428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.26428/README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.Weak
public import Papers.arxiv_2603_26428.Preliminaries

/-!
# General Properties of Modified Gromov–Hausdorff Distances

This module formalizes Section 2 of K. V. Semenov and A. A. Tuzhilin, "Classical and continuous
Gromov–Hausdorff distances" (`arXiv:2603.26428v1`), establishing the general metric and geometric
properties shared by all four Gromov–Hausdorff distance variants $d_{\mathrm{GH}},
d_{\mathrm{GH}}^{\mathrm{us}}, d_{\mathrm{GH}}^{\mathrm{ls}}, d_{\mathrm{GH}}^{\mathrm{rc}}$, their
descent to `GromovHausdorff.GHSpace`, the geometry of the cone $\gamma(t) = t X$, and the
categorical correspondence generalization $d_{\mathrm{GH}}^g$ together with an isometry-invariant
counterexample and scale-compatibility repair for rescaling properties.

## Main declarations

- `ghEDist_self`, `ghEDist_comm`, `ghEDist_triangle`, `usGHEDist_self`, `usGHEDist_comm`,
  `usGHEDist_triangle`, `lsGHEDist_self`, `lsGHEDist_comm`, `lsGHEDist_triangle`,
  `rcGHEDist_self`, `rcGHEDist_comm`, `rcGHEDist_triangle`: per-variant pseudometric axioms.
- `genGHEDistGHSpace`, `genGHEDistGHSpace_toGHSpace`, `genGHEDistGHSpace_classical_eq_edist`:
  descent of $d_{\mathrm{GH}}^{\mathrm{gen}}$ to `GromovHausdorff.GHSpace` and `edist` comparison.
- `ScaledMetric`, `scaledMetricHomeomorph`, `scaledMetricZeroIsometryEquiv`,
  `ediam_scaledMetric_pos`, `ediam_scaledMetric`, `diam_scaledMetric`: $\lambda X$, $0 X \simeq_i
  \Delta_1$, and diameter scaling laws.
- `two_mul_genGHEDist_subsingleton_left`, `two_mul_genGHEDist_punit_left`,
  `edistortion_univ_eq_max_ediam`, `two_mul_genGHEDist_le_max_ediam`,
  `edist_ediam_le_two_mul_genGHEDist`, `ofReal_abs_diam_sub_le_two_mul_genGHEDist`,
  `two_mul_genGHEDist_scaledMetric`, `sum_genGHEDist_scaledMetric_partition`,
  `genGHEDist_le_sum_chain`, `eVariationOn_toGHSpace_scaledMetric`,
  `genGHEDist_scaledMetric_pos`, `genGHEDist_scaledMetric_of_bounded`,
  `genGHEDist_eq_ofReal_ghDist_of_discrete`, `tendsto_ghEDist_of_tendsto_genGHEDist`: elementary
  properties, geodesic optimality and `eVariationOn` arc-length of $t \mapsto t X$, homogeneity,
  discrete coincidence, and convergence comparison.
- `CorrespondenceFamily`, `genCorrespondenceFamily`, `BundledNonemptyMetric`,
  `CorrespondenceCategory`, `gGHEDist`: correspondence families, categories, and
  $d_{\mathrm{GH}}^g$.
- `leTwoCorrespondenceFamily`, `isometryEquiv_mem_leTwoCorrespondenceFamily`,
  `two_mul_gGHEDist_leTwo_scaledMetric_ne`, `gGHEDist_leTwo_scaledMetric_ne`, `IsScaleCompatible`,
  `isScaleCompatible_genCorrespondenceFamily`, `two_mul_gGHEDist_scaledMetric`,
  `gGHEDist_scaledMetric_pos`, `gGHEDist_scaledMetric_of_bounded`: counterexample to unguarded
  rescaling for $d_{\mathrm{GH}}^g$ and scale-compatibility repair.

## Source correspondence

- `\label{thm:AllGenPseudometrics}`: `ghEDist_self`, `ghEDist_comm`, `ghEDist_triangle`,
  `usGHEDist_self`, `usGHEDist_comm`, `usGHEDist_triangle`, `lsGHEDist_self`, `lsGHEDist_comm`,
  `lsGHEDist_triangle`, `rcGHEDist_self`, `rcGHEDist_comm`, `rcGHEDist_triangle`,
  `genGHEDistGHSpace_self`, `genGHEDistGHSpace_comm`, `genGHEDistGHSpace_triangle`
- `\label{cor:IsomZedoGH}`: `ghEDist_eq_zero_of_isIsometric`, `usGHEDist_eq_zero_of_isIsometric`,
  `lsGHEDist_eq_zero_of_isIsometric`, `rcGHEDist_eq_zero_of_isIsometric`, `genGHEDistGHSpace`,
  `genGHEDistGHSpace_def`, `genGHEDistGHSpace_toGHSpace`, `genGHEDistGHSpace_classical_eq_edist`
- Section 2 diameter and rescaling (lines 383–388): `ScaledMetric`,
  `scaledMetricHomeomorph`, `scaledMetricZeroIsometryEquiv`, `ediam_scaledMetric_pos`,
  `ediam_scaledMetric`, `diam_scaledMetric`
- `\label{prop:GHelementProps:1}`: `two_mul_genGHEDist_subsingleton_left`,
  `two_mul_genGHEDist_punit_left`, `two_mul_genGHEDist_punit_right`
- `\label{prop:GHelementProps:2}`: `edistortion_univ_eq_max_ediam`,
  `two_mul_genGHEDist_le_max_ediam`
- `\label{prop:GHelementProps:3}`: `ediam_le_ediam_add_two_mul_genGHEDist`,
  `edist_ediam_le_two_mul_genGHEDist`, `ofReal_abs_diam_sub_le_two_mul_genGHEDist`
- `\label{prop:GHelementProps:4}`: `two_mul_genGHEDist_scaledMetric`,
  `sum_genGHEDist_scaledMetric_partition`, `genGHEDist_le_sum_chain`,
  `sum_genGHEDist_scaledMetric_le_chain`, `eVariationOn_toGHSpace_scaledMetric`
- `\label{prop:GHelementProps:5}`: `genGHEDist_scaledMetric_pos`,
  `genGHEDist_scaledMetric_of_bounded`
- `\label{prop:GHelementProps:6}`: `usGHEDist_eq_ghEDist_of_discrete`,
  `lsGHEDist_eq_ghEDist_of_discrete`, `rcGHEDist_eq_ghEDist_of_discrete`,
  `genGHEDist_eq_ofReal_ghDist_of_discrete`
- `\label{prop:GHelementProps:7}`: `tendsto_ghEDist_of_tendsto_genGHEDist`
- Section 2, Remark 2.4 (lines 424–438): `CorrespondenceFamily`, `genCorrespondenceFamily`,
  `BundledNonemptyMetric`, `CorrespondenceCategory`, `gGHEDist`, `gGHEDist_def`,
  `gGHEDist_genCorrespondenceFamily`, `gGHEDist_self`, `gGHEDist_comm`, `gGHEDist_triangle`,
  `ghEDist_le_gGHEDist`, `two_mul_gGHEDist_subsingleton_left`, `two_mul_gGHEDist_punit_left`,
  `two_mul_gGHEDist_le_max_ediam`, `edist_ediam_le_two_mul_gGHEDist`,
  `ofReal_abs_diam_sub_le_two_mul_gGHEDist`, `tendsto_ghEDist_of_tendsto_gGHEDist`,
  `leTwoCorrespondenceFamily`, `isometryEquiv_mem_leTwoCorrespondenceFamily`,
  `two_mul_gGHEDist_leTwo_scaledMetric_ne`, `gGHEDist_leTwo_scaledMetric_ne`, `IsScaleCompatible`,
  `isScaleCompatible_genCorrespondenceFamily`, `two_mul_gGHEDist_scaledMetric`,
  `gGHEDist_scaledMetric_pos`, `gGHEDist_scaledMetric_of_bounded`
-/

@[expose] public section

open scoped ENNReal NNReal Topology

universe u v w

namespace Papers.arxiv_2603_26428

private lemma two_mul_div_two (x : ℝ≥0∞) : 2 * (x / 2) = x := by
  rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma mul_two_div_two (x : ℝ≥0∞) : (2 * x) / 2 = x := by
  rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

private lemma edist_ofReal_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub a hb, ← ENNReal.ofReal_sub b ha]
  rcases le_total a b with hab | hba
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab), zero_max, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba), max_zero,
      abs_of_nonneg (sub_nonneg.mpr hba)]

section PseudometricSpecializationsAndGHSpace

/-- Self-distance vanishes for the classical Gromov–Hausdorff distance `ghEDist`. -/
@[simp] theorem ghEDist_self (X : Type u) [MetricSpace X] [Nonempty X] : ghEDist X X = 0 :=
  genGHEDist_self .classical X

/-- Symmetry of the classical Gromov–Hausdorff distance `ghEDist` on nonempty metric spaces. -/
theorem ghEDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] : ghEDist X Y = ghEDist Y X := genGHEDist_comm .classical X Y

/-- Triangle inequality for `ghEDist` on nonempty metric spaces. -/
theorem ghEDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    ghEDist X Z ≤ ghEDist X Y + ghEDist Y Z := genGHEDist_triangle .classical X Y Z

/-- Isometric nonempty metric spaces have zero `ghEDist`. -/
theorem ghEDist_eq_zero_of_isIsometric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) : ghEDist X Y = 0 :=
  genGHEDist_eq_zero_of_isIsometric .classical hXY

/-- Self-distance vanishes for the upper semicontinuous Gromov–Hausdorff distance `usGHEDist`. -/
@[simp] theorem usGHEDist_self (X : Type u) [MetricSpace X] [Nonempty X] : usGHEDist X X = 0 :=
  genGHEDist_self .upperSemicontinuous X

/-- Symmetry of `usGHEDist` on nonempty metric spaces. -/
theorem usGHEDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] : usGHEDist X Y = usGHEDist Y X :=
  genGHEDist_comm .upperSemicontinuous X Y

/-- Triangle inequality for `usGHEDist` on nonempty metric spaces. -/
theorem usGHEDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    usGHEDist X Z ≤ usGHEDist X Y + usGHEDist Y Z := genGHEDist_triangle .upperSemicontinuous X Y Z

/-- Isometric nonempty metric spaces have zero `usGHEDist`. -/
theorem usGHEDist_eq_zero_of_isIsometric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) : usGHEDist X Y = 0 :=
  genGHEDist_eq_zero_of_isIsometric .upperSemicontinuous hXY

/-- Self-distance vanishes for the lower semicontinuous Gromov–Hausdorff distance `lsGHEDist`. -/
@[simp] theorem lsGHEDist_self (X : Type u) [MetricSpace X] [Nonempty X] : lsGHEDist X X = 0 :=
  genGHEDist_self .lowerSemicontinuous X

/-- Symmetry of `lsGHEDist` on nonempty metric spaces. -/
theorem lsGHEDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] : lsGHEDist X Y = lsGHEDist Y X :=
  genGHEDist_comm .lowerSemicontinuous X Y

/-- Triangle inequality for `lsGHEDist` on nonempty metric spaces. -/
theorem lsGHEDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    lsGHEDist X Z ≤ lsGHEDist X Y + lsGHEDist Y Z := genGHEDist_triangle .lowerSemicontinuous X Y Z

/-- Isometric nonempty metric spaces have zero `lsGHEDist`. -/
theorem lsGHEDist_eq_zero_of_isIsometric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) : lsGHEDist X Y = 0 :=
  genGHEDist_eq_zero_of_isIsometric .lowerSemicontinuous hXY

/-- Self-distance vanishes for the $R$-continuous Gromov–Hausdorff distance `rcGHEDist`. -/
@[simp] theorem rcGHEDist_self (X : Type u) [MetricSpace X] [Nonempty X] : rcGHEDist X X = 0 :=
  genGHEDist_self .continuous X

/-- Symmetry of `rcGHEDist` on nonempty metric spaces. -/
theorem rcGHEDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] : rcGHEDist X Y = rcGHEDist Y X := genGHEDist_comm .continuous X Y

/-- Triangle inequality for `rcGHEDist` on nonempty metric spaces. -/
theorem rcGHEDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    rcGHEDist X Z ≤ rcGHEDist X Y + rcGHEDist Y Z := genGHEDist_triangle .continuous X Y Z

/-- Isometric nonempty metric spaces have zero `rcGHEDist`. -/
theorem rcGHEDist_eq_zero_of_isIsometric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) : rcGHEDist X Y = 0 :=
  genGHEDist_eq_zero_of_isIsometric .continuous hXY

/-- Descent of `genGHEDist` to Mathlib's space `GromovHausdorff.GHSpace` of isometry classes of
nonempty compact metric spaces. -/
noncomputable def genGHEDistGHSpace (v : GHVariant) (p q : GromovHausdorff.GHSpace) : ℝ≥0∞ :=
  genGHEDist v p.Rep q.Rep

/-- Equational unfolding of `genGHEDistGHSpace`. -/
theorem genGHEDistGHSpace_def (v : GHVariant) (p q : GromovHausdorff.GHSpace) :
    genGHEDistGHSpace v p q = genGHEDist v p.Rep q.Rep := rfl

/-- `genGHEDistGHSpace` on `GromovHausdorff.toGHSpace` classes recovers `genGHEDist`. -/
@[simp] theorem genGHEDistGHSpace_toGHSpace (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    genGHEDistGHSpace v (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace Y) =
      genGHEDist v X Y :=
  genGHEDist_congr v
    (isIsometric_iff.mpr (GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GromovHausdorff.toGHSpace X).toGHSpace_rep))
    (isIsometric_iff.mpr (GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GromovHausdorff.toGHSpace Y).toGHSpace_rep))

/-- Self-distance vanishes for `genGHEDistGHSpace` on `GromovHausdorff.GHSpace`. -/
@[simp] theorem genGHEDistGHSpace_self (v : GHVariant) (p : GromovHausdorff.GHSpace) :
    genGHEDistGHSpace v p p = 0 := genGHEDist_self v p.Rep

/-- Symmetry of `genGHEDistGHSpace` on `GromovHausdorff.GHSpace`. -/
theorem genGHEDistGHSpace_comm (v : GHVariant) (p q : GromovHausdorff.GHSpace) :
    genGHEDistGHSpace v p q = genGHEDistGHSpace v q p := genGHEDist_comm v p.Rep q.Rep

/-- Triangle inequality for `genGHEDistGHSpace` on `GromovHausdorff.GHSpace`. -/
theorem genGHEDistGHSpace_triangle (v : GHVariant) (p q r : GromovHausdorff.GHSpace) :
    genGHEDistGHSpace v p r ≤ genGHEDistGHSpace v p q + genGHEDistGHSpace v q r :=
  genGHEDist_triangle v p.Rep q.Rep r.Rep

/-- On `GromovHausdorff.GHSpace`, `.classical` of `genGHEDistGHSpace` coincides with `edist`. -/
theorem genGHEDistGHSpace_classical_eq_edist (p q : GromovHausdorff.GHSpace) :
    genGHEDistGHSpace .classical p q = edist p q := by
  rw [genGHEDistGHSpace_def, genGHEDist_classical, ghEDist_eq_ofReal_ghDist,
    ← GromovHausdorff.dist_ghDist, edist_dist]

end PseudometricSpecializationsAndGHSpace

section RescaledMetric

/-- Rescaled metric space $\lambda X$: equals $X$ with distances multiplied by $c$ when $0 < c$,
and collapses to a one-point space when $c \le 0$ (modeling $0 X = \Delta_1$). -/
def ScaledMetric (c : ℝ) (X : Type u) : Type u :=
  if 0 < c then X else PUnit.{u + 1}

/-- Equational unfolding of `ScaledMetric`. -/
theorem scaledMetric_def (c : ℝ) (X : Type u) :
    ScaledMetric c X = (if 0 < c then X else PUnit.{u + 1}) := rfl

private lemma cast_scaled_pos_inv {c : ℝ} (hc : 0 < c) {X : Type u} (x : X) :
    cast (ite_eq_left hc) (cast (ite_eq_left hc).symm x : ScaledMetric c X) = x :=
  (cast_cast (ite_eq_left hc).symm (ite_eq_left hc) x).trans (cast_eq _ x)

private lemma cast_scaled_pos_inv' {c : ℝ} (hc : 0 < c) {X : Type u} (u : ScaledMetric c X) :
    (cast (ite_eq_left hc).symm (cast (ite_eq_left hc) u : X) : ScaledMetric c X) = u :=
  (cast_cast (ite_eq_left hc) (ite_eq_left hc).symm u).trans (cast_eq _ u)

private lemma subsingleton_scaledMetric_of_not_pos {c : ℝ} (hc : ¬ 0 < c) (X : Type u) :
    Subsingleton (ScaledMetric c X) :=
  ⟨fun u v ↦ by
    have hu : (cast (ite_eq_right hc).symm (cast (ite_eq_right hc) u : PUnit.{u + 1}) :
        ScaledMetric c X) = u :=
      (cast_cast (ite_eq_right hc) (ite_eq_right hc).symm u).trans (cast_eq _ u)
    have hv : (cast (ite_eq_right hc).symm (cast (ite_eq_right hc) v : PUnit.{u + 1}) :
        ScaledMetric c X) = v :=
      (cast_cast (ite_eq_right hc) (ite_eq_right hc).symm v).trans (cast_eq _ v)
    rw [← hu, ← hv, Subsingleton.elim (cast (ite_eq_right hc) u) (cast (ite_eq_right hc) v)]⟩

/-- Metric space structure on `ScaledMetric c X`: scales distances by $c$ when $0 < c$, and assigns
zero distance on the one-point space when $c \le 0$. -/
noncomputable instance instMetricSpaceScaledMetric (c : ℝ) (X : Type u) [MetricSpace X] :
    MetricSpace (ScaledMetric c X) where
  dist u v := if hc : 0 < c then c * dist (cast (ite_eq_left hc) u) (cast (ite_eq_left hc) v) else 0
  dist_self u := by split_ifs with hc <;> simp
  dist_comm u v := by
    split_ifs with hc
    · rw [dist_comm]
    · rfl
  dist_triangle u v w := by
    split_ifs with hc
    · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.le
    · simp
  eq_of_dist_eq_zero {u v} h := by
    split_ifs at h with hc
    · have h0 := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')
      rw [← cast_scaled_pos_inv' hc u, ← cast_scaled_pos_inv' hc v, h0]
    · exact (subsingleton_scaledMetric_of_not_pos hc X).elim u v

private lemma dist_scaledMetric_pos {c : ℝ} (hc : 0 < c) {X : Type u} [MetricSpace X]
    (u v : ScaledMetric c X) :
    dist u v = c * dist (cast (ite_eq_left hc) u) (cast (ite_eq_left hc) v) := by
  change (if h : 0 < c then c * dist (cast (ite_eq_left h) u) (cast (ite_eq_left h) v) else 0) = _
  split_ifs; rfl

private lemma dist_scaledMetric_nonpos {c : ℝ} (hc : ¬ 0 < c) {X : Type u} [MetricSpace X]
    (u v : ScaledMetric c X) : dist u v = 0 := by
  change (if h : 0 < c then c * dist (cast (ite_eq_left h) u) (cast (ite_eq_left h) v) else 0) = 0
  split_ifs; rfl

/-- `ScaledMetric c X` is nonempty whenever $X$ is nonempty. -/
instance instNonemptyScaledMetric (c : ℝ) (X : Type u) [Nonempty X] :
    Nonempty (ScaledMetric c X) :=
  if hc : 0 < c then ⟨cast (ite_eq_left hc).symm (Classical.arbitrary X)⟩
  else ⟨cast (ite_eq_right hc).symm PUnit.unit⟩

/-- `ScaledMetric 0 X` is a subsingleton space. -/
instance instSubsingletonScaledMetricZero (X : Type u) : Subsingleton (ScaledMetric 0 X) :=
  subsingleton_scaledMetric_of_not_pos (lt_irrefl 0) X

/-- `ScaledMetric 0 X` is nonempty for any type $X$. -/
instance instNonemptyScaledMetricZero (X : Type u) : Nonempty (ScaledMetric 0 X) :=
  ⟨cast (ite_eq_right (lt_irrefl (0 : ℝ))).symm PUnit.unit⟩

/-- Canonical homeomorphism $X \simeq_t \lambda X$ given by the underlying identity map for
$\lambda > 0$. -/
noncomputable def scaledMetricHomeomorph {c : ℝ} (hc : 0 < c) (X : Type u) [MetricSpace X] :
    X ≃ₜ ScaledMetric c X where
  toFun x := cast (ite_eq_left hc).symm x
  invFun u := cast (ite_eq_left hc) u
  left_inv x := by exact cast_scaled_pos_inv hc x
  right_inv u := by exact cast_scaled_pos_inv' hc u
  continuous_toFun := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / c, div_pos hε hc, fun x' hx' ↦ ?_⟩
    rw [dist_scaledMetric_pos hc, cast_scaled_pos_inv hc, cast_scaled_pos_inv hc]
    exact (mul_lt_mul_of_pos_left hx' hc).trans_eq (mul_div_cancel₀ ε hc.ne')
  continuous_invFun := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨c * ε, mul_pos hc hε, fun u' hu' ↦ ?_⟩
    rw [dist_scaledMetric_pos hc] at hu'
    exact lt_of_mul_lt_mul_left hu' hc.le

/-- Distance formula for `scaledMetricHomeomorph`: distances are multiplied by $c$. -/
@[simp] theorem dist_scaledMetricHomeomorph {c : ℝ} (hc : 0 < c) {X : Type u} [MetricSpace X]
    (x y : X) :
    dist (scaledMetricHomeomorph hc X x) (scaledMetricHomeomorph hc X y) = c * dist x y := by
  change dist (cast (ite_eq_left hc).symm x : ScaledMetric c X)
    (cast (ite_eq_left hc).symm y : ScaledMetric c X) = c * dist x y
  rw [dist_scaledMetric_pos hc, cast_scaled_pos_inv hc, cast_scaled_pos_inv hc]

/-- Inverse distance formula for `scaledMetricHomeomorph`. -/
@[simp] theorem dist_scaledMetricHomeomorph_symm {c : ℝ} (hc : 0 < c) {X : Type u} [MetricSpace X]
    (u v : ScaledMetric c X) :
    c * dist ((scaledMetricHomeomorph hc X).symm u) ((scaledMetricHomeomorph hc X).symm v) =
      dist u v := (dist_scaledMetric_pos hc u v).symm

/-- Extended distance formula for `scaledMetricHomeomorph` when $0 < c$. -/
@[simp] theorem edist_scaledMetricHomeomorph {c : ℝ} (hc : 0 < c) {X : Type u} [MetricSpace X]
    (x y : X) : edist (scaledMetricHomeomorph hc X x) (scaledMetricHomeomorph hc X y) =
      ENNReal.ofReal c * edist x y := by
  rw [edist_dist, dist_scaledMetricHomeomorph, ENNReal.ofReal_mul hc.le, ← edist_dist]

/-- Isometric equivalence $0 X \simeq_i \Delta_1$ between $0 X$ and the one-point space `PUnit`. -/
noncomputable def scaledMetricZeroIsometryEquiv (X : Type u) [MetricSpace X] :
    ScaledMetric 0 X ≃ᵢ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := cast (ite_eq_right (lt_irrefl (0 : ℝ))).symm PUnit.unit
  left_inv u := by exact Subsingleton.elim _ u
  right_inv p := by exact Subsingleton.elim _ p
  isometry_toFun := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    rw [dist_scaledMetric_nonpos (lt_irrefl 0) u v]; simp

/-- `ScaledMetric c X` inherits boundedness from $X$. -/
instance instBoundedSpaceScaledMetric (c : ℝ) (X : Type u) [MetricSpace X] [BoundedSpace X] :
    BoundedSpace (ScaledMetric c X) where
  bounded_univ := by
    rw [Metric.isBounded_iff]
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
    by_cases hc : 0 < c
    · refine ⟨c * max C 0, fun u _ v _ ↦ ?_⟩
      rw [dist_scaledMetric_pos hc]
      exact mul_le_mul_of_nonneg_left
        ((hC (Set.mem_univ _) (Set.mem_univ _)).trans (le_max_left C 0)) hc.le
    · exact ⟨0, fun u _ v _ ↦ (dist_scaledMetric_nonpos hc u v).le⟩

/-- `ScaledMetric c X` inherits compactness from $X$. -/
instance instCompactSpaceScaledMetric (c : ℝ) (X : Type u) [MetricSpace X] [CompactSpace X] :
    CompactSpace (ScaledMetric c X) :=
  if hc : 0 < c then (scaledMetricHomeomorph hc X).compactSpace
  else @Finite.compactSpace _ _ (@Finite.of_subsingleton _
    (subsingleton_scaledMetric_of_not_pos hc X))

/-- Extended diameter scaling law $\mathrm{ediam}(\lambda X) = \lambda\,\mathrm{ediam}(X)$ for
$\lambda > 0$. -/
theorem ediam_scaledMetric_pos {c : ℝ} (hc : 0 < c) (X : Type u) [MetricSpace X] :
    Metric.ediam (Set.univ : Set (ScaledMetric c X)) =
      ENNReal.ofReal c * Metric.ediam (Set.univ : Set X) := by
  let e := scaledMetricHomeomorph hc X
  refine le_antisymm (Metric.ediam_le fun u _ v _ ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    rw [edist_scaledMetricHomeomorph hc]
    exact mul_le_mul_of_nonneg_left
      (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)) zero_le
  · rw [Metric.ediam, ENNReal.mul_iSup]
    refine iSup_le fun x ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun _ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun y ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun _ ↦ ?_
    rw [← edist_scaledMetricHomeomorph hc]
    exact Metric.edist_le_ediam_of_mem (Set.mem_univ (e x)) (Set.mem_univ (e y))

/-- Extended diameter scaling law $\mathrm{ediam}(\lambda X) = \lambda\,\mathrm{ediam}(X)$ for
$\lambda \ge 0$ when $X$ has finite extended diameter. -/
theorem ediam_scaledMetric {c : ℝ} (hc : 0 ≤ c) (X : Type u) [MetricSpace X]
    (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤) :
    Metric.ediam (Set.univ : Set (ScaledMetric c X)) =
      ENNReal.ofReal c * Metric.ediam (Set.univ : Set X) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [Metric.ediam_subsingleton Set.subsingleton_of_subsingleton, ← ENNReal.ofReal_toReal hdiam,
      ← ENNReal.ofReal_mul le_rfl, zero_mul, ENNReal.ofReal_zero]
  · exact ediam_scaledMetric_pos hc_pos X

/-- Real diameter scaling law $\mathrm{diam}(\lambda X) = \lambda\,\mathrm{diam}(X)$ for
$\lambda \ge 0$ on bounded metric spaces. -/
theorem diam_scaledMetric {c : ℝ} (hc : 0 ≤ c) (X : Type u) [MetricSpace X] [BoundedSpace X] :
    Metric.diam (Set.univ : Set (ScaledMetric c X)) = c * Metric.diam (Set.univ : Set X) := by
  have hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  rw [Metric.diam, ediam_scaledMetric hc X hdiam, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ← Metric.diam]

end RescaledMetric

section ElementaryProperties

private lemma eq_singleton_univ_of_subsingleton_left {P : Type u} {X : Type v}
    [Subsingleton P] {S : Set (Set (P × X))} (hsub : S ⊆ correspondences P X) (hne : S.Nonempty) :
    S = {Set.univ} := by
  have huniv : ∀ R ∈ S, R = Set.univ := fun R hR ↦ by
    ext ⟨p, x⟩; simp only [Set.mem_univ, iff_true]
    obtain ⟨p', hp'⟩ := (mem_correspondences_iff.mp (hsub hR)).2 x
    rwa [Subsingleton.elim p p']
  obtain ⟨R₀, hR₀⟩ := hne
  exact Set.Subset.antisymm (fun R hR ↦ Set.mem_singleton_iff.mpr (huniv R hR))
    (huniv R₀ hR₀ ▸ Set.singleton_subset_iff.mpr hR₀)

private lemma edistortion_univ_subsingleton_left (P : Type u) (X : Type v)
    [PseudoMetricSpace P] [Nonempty P] [Subsingleton P] [PseudoMetricSpace X] :
    Metric.edistortion (Set.univ : Set (P × X)) = Metric.ediam (Set.univ : Set X) := by
  refine le_antisymm (Metric.edistortion_le_iff.mpr ?_) (Metric.ediam_le fun x _ x' _ ↦ ?_)
  · rintro ⟨p, x⟩ - ⟨p', x'⟩ -
    rw [Subsingleton.elim p p', dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ x')
  · obtain ⟨p₀⟩ := ‹Nonempty P›
    have hle := Metric.edist_dist_le_edistortion (R := (Set.univ : Set (P × X)))
      (p := (p₀, x)) (q := (p₀, x')) (Set.mem_univ _) (Set.mem_univ _)
    rwa [dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg, ← edist_dist] at hle

/-- Twice any modified Gromov–Hausdorff distance from a nonempty subsingleton space $P$ to $X$
equals $\mathrm{ediam}(X)$. -/
theorem two_mul_genGHEDist_subsingleton_left (v : GHVariant) (P : Type u) (X : Type w)
    [MetricSpace P] [Nonempty P] [Subsingleton P] [MetricSpace X] [Nonempty X] :
    2 * genGHEDist v P X = Metric.ediam (Set.univ : Set X) := by
  rw [genGHEDist_eq_half_iInf_edistortion, two_mul_div_two,
    eq_singleton_univ_of_subsingleton_left (genCorrespondences_subset_correspondences v)
      (genCorrespondences_nonempty v P X),
    iInf_singleton, edistortion_univ_subsingleton_left]

/-- Twice any modified Gromov–Hausdorff distance from the one-point space $\Delta_1$ (`PUnit`) to
$X$ equals $\mathrm{ediam}(X)$. -/
theorem two_mul_genGHEDist_punit_left (v : GHVariant) (X : Type u) [MetricSpace X] [Nonempty X] :
    2 * genGHEDist v PUnit.{w + 1} X = Metric.ediam (Set.univ : Set X) :=
  two_mul_genGHEDist_subsingleton_left v PUnit.{w + 1} X

/-- Symmetric form: $2 d_{\mathrm{GH}}^{\mathrm{gen}}(X, \Delta_1) = \mathrm{ediam}(X)$. -/
theorem two_mul_genGHEDist_punit_right (v : GHVariant) (X : Type u)
    [MetricSpace X] [Nonempty X] :
    2 * genGHEDist v X PUnit.{w + 1} = Metric.ediam (Set.univ : Set X) := by
  rw [genGHEDist_comm, two_mul_genGHEDist_punit_left]

/-- On nonempty pseudometric spaces $X$ and $Y$, the extended distortion of $X \times Y$ equals
$\max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$. -/
theorem edistortion_univ_eq_max_ediam (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] :
    Metric.edistortion (Set.univ : Set (X × Y)) =
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) := by
  refine le_antisymm (Metric.edistortion_le_iff.mpr ?_) (max_le ?_ ?_)
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ -
    have habs : |dist x x' - dist y y'| ≤ max (dist x x') (dist y y') :=
      abs_le.mpr ⟨by linarith [(dist_nonneg : 0 ≤ dist x x'), le_max_right (dist x x') (dist y y')],
        by linarith [(dist_nonneg : 0 ≤ dist y y'), le_max_left (dist x x') (dist y y')]⟩
    calc
      edist (dist x x') (dist y y') = ENNReal.ofReal |dist x x' - dist y y'| := by
        rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (max (dist x x') (dist y y')) := ENNReal.ofReal_le_ofReal habs
      _ = max (edist x x') (edist y y') := by
        rcases le_total (dist x x') (dist y y') with hle | hge
        · rw [max_eq_right hle, edist_dist, edist_dist,
            max_eq_right (ENNReal.ofReal_le_ofReal hle)]
        · rw [max_eq_left hge, edist_dist, edist_dist,
            max_eq_left (ENNReal.ofReal_le_ofReal hge)]
      _ ≤ max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) :=
        max_le_max (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ x'))
          (Metric.edist_le_ediam_of_mem (Set.mem_univ y) (Set.mem_univ y'))
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine Metric.ediam_le fun x _ x' _ ↦ ?_
    have hle := Metric.edist_dist_le_edistortion (R := (Set.univ : Set (X × Y)))
      (p := (x, y₀)) (q := (x', y₀)) (Set.mem_univ _) (Set.mem_univ _)
    rwa [dist_self, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, ← edist_dist] at hle
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine Metric.ediam_le fun y _ y' _ ↦ ?_
    have hle := Metric.edist_dist_le_edistortion (R := (Set.univ : Set (X × Y)))
      (p := (x₀, y)) (q := (x₀, y')) (Set.mem_univ _) (Set.mem_univ _)
    rwa [dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg, ← edist_dist] at hle

private lemma iInf_edistortion_le_max_ediam {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y]
    {S : Set (Set (X × Y))} (hne : S.Nonempty) :
    (⨅ R ∈ S, Metric.edistortion R) ≤
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) :=
  let ⟨R₀, hR₀⟩ := hne
  iInf₂_le_of_le R₀ hR₀
    ((edistortion_mono_subset (Set.subset_univ R₀)).trans_eq (edistortion_univ_eq_max_ediam X Y))

/-- Diameter upper bound: $2 d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y) \le
\max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$ on nonempty metric spaces. -/
theorem two_mul_genGHEDist_le_max_ediam (v : GHVariant) (X : Type u) (Y : Type w)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    2 * genGHEDist v X Y ≤
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) := by
  rw [genGHEDist_eq_half_iInf_edistortion, two_mul_div_two]
  exact iInf_edistortion_le_max_ediam (genCorrespondences_nonempty v X Y)

private lemma biInf_edistortion_eq_iInf_subtype {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (S : Set (Set (X × Y))) :
    (⨅ R ∈ S, Metric.edistortion R) = ⨅ R : S, Metric.edistortion R.1 :=
  le_antisymm (le_iInf fun R ↦ iInf₂_le R.1 R.2)
    (le_iInf₂ fun R hR ↦ iInf_le (fun T : S ↦ Metric.edistortion T.1) ⟨R, hR⟩)

private lemma ediam_le_ediam_add_iInf_edistortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {S : Set (Set (X × Y))}
    (hsub : S ⊆ correspondences X Y) :
    Metric.ediam (Set.univ : Set X) ≤
      Metric.ediam (Set.univ : Set Y) + ⨅ R ∈ S, Metric.edistortion R := by
  by_cases hne : S.Nonempty
  · let _ : Nonempty S := hne.to_subtype
    rw [biInf_edistortion_eq_iInf_subtype S, ENNReal.add_iInf]
    refine le_iInf fun R ↦ Metric.ediam_le fun x _ x' _ ↦ ?_
    have hcorr := mem_correspondences_iff.mp (hsub R.2)
    obtain ⟨y, hxy⟩ := hcorr.1 x; obtain ⟨y', hxy'⟩ := hcorr.1 x'
    calc
      edist x x' ≤ ENNReal.ofReal (dist y y' + |dist x x' - dist y y'|) := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (dist x x' - dist y y')])
      _ = edist y y' + edist (dist x x') (dist y y') := by
        rw [ENNReal.ofReal_add dist_nonneg (abs_nonneg _), ← edist_dist y y',
          edist_dist (dist x x') (dist y y'), Real.dist_eq]
      _ ≤ Metric.ediam (Set.univ : Set Y) + Metric.edistortion R.1 :=
        add_le_add (Metric.edist_le_ediam_of_mem (Set.mem_univ y) (Set.mem_univ y'))
          (Metric.edist_dist_le_edistortion hxy hxy')
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma edist_le_of_add_bounds {a b D : ℝ≥0∞} (ha : a ≠ ⊤)
    (hab : a ≤ b + D) (hba : b ≤ a + D) : edist a b ≤ D := by
  by_cases hb : b = ⊤
  · rw [hb] at hba; rw [(ENNReal.add_eq_top.mp (top_unique hba)).resolve_left ha]; exact le_top
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
      edist_ofReal_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    by_cases hD : D = ⊤
    · rw [hD]; exact le_top
    · rw [← ENNReal.ofReal_toReal hD]
      refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
      · have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hD⟩) hab
        rw [ENNReal.toReal_add hb hD] at h1; linarith
      · have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hD⟩) hba
        rw [ENNReal.toReal_add ha hD] at h2; linarith

private lemma edist_ediam_le_iInf_edistortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {S : Set (Set (X × Y))}
    (hsub : S ⊆ correspondences X Y)
    (hfin : Metric.ediam (Set.univ : Set X) ≠ ⊤ ∨ Metric.ediam (Set.univ : Set Y) ≠ ⊤) :
    edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≤
      ⨅ R ∈ S, Metric.edistortion R := by
  have hXY := ediam_le_ediam_add_iInf_edistortion hsub
  let S' : Set (Set (Y × X)) := {T | relInv T ∈ S}
  have hYX : Metric.ediam (Set.univ : Set Y) ≤
      Metric.ediam (Set.univ : Set X) + ⨅ T ∈ S', Metric.edistortion T :=
    ediam_le_ediam_add_iInf_edistortion fun T hT ↦
      mem_correspondences_iff.mpr (relInv_relInv T ▸ (mem_correspondences_iff.mp (hsub hT)).inv)
  have hinv_eq : (⨅ T ∈ S', Metric.edistortion T) = ⨅ R ∈ S, Metric.edistortion R :=
    le_antisymm
      (le_iInf₂ fun R hR ↦ iInf₂_le_of_le (relInv R) (by simpa [S'] using hR)
        (edistortion_relInv R).le)
      (le_iInf₂ fun T hT ↦ iInf₂_le_of_le (relInv T) hT (edistortion_relInv T).le)
  rw [hinv_eq] at hYX
  rcases hfin with hX | hY
  · exact edist_le_of_add_bounds hX hXY hYX
  · rw [edist_comm]; exact edist_le_of_add_bounds hY hYX hXY

/-- One-sided extended diameter bound $\mathrm{ediam}(X) \le \mathrm{ediam}(Y) +
2 d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$. -/
theorem ediam_le_ediam_add_two_mul_genGHEDist (v : GHVariant) (X : Type u) (Y : Type w)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    Metric.ediam (Set.univ : Set X) ≤
      Metric.ediam (Set.univ : Set Y) + 2 * genGHEDist v X Y := by
  rw [genGHEDist_eq_half_iInf_edistortion, two_mul_div_two]
  exact ediam_le_ediam_add_iInf_edistortion (genCorrespondences_subset_correspondences v)

/-- Diameter Lipschitz estimate: if $X$ or $Y$ has finite diameter, then
$\mathrm{edist}(\mathrm{ediam}(X), \mathrm{ediam}(Y)) \le
2 d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$. -/
theorem edist_ediam_le_two_mul_genGHEDist (v : GHVariant) (X : Type u) (Y : Type w)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (hfin : Metric.ediam (Set.univ : Set X) ≠ ⊤ ∨ Metric.ediam (Set.univ : Set Y) ≠ ⊤) :
    edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≤
      2 * genGHEDist v X Y := by
  rw [genGHEDist_eq_half_iInf_edistortion, two_mul_div_two]
  exact edist_ediam_le_iInf_edistortion (genCorrespondences_subset_correspondences v) hfin

/-- Bounded-space diameter Lipschitz estimate:
$\mathrm{ofReal}\,|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
2 d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$. -/
theorem ofReal_abs_diam_sub_le_two_mul_genGHEDist (v : GHVariant) (X : Type u) (Y : Type w)
    [MetricSpace X] [MetricSpace Y] [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y] :
    ENNReal.ofReal |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
      2 * genGHEDist v X Y := by
  have hX : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  have hY : Metric.ediam (Set.univ : Set Y) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  rw [← edist_ofReal_eq Metric.diam_nonneg Metric.diam_nonneg, Metric.diam, Metric.diam,
    ENNReal.ofReal_toReal hX, ENNReal.ofReal_toReal hY]
  exact edist_ediam_le_two_mul_genGHEDist v X Y (Or.inl hX)

private lemma edistortion_relComp_scaledMetric_le {X : Type u} [MetricSpace X]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Metric.edistortion
      (relComp (relGraph (scaledMetricHomeomorph hc₂ X))
        (relInv (relGraph (scaledMetricHomeomorph hc₁ X)))) ≤
      ENNReal.ofReal |c₁ - c₂| * Metric.ediam (Set.univ : Set X) := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨u, w⟩ ⟨x, hux, hxw⟩ ⟨u', w'⟩ ⟨x', hux', hxw'⟩
  simp only [mem_relInv_iff, mem_relGraph_iff] at hux hux' hxw hxw'
  subst hux hux' hxw hxw'
  rw [dist_scaledMetricHomeomorph hc₁, dist_scaledMetricHomeomorph hc₂, edist_dist, Real.dist_eq,
    ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg, ENNReal.ofReal_mul (abs_nonneg _), ← edist_dist]
  exact mul_le_mul_of_nonneg_left
    (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ x')) zero_le

private lemma edist_ediam_scaledMetric_eq {X : Type u} [MetricSpace X]
    (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    edist (Metric.ediam (Set.univ : Set (ScaledMetric c₁ X)))
        (Metric.ediam (Set.univ : Set (ScaledMetric c₂ X))) =
      ENNReal.ofReal |c₁ - c₂| * Metric.ediam (Set.univ : Set X) := by
  rw [ediam_scaledMetric hc₁ X hdiam, ediam_scaledMetric hc₂ X hdiam,
    ENNReal.edist_mul_right _ _ hdiam, edist_ofReal_eq hc₁ hc₂]

/-- Exact cone distance formula: if $X$ has finite extended diameter and $c_1, c_2 \ge 0$, then
$2 d_{\mathrm{GH}}^{\mathrm{gen}}(c_1 X, c_2 X) = |c_1 - c_2|\,\mathrm{ediam}(X)$. -/
theorem two_mul_genGHEDist_scaledMetric (v : GHVariant) (X : Type u) [MetricSpace X] [Nonempty X]
    (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    2 * genGHEDist v (ScaledMetric c₁ X) (ScaledMetric c₂ X) =
      ENNReal.ofReal |c₁ - c₂| * Metric.ediam (Set.univ : Set X) := by
  refine le_antisymm ?_ (edist_ediam_scaledMetric_eq hdiam hc₁ hc₂ ▸
    edist_ediam_le_two_mul_genGHEDist v _ _ (Or.inl (ediam_scaledMetric hc₁ X hdiam ▸
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiam)))
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · simp
    · rw [two_mul_genGHEDist_subsingleton_left, ediam_scaledMetric_pos hc₂_pos, zero_sub,
        abs_neg, abs_of_pos hc₂_pos]
  · rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · rw [genGHEDist_comm, two_mul_genGHEDist_subsingleton_left, ediam_scaledMetric_pos hc₁_pos,
        sub_zero, abs_of_pos hc₁_pos]
    · rw [genGHEDist_eq_half_iInf_edistortion, two_mul_div_two]
      exact iInf₂_le_of_le _ (relComp_mem_genCorrespondences
        (relGraph_homeomorph_mem_genCorrespondences v (scaledMetricHomeomorph hc₂_pos X))
        (relInv_mem_genCorrespondences_iff.mpr
          (relGraph_homeomorph_mem_genCorrespondences v (scaledMetricHomeomorph hc₁_pos X))))
        (edistortion_relComp_scaledMetric_le hc₁_pos hc₂_pos)

private lemma fin_sum_sub_telescope {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hcomm : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc :=
      fun i ↦ Fin.ext (by simp [Fin.val_castSucc])
    rw [Fin.sum_univ_castSucc]; simp_rw [hcomm]; rw [ih (fun i ↦ t i.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- Partition length additivity along the cone ray $\gamma(t) = t X$: for any monotone partition
$a = t_0 \le t_1 \le \dots \le t_n = b$ with $0 \le a$, the sum of consecutive
$d_{\mathrm{GH}}^{\mathrm{gen}}$ distances equals $d_{\mathrm{GH}}^{\mathrm{gen}}(a X, b X)$. -/
theorem sum_genGHEDist_scaledMetric_partition (v : GHVariant) (X : Type u)
    [MetricSpace X] [Nonempty X] (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (ht : Monotone t) (ht0 : t 0 = a) (htn : t (Fin.last n) = b) :
    ∑ i : Fin n, genGHEDist v (ScaledMetric (t i.castSucc) X) (ScaledMetric (t i.succ) X) =
      genGHEDist v (ScaledMetric a X) (ScaledMetric b X) := by
  have hstep : ∀ i : Fin n,
      genGHEDist v (ScaledMetric (t i.castSucc) X) (ScaledMetric (t i.succ) X) =
        ENNReal.ofReal (t i.succ - t i.castSucc) * (Metric.ediam (Set.univ : Set X) / 2) := by
    intro i
    have hi0 : 0 ≤ t i.castSucc := ha.trans (ht0 ▸ ht (Fin.zero_le i.castSucc))
    have hi1 : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
    rw [← mul_two_div_two (genGHEDist v _ _),
      two_mul_genGHEDist_scaledMetric v X hdiam hi0 (hi0.trans hi1),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi1), mul_div_assoc]
  simp_rw [hstep, ← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))),
    fin_sum_sub_telescope, htn, ht0, ← mul_div_assoc, ← abs_of_nonneg (sub_nonneg.mpr hab),
    abs_sub_comm, ← two_mul_genGHEDist_scaledMetric v X hdiam ha (ha.trans hab), mul_two_div_two]

private lemma genGHEDist_congr_idx {ι : Type*} (v : GHVariant) (γ : ι → Type u)
    [∀ i, MetricSpace (γ i)] {i₁ i₂ j₁ j₂ : ι}
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    genGHEDist v (γ i₁) (γ j₁) = genGHEDist v (γ i₂) (γ j₂) := by
  subst hi hj; rfl

/-- Polygon inequality for finite chains of nonempty metric spaces under `genGHEDist`. -/
theorem genGHEDist_le_sum_chain (v : GHVariant) {n : ℕ} (γ : Fin (n + 1) → Type u)
    [∀ i, MetricSpace (γ i)] [∀ i, Nonempty (γ i)] :
    genGHEDist v (γ 0) (γ (Fin.last n)) ≤
      ∑ i : Fin n, genGHEDist v (γ i.castSucc) (γ i.succ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hcomm : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc :=
      fun i ↦ Fin.ext (by simp [Fin.val_castSucc])
    rw [Fin.sum_univ_castSucc,
      Finset.sum_congr rfl fun i _ ↦ genGHEDist_congr_idx v γ rfl (hcomm i),
      genGHEDist_congr_idx v γ rfl (Fin.succ_last m)]
    refine (genGHEDist_triangle v (γ 0) (γ (Fin.castSucc (Fin.last m)))
      (γ (Fin.last (m + 1)))).trans ?_
    have ih' := ih (fun i ↦ γ i.castSucc)
    rw [genGHEDist_congr_idx v γ Fin.castSucc_zero rfl] at ih'
    exact add_le_add_left ih' _

/-- Shortest-path optimality of $\gamma(t) = t X$: discrete length along any monotone partition of
$[a, b]$ minimizes polygonal length among chains connecting $a X$ to $b X$ up to isometry. -/
theorem sum_genGHEDist_scaledMetric_le_chain (v : GHVariant) (X : Type u)
    [MetricSpace X] [Nonempty X] (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (ht : Monotone t) (ht0 : t 0 = a) (htn : t (Fin.last n) = b)
    {m : ℕ} (γ : Fin (m + 1) → Type w) [∀ i, MetricSpace (γ i)] [∀ i, Nonempty (γ i)]
    (h0 : IsIsometric (ScaledMetric a X) (γ 0))
    (hm : IsIsometric (ScaledMetric b X) (γ (Fin.last m))) :
    ∑ i : Fin n, genGHEDist v (ScaledMetric (t i.castSucc) X) (ScaledMetric (t i.succ) X) ≤
      ∑ j : Fin m, genGHEDist v (γ j.castSucc) (γ j.succ) := by
  rw [sum_genGHEDist_scaledMetric_partition v X hdiam ha hab t ht ht0 htn, genGHEDist_congr v h0 hm]
  exact genGHEDist_le_sum_chain v γ

/-- Arc-length (`eVariationOn`) identity in `GromovHausdorff.GHSpace` for $t \mapsto t X$ on
$[a, b]$ ($0 \le a \le b$): total variation equals the endpoint distance. -/
theorem eVariationOn_toGHSpace_scaledMetric (X : Type u)
    [MetricSpace X] [CompactSpace X] [Nonempty X] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    eVariationOn (fun t : ℝ ↦ GromovHausdorff.toGHSpace (ScaledMetric t X)) (Set.Icc a b) =
      edist (GromovHausdorff.toGHSpace (ScaledMetric a X))
        (GromovHausdorff.toGHSpace (ScaledMetric b X)) := by
  let f : ℝ → GromovHausdorff.GHSpace := fun t ↦ GromovHausdorff.toGHSpace (ScaledMetric t X)
  have _ : BoundedSpace X := ⟨isCompact_univ.isBounded⟩
  have hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  have hedist : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      edist (f t) (f s) = ENNReal.ofReal (t - s) * (Metric.ediam (Set.univ : Set X) / 2) := by
    intro s t hs hst
    rw [edist_comm, ← genGHEDistGHSpace_classical_eq_edist, genGHEDistGHSpace_toGHSpace,
      ← mul_two_div_two (genGHEDist .classical _ _),
      two_mul_genGHEDist_scaledMetric .classical X hdiam hs (hs.trans hst),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), mul_div_assoc]
  refine le_antisymm (iSup_le ?_) (eVariationOn.edist_le f ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  rintro ⟨n, u, hu, hus⟩
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      = ∑ i ∈ Finset.range n,
          ENNReal.ofReal (u (i + 1) - u i) * (Metric.ediam (Set.univ : Set X) / 2) :=
      Finset.sum_congr rfl fun i _ ↦ hedist (ha.trans (hus i).1) (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (u n - u 0) * (Metric.ediam (Set.univ : Set X) / 2) := by
      rw [← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))),
        Finset.sum_range_sub (fun i ↦ u i)]
    _ ≤ ENNReal.ofReal (b - a) * (Metric.ediam (Set.univ : Set X) / 2) :=
      mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by linarith [(hus n).2, (hus 0).1])) zero_le
    _ = edist (f a) (f b) := by rw [edist_comm, hedist ha hab]

private noncomputable def scaleRel {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (R : Set (X × Y)) :
    Set (ScaledMetric c X × ScaledMetric c Y) :=
  relComp (relGraph (scaledMetricHomeomorph hc Y))
    (relComp R (relInv (relGraph (scaledMetricHomeomorph hc X))))

private noncomputable def unscaleRel {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (S : Set (ScaledMetric c X × ScaledMetric c Y)) :
    Set (X × Y) :=
  relComp (relInv (relGraph (scaledMetricHomeomorph hc Y)))
    (relComp S (relGraph (scaledMetricHomeomorph hc X)))

private lemma mem_scaleRel_iff {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)}
    {p : ScaledMetric c X × ScaledMetric c Y} :
    p ∈ scaleRel hc R ↔
      ((scaledMetricHomeomorph hc X).symm p.1, (scaledMetricHomeomorph hc Y).symm p.2) ∈ R := by
  let eX := scaledMetricHomeomorph hc X; let eY := scaledMetricHomeomorph hc Y
  change p ∈ relComp (relGraph eY) (relComp R (relInv (relGraph eX))) ↔
    (eX.symm p.1, eY.symm p.2) ∈ R
  simp only [mem_relComp_iff, mem_relInv_iff, mem_relGraph_iff]
  refine ⟨?_, fun h ↦ ⟨eY.symm p.2, ⟨eX.symm p.1, (eX.apply_symm_apply p.1).symm, h⟩,
      (eY.apply_symm_apply p.2).symm⟩⟩
  rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩; rw [hx, hy]
  simpa only [Homeomorph.symm_apply_apply] using hxy

private lemma scaleRel_unscaleRel {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (S : Set (ScaledMetric c X × ScaledMetric c Y)) :
    scaleRel hc (unscaleRel hc S) = S := by
  let eX := scaledMetricHomeomorph hc X; let eY := scaledMetricHomeomorph hc Y
  ext ⟨u, w⟩; rw [mem_scaleRel_iff hc]
  change (eX.symm u, eY.symm w) ∈ relComp (relInv (relGraph eY)) (relComp S (relGraph eX)) ↔
    (u, w) ∈ S
  simp only [mem_relComp_iff, mem_relInv_iff, mem_relGraph_iff]
  refine ⟨?_, fun huw ↦ ⟨w, ⟨u, (eX.apply_symm_apply u).symm, huw⟩, (eY.apply_symm_apply w).symm⟩⟩
  rintro ⟨w', ⟨u', hu', huw'⟩, hw'⟩
  rwa [hu'.trans (eX.apply_symm_apply u), hw'.trans (eY.apply_symm_apply w)] at huw'

private lemma edistortion_scaleRel {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (R : Set (X × Y)) :
    Metric.edistortion (scaleRel hc R) = ENNReal.ofReal c * Metric.edistortion R := by
  let eX := scaledMetricHomeomorph hc X; let eY := scaledMetricHomeomorph hc Y
  refine le_antisymm (Metric.edistortion_le_iff.mpr ?_) ?_
  · rintro ⟨u, w⟩ hp ⟨u', w'⟩ hq
    rw [mem_scaleRel_iff hc] at hp hq
    rw [← dist_scaledMetricHomeomorph_symm hc u u', ← dist_scaledMetricHomeomorph_symm hc w w',
      edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le,
      ← Real.dist_eq, ← edist_dist]
    exact mul_le_mul_of_nonneg_left (Metric.edist_dist_le_edistortion hp hq) zero_le
  · rw [Metric.edistortion_def, ENNReal.mul_iSup]
    refine iSup_le fun ⟨x, y⟩ ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun hp ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun ⟨x', y'⟩ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hq ↦ ?_
    have hp' : (eX x, eY y) ∈ scaleRel hc R := by
      rw [mem_scaleRel_iff hc]; simpa only [eX, eY, Homeomorph.symm_apply_apply] using hp
    have hq' : (eX x', eY y') ∈ scaleRel hc R := by
      rw [mem_scaleRel_iff hc]; simpa only [eX, eY, Homeomorph.symm_apply_apply] using hq
    have hle := Metric.edist_dist_le_edistortion hp' hq'
    rwa [dist_scaledMetricHomeomorph hc, dist_scaledMetricHomeomorph hc, edist_dist, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le, ← Real.dist_eq,
      ← edist_dist] at hle

private lemma iInf_edistortion_scaled_eq {c : ℝ} (hc : 0 < c) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {F : Set (Set (X × Y))}
    {Fc : Set (Set (ScaledMetric c X × ScaledMetric c Y))}
    (hfwd : ∀ {R}, R ∈ F → scaleRel hc R ∈ Fc) (hbwd : ∀ {S}, S ∈ Fc → unscaleRel hc S ∈ F) :
    (⨅ S ∈ Fc, Metric.edistortion S) / 2 =
      ENNReal.ofReal c * ((⨅ R ∈ F, Metric.edistortion R) / 2) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [← mul_div_assoc]; congr 1; rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_antisymm ?_ (le_iInf₂ fun S hS ↦ ?_)
  · refine le_iInf fun R ↦ ?_; rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    exact le_iInf fun hR ↦ iInf₂_le_of_le (scaleRel hc R) (hfwd hR) (edistortion_scaleRel hc R).le
  · refine iInf_le_of_le (unscaleRel hc S) ?_; rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    refine iInf_le_of_le (hbwd hS) ?_
    rw [← edistortion_scaleRel hc (unscaleRel hc S), scaleRel_unscaleRel hc S]

/-- Positive homogeneity: for $c > 0$, $d_{\mathrm{GH}}^{\mathrm{gen}}(c X, c Y) =
c\,d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$ on nonempty metric spaces. -/
theorem genGHEDist_scaledMetric_pos (v : GHVariant) {c : ℝ} (hc : 0 < c)
    (X : Type u) (Y : Type w) [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v (ScaledMetric c X) (ScaledMetric c Y) = ENNReal.ofReal c * genGHEDist v X Y := by
  have hX := relGraph_homeomorph_mem_genCorrespondences v (scaledMetricHomeomorph hc X)
  have hY := relGraph_homeomorph_mem_genCorrespondences v (scaledMetricHomeomorph hc Y)
  rw [genGHEDist_eq_half_iInf_edistortion, genGHEDist_eq_half_iInf_edistortion]
  exact iInf_edistortion_scaled_eq hc
    (fun hR ↦ relComp_mem_genCorrespondences hY
      (relComp_mem_genCorrespondences hR (relInv_mem_genCorrespondences_iff.mpr hX)))
    (fun hS ↦ relComp_mem_genCorrespondences (relInv_mem_genCorrespondences_iff.mpr hY)
      (relComp_mem_genCorrespondences hS hX))

/-- Nonnegative homogeneity on bounded nonempty metric spaces: for $c \ge 0$,
$d_{\mathrm{GH}}^{\mathrm{gen}}(c X, c Y) = c\,d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$. -/
theorem genGHEDist_scaledMetric_of_bounded (v : GHVariant) {c : ℝ} (hc : 0 ≤ c)
    (X : Type u) (Y : Type w) [MetricSpace X] [MetricSpace Y]
    [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v (ScaledMetric c X) (ScaledMetric c Y) = ENNReal.ofReal c * genGHEDist v X Y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hmax : max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≠ ⊤ :=
      (max_lt_iff.mpr ⟨BoundedSpace.bounded_univ.ediam_ne_top.lt_top,
        BoundedSpace.bounded_univ.ediam_ne_top.lt_top⟩).ne
    have hfin : genGHEDist v X Y ≠ ⊤ := fun htop ↦ hmax (top_unique <| by
      have hle := two_mul_genGHEDist_le_max_ediam v X Y
      rwa [htop, ENNReal.mul_top two_ne_zero] at hle)
    rw [genGHEDist_eq_zero_of_isIsometric v
        ⟨(scaledMetricZeroIsometryEquiv X).trans (scaledMetricZeroIsometryEquiv Y).symm⟩,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul le_rfl, zero_mul, ENNReal.ofReal_zero]
  · exact genGHEDist_scaledMetric_pos v hc_pos X Y

/-- On nonempty discrete metric spaces, `usGHEDist` coincides with `ghEDist`. -/
theorem usGHEDist_eq_ghEDist_of_discrete (X : Type u) (Y : Type v) [MetricSpace X]
    [DiscreteTopology X] [Nonempty X] [MetricSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    usGHEDist X Y = ghEDist X Y := genGHEDist_eq_ghEDist_of_discrete .upperSemicontinuous X Y

/-- On nonempty discrete metric spaces, `lsGHEDist` coincides with `ghEDist`. -/
theorem lsGHEDist_eq_ghEDist_of_discrete (X : Type u) (Y : Type v) [MetricSpace X]
    [DiscreteTopology X] [Nonempty X] [MetricSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    lsGHEDist X Y = ghEDist X Y := genGHEDist_eq_ghEDist_of_discrete .lowerSemicontinuous X Y

/-- On nonempty discrete metric spaces, `rcGHEDist` coincides with `ghEDist`. -/
theorem rcGHEDist_eq_ghEDist_of_discrete (X : Type u) (Y : Type v) [MetricSpace X]
    [DiscreteTopology X] [Nonempty X] [MetricSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    rcGHEDist X Y = ghEDist X Y := genGHEDist_eq_ghEDist_of_discrete .continuous X Y

/-- On nonempty compact discrete metric spaces, all four variants equal
`ENNReal.ofReal (GromovHausdorff.ghDist X Y)`. -/
theorem genGHEDist_eq_ofReal_ghDist_of_discrete (v : GHVariant) (X : Type u) (Y : Type w)
    [MetricSpace X] [CompactSpace X] [DiscreteTopology X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    genGHEDist v X Y = ENNReal.ofReal (GromovHausdorff.ghDist X Y) := by
  rw [genGHEDist_eq_ghEDist_of_discrete, ghEDist_eq_ofReal_ghDist]

/-- Convergence comparison: convergence in $d_{\mathrm{GH}}^{\mathrm{gen}}$ implies convergence in
$d_{\mathrm{GH}}$. -/
theorem tendsto_ghEDist_of_tendsto_genGHEDist (v : GHVariant) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] [∀ n, Nonempty (X n)] (Y : Type w) [MetricSpace Y] [Nonempty Y]
    (h : Filter.Tendsto (fun n ↦ genGHEDist v (X n) Y) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ghEDist (X n) Y) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ ghEDist_le_genGHEDist v (X n) Y)

end ElementaryProperties

section CorrespondenceCategoriesAndGeneralization

/-- Right identity law for relational composition `relComp` with `relGraph id`. -/
@[simp] theorem relComp_relGraph_id {X Y : Type*} (R : Set (X × Y)) :
    relComp R (relGraph (id : X → X)) = R := by ext ⟨x, y⟩; simp [mem_relComp_iff, mem_relGraph_iff]

/-- Left identity law for relational composition `relComp` with `relGraph id`. -/
@[simp] theorem relGraph_id_relComp {X Y : Type*} (R : Set (X × Y)) :
    relComp (relGraph (id : Y → Y)) R = R := by ext ⟨x, y⟩; simp [mem_relComp_iff, mem_relGraph_iff]

/-- Associativity of relational composition `relComp`. -/
theorem relComp_assoc {X Y Z W : Type*} (T : Set (Z × W)) (S : Set (Y × Z)) (R : Set (X × Y)) :
    relComp T (relComp S R) = relComp (relComp T S) R := by
  ext ⟨x, w⟩; simp only [mem_relComp_iff]
  exact ⟨fun ⟨z, ⟨y, hxy, hyz⟩, hzw⟩ ↦ ⟨y, hxy, z, hyz, hzw⟩,
    fun ⟨y, hxy, z, hyz, hzw⟩ ↦ ⟨z, ⟨y, hxy, hyz⟩, hzw⟩⟩

/-- System $\mathcal{R}_g$ assigning to every pair of nonempty metric spaces $(X, Y)$ in `Type u` a
nonempty family of correspondences containing identity graphs and closed under relational
composition and inversion. -/
structure CorrespondenceFamily : Type (u + 1) where
  /-- Distinguished correspondence family $\mathcal{R}_g(X, Y) \subseteq \mathcal{R}(X, Y)$. -/
  relSet : ∀ (X Y : Type u) [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y],
    Set (Set (X × Y))
  /-- Every member of $\mathcal{R}_g(X, Y)$ is a metric correspondence. -/
  subset_correspondences : ∀ {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y], relSet X Y ⊆ correspondences X Y
  /-- Each family $\mathcal{R}_g(X, Y)$ is nonempty on nonempty metric spaces. -/
  nonempty : ∀ (X Y : Type u) [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y],
    (relSet X Y).Nonempty
  /-- The graph of the identity map belongs to $\mathcal{R}_g(X, X)$. -/
  id_mem : ∀ (X : Type u) [MetricSpace X] [Nonempty X],
    relGraph (id : X → X) ∈ relSet X X
  /-- Closure under relational composition $\mathcal{R}_g(Y, Z) \circ \mathcal{R}_g(X, Y) \subseteq
  \mathcal{R}_g(X, Z)$. -/
  comp_mem : ∀ {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] {S : Set (Y × Z)} {R : Set (X × Y)},
    S ∈ relSet Y Z → R ∈ relSet X Y → relComp S R ∈ relSet X Z
  /-- Symmetry under relational inversion $\mathcal{R}_g(Y, X) = [\mathcal{R}_g(X, Y)]^{-1}$. -/
  inv_mem_iff : ∀ {X Y : Type u} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {R : Set (X × Y)}, relInv R ∈ relSet Y X ↔ R ∈ relSet X Y

/-- Canonical `CorrespondenceFamily` associated with each of the four `GHVariant` families. -/
def genCorrespondenceFamily (v : GHVariant) : CorrespondenceFamily.{u} where
  relSet X Y := genCorrespondences v X Y
  subset_correspondences := by intro X Y _ _ _ _; exact genCorrespondences_subset_correspondences v
  nonempty := by intro X Y _ _ _ _; exact genCorrespondences_nonempty v X Y
  id_mem := by intro X _ _; exact relGraph_isometryEquiv_mem_genCorrespondences v (.refl X)
  comp_mem := by intro _ _ _ _ _ _ _ _ _ _ _ hS hR; exact relComp_mem_genCorrespondences hS hR
  inv_mem_iff := by intro _ _ _ _ _ _ _; exact relInv_mem_genCorrespondences_iff

/-- Equational unfolding of `(genCorrespondenceFamily v).relSet`. -/
@[simp] theorem genCorrespondenceFamily_relSet (v : GHVariant) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    (genCorrespondenceFamily v).relSet X Y = genCorrespondences v X Y := rfl

/-- Bundled nonempty metric space in `Type u`. -/
structure BundledNonemptyMetric : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Witness that `carrier` is nonempty. -/
  [nonempty : Nonempty carrier]

attribute [local instance] BundledNonemptyMetric.metricSpace BundledNonemptyMetric.nonempty

/-- Coercion from `BundledNonemptyMetric` to its underlying carrier type. -/
instance instCoeSortBundledNonemptyMetric : CoeSort BundledNonemptyMetric.{u} (Type u) :=
  ⟨BundledNonemptyMetric.carrier⟩

/-- Object type of the category of nonempty metric spaces with morphisms from $g$. -/
def CorrespondenceCategory (_g : CorrespondenceFamily.{u}) : Type (u + 1) :=
  BundledNonemptyMetric.{u}

/-- Category structure on `CorrespondenceCategory g` whose objects are nonempty metric spaces and
whose morphisms $X \longrightarrow Y$ are correspondences $R \in \mathcal{R}_g(X, Y)$. -/
instance instCategoryCorrespondenceCategory (g : CorrespondenceFamily.{u}) :
    CategoryTheory.LargeCategory (CorrespondenceCategory g) where
  Hom X Y :=
    let _ := X.metricSpace; let _ := Y.metricSpace; let _ := X.nonempty; let _ := Y.nonempty
    {R : Set (X.carrier × Y.carrier) // R ∈ g.relSet X.carrier Y.carrier}
  id X := let _ := X.metricSpace; let _ := X.nonempty
    ⟨relGraph (id : X.carrier → X.carrier), g.id_mem X.carrier⟩
  comp {X Y Z} f h :=
    let _ := X.metricSpace; let _ := Y.metricSpace; let _ := Z.metricSpace
    let _ := X.nonempty; let _ := Y.nonempty; let _ := Z.nonempty
    ⟨relComp h.1 f.1, g.comp_mem h.2 f.2⟩
  id_comp f := by exact Subtype.ext (relComp_relGraph_id f.1)
  comp_id f := by exact Subtype.ext (relGraph_id_relComp f.1)
  assoc f h k := by exact Subtype.ext (relComp_assoc k.1 h.1 f.1)

/-- Gromov–Hausdorff $g$-distance $d_{\mathrm{GH}}^g(X, Y) = \frac{1}{2} \inf \{\mathrm{edis}(R) :
R \in \mathcal{R}_g(X, Y)\}$ induced by an abstract `CorrespondenceFamily`. -/
noncomputable def gGHEDist (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] : ℝ≥0∞ :=
  (⨅ R ∈ g.relSet X Y, Metric.edistortion R) / 2

/-- Equational unfolding of `gGHEDist`. -/
theorem gGHEDist_def (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist g X Y = (⨅ R ∈ g.relSet X Y, Metric.edistortion R) / 2 := rfl

/-- Specializing `gGHEDist` to `genCorrespondenceFamily v` recovers `genGHEDist v`. -/
@[simp] theorem gGHEDist_genCorrespondenceFamily (v : GHVariant) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist (genCorrespondenceFamily v) X Y = genGHEDist v X Y :=
  (genGHEDist_eq_half_iInf_edistortion v X Y).symm

/-- Self-distance vanishes unconditionally for every `CorrespondenceFamily`. -/
@[simp] theorem gGHEDist_self (g : CorrespondenceFamily.{u}) (X : Type u)
    [MetricSpace X] [Nonempty X] : gGHEDist g X X = 0 := by
  rw [gGHEDist_def]
  have h0 : (⨅ R ∈ g.relSet X X, Metric.edistortion R) ≤ 0 :=
    iInf₂_le_of_le (Set.diagonal X) (relGraph_id_eq_diagonal X ▸ g.id_mem X)
      Metric.edistortion_diagonal.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

private lemma gGHEDist_comm_le (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist g Y X ≤ gGHEDist g X Y :=
  ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦
    iInf₂_le_of_le (relInv R) (g.inv_mem_iff.mpr hR) (edistortion_relInv R).le) 2

/-- Symmetry of `gGHEDist` holds unconditionally for every `CorrespondenceFamily`. -/
theorem gGHEDist_comm (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist g X Y = gGHEDist g Y X :=
  le_antisymm (gGHEDist_comm_le g Y X) (gGHEDist_comm_le g X Y)

/-- Triangle inequality for `gGHEDist` holds unconditionally for every `CorrespondenceFamily`. -/
theorem gGHEDist_triangle (g : CorrespondenceFamily.{u}) (X Y Z : Type u)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    gGHEDist g X Z ≤ gGHEDist g X Y + gGHEDist g Y Z := by
  rw [gGHEDist_def, gGHEDist_def, gGHEDist_def, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ 2
  let _ : Nonempty (g.relSet X Y) := (g.nonempty X Y).to_subtype
  let _ : Nonempty (g.relSet Y Z) := (g.nonempty Y Z).to_subtype
  rw [biInf_edistortion_eq_iInf_subtype (g.relSet X Y),
    biInf_edistortion_eq_iInf_subtype (g.relSet Y Z), ENNReal.iInf_add]
  refine le_iInf fun R ↦ ?_; rw [ENNReal.add_iInf]
  exact le_iInf fun S ↦ iInf₂_le_of_le (relComp S.1 R.1) (g.comp_mem S.2 R.2)
    (edistortion_relComp_le S.1 R.1)

/-- Classical `ghEDist` bounds `gGHEDist` from below for every `CorrespondenceFamily`. -/
theorem ghEDist_le_gGHEDist (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y ≤ gGHEDist g X Y := by
  rw [ghEDist_eq_half_iInf_edistortion, gGHEDist_def]
  exact ENNReal.div_le_div_right
    (le_iInf₂ fun R hR ↦ iInf₂_le R (g.subset_correspondences hR)) 2

/-- Unconditional subsingleton distance formula $2 d_{\mathrm{GH}}^g(P, X) = \mathrm{ediam}(X)$. -/
theorem two_mul_gGHEDist_subsingleton_left (g : CorrespondenceFamily.{u}) (P X : Type u)
    [MetricSpace P] [Nonempty P] [Subsingleton P] [MetricSpace X] [Nonempty X] :
    2 * gGHEDist g P X = Metric.ediam (Set.univ : Set X) := by
  rw [gGHEDist_def, two_mul_div_two,
    eq_singleton_univ_of_subsingleton_left g.subset_correspondences (g.nonempty P X),
    iInf_singleton, edistortion_univ_subsingleton_left]

/-- One-point space distance formula $2 d_{\mathrm{GH}}^g(\Delta_1, X) = \mathrm{ediam}(X)$. -/
theorem two_mul_gGHEDist_punit_left (g : CorrespondenceFamily.{u}) (X : Type u)
    [MetricSpace X] [Nonempty X] :
    2 * gGHEDist g PUnit.{u + 1} X = Metric.ediam (Set.univ : Set X) :=
  two_mul_gGHEDist_subsingleton_left g PUnit.{u + 1} X

/-- Unconditional diameter upper bound $2 d_{\mathrm{GH}}^g(X, Y) \le
\max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$. -/
theorem two_mul_gGHEDist_le_max_ediam (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    2 * gGHEDist g X Y ≤
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) := by
  rw [gGHEDist_def, two_mul_div_two]; exact iInf_edistortion_le_max_ediam (g.nonempty X Y)

/-- Unconditional diameter Lipschitz bound for `gGHEDist` when $X$ or $Y$ has finite diameter. -/
theorem edist_ediam_le_two_mul_gGHEDist (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (hfin : Metric.ediam (Set.univ : Set X) ≠ ⊤ ∨ Metric.ediam (Set.univ : Set Y) ≠ ⊤) :
    edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≤
      2 * gGHEDist g X Y := by
  rw [gGHEDist_def, two_mul_div_two]
  exact edist_ediam_le_iInf_edistortion g.subset_correspondences hfin

/-- Unconditional bounded-space diameter Lipschitz bound for `gGHEDist`. -/
theorem ofReal_abs_diam_sub_le_two_mul_gGHEDist (g : CorrespondenceFamily.{u}) (X Y : Type u)
    [MetricSpace X] [MetricSpace Y] [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y] :
    ENNReal.ofReal |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
      2 * gGHEDist g X Y := by
  have hX : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  rw [← edist_ofReal_eq Metric.diam_nonneg Metric.diam_nonneg, Metric.diam, Metric.diam,
    ENNReal.ofReal_toReal hX, ENNReal.ofReal_toReal BoundedSpace.bounded_univ.ediam_ne_top]
  exact edist_ediam_le_two_mul_gGHEDist g X Y (Or.inl hX)

/-- Unconditional convergence comparison: convergence in `gGHEDist` implies convergence in
`ghEDist`. -/
theorem tendsto_ghEDist_of_tendsto_gGHEDist (g : CorrespondenceFamily.{u})
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, Nonempty (X n)]
    (Y : Type u) [MetricSpace Y] [Nonempty Y]
    (h : Filter.Tendsto (fun n ↦ gGHEDist g (X n) Y) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ghEDist (X n) Y) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ ghEDist_le_gGHEDist g (X n) Y)

end CorrespondenceCategoriesAndGeneralization

section CounterexampleAndScaleCompatibility

private lemma ediam_univ_congr_isometryEquiv {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    Metric.ediam (Set.univ : Set X) = Metric.ediam (Set.univ : Set Y) :=
  le_antisymm
    (Metric.ediam_le fun x _ x' _ ↦ (e.edist_eq x x').symm.trans_le
      (Metric.edist_le_ediam_of_mem (Set.mem_univ (e x)) (Set.mem_univ (e x'))))
    (Metric.ediam_le fun y _ y' _ ↦ (e.symm.edist_eq y y').symm.trans_le
      (Metric.edist_le_ediam_of_mem (Set.mem_univ (e.symm y)) (Set.mem_univ (e.symm y'))))

private lemma relComp_univ_left_of_correspondence {X Y Z : Type*}
    {R : Set (X × Y)} (hR : R ∈ correspondences X Y) :
    relComp (Set.univ : Set (Y × Z)) R = Set.univ := by
  ext ⟨x, _⟩; simp only [Set.mem_univ, iff_true, mem_relComp_iff]
  obtain ⟨y, hxy⟩ := (mem_correspondences_iff.mp hR).1 x; exact ⟨y, hxy, trivial⟩

private lemma relComp_univ_right_of_correspondence {X Y Z : Type*}
    {S : Set (Y × Z)} (hS : S ∈ correspondences Y Z) :
    relComp S (Set.univ : Set (X × Y)) = Set.univ := by
  ext ⟨_, z⟩; simp only [Set.mem_univ, iff_true, mem_relComp_iff]
  obtain ⟨y, hyz⟩ := (mem_correspondences_iff.mp hS).2 z; exact ⟨y, trivial, hyz⟩

private lemma relComp_relGraph {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    relComp (relGraph g) (relGraph f) = relGraph (g ∘ f) := by
  ext ⟨x, z⟩; simp [mem_relComp_iff, mem_relGraph_iff]

private lemma leTwo_mem_correspondences {A B : Type} [MetricSpace A] [MetricSpace B]
    [Nonempty A] [Nonempty B] {T : Set (A × B)}
    (hT : T ∈ (if Metric.ediam (Set.univ : Set A) ≤ 2 ∧ Metric.ediam (Set.univ : Set B) ≤ 2 then
      correspondences A B else {R | (∃ e : A ≃ᵢ B, R = relGraph e) ∨ R = Set.univ})) :
    T ∈ correspondences A B := by
  split_ifs at hT
  · exact hT
  · rcases hT with ⟨e, rfl⟩ | rfl
    · exact mem_correspondences_iff.mpr (isCorrespondence_relGraph_surjective e.surjective)
    · exact genCorrespondences_subset_correspondences .classical
        (univ_mem_genCorrespondences .classical A B)

/-- Isometry-invariant correspondence system on `Type` allowing all correspondences when both
spaces have extended diameter at most $2$, and otherwise only graphs of isometric equivalences
together with `Set.univ`. -/
noncomputable def leTwoCorrespondenceFamily : CorrespondenceFamily.{0} where
  relSet X Y :=
    if Metric.ediam (Set.univ : Set X) ≤ 2 ∧ Metric.ediam (Set.univ : Set Y) ≤ 2 then
      correspondences X Y
    else {R | (∃ e : X ≃ᵢ Y, R = relGraph e) ∨ R = Set.univ}
  subset_correspondences := by intro X Y _ _ _ _ _ hT; exact leTwo_mem_correspondences hT
  nonempty := by
    intro X Y _ _ _ _; refine ⟨Set.univ, ?_⟩; split_ifs
    · exact genCorrespondences_subset_correspondences .classical
        (univ_mem_genCorrespondences .classical X Y)
    · exact Or.inr rfl
  id_mem := by
    intro X _ _; split_ifs
    · exact mem_correspondences_iff.mpr
        (isCorrespondence_relGraph_surjective Function.surjective_id)
    · exact Or.inl ⟨IsometryEquiv.refl X, rfl⟩
  comp_mem := by
    intro X Y Z _ _ _ _ _ _ S R hS hR
    have hS_corr := leTwo_mem_correspondences hS; have hR_corr := leTwo_mem_correspondences hR
    split_ifs with hXZ
    · exact mem_correspondences_iff.mpr
        ((mem_correspondences_iff.mp hR_corr).comp (mem_correspondences_iff.mp hS_corr))
    · rw [not_and_or] at hXZ; rcases hXZ with hX | hZ
      · rw [ite_eq_right (fun h ↦ hX h.1)] at hR; rcases hR with ⟨e₁, rfl⟩ | rfl
        · have hY : ¬ Metric.ediam (Set.univ : Set Y) ≤ 2 := by
            rwa [← ediam_univ_congr_isometryEquiv e₁]
          rw [ite_eq_right (fun h ↦ hY h.1)] at hS; rcases hS with ⟨e₂, rfl⟩ | rfl
          · exact Or.inl ⟨e₁.trans e₂, relComp_relGraph e₂ e₁⟩
          · exact Or.inr (relComp_univ_left_of_correspondence hR_corr)
        · exact Or.inr (relComp_univ_right_of_correspondence hS_corr)
      · rw [ite_eq_right (fun h ↦ hZ h.2)] at hS; rcases hS with ⟨e₂, rfl⟩ | rfl
        · have hY : ¬ Metric.ediam (Set.univ : Set Y) ≤ 2 := by
            rwa [ediam_univ_congr_isometryEquiv e₂]
          rw [ite_eq_right (fun h ↦ hY h.2)] at hR; rcases hR with ⟨e₁, rfl⟩ | rfl
          · exact Or.inl ⟨e₁.trans e₂, relComp_relGraph e₂ e₁⟩
          · exact Or.inr (relComp_univ_right_of_correspondence hS_corr)
        · exact Or.inr (relComp_univ_left_of_correspondence hR_corr)
  inv_mem_iff := by
    intro X Y _ _ _ _ R
    have haux : ∀ {A B : Type} [MetricSpace A] [MetricSpace B] {T : Set (A × B)},
        T ∈ (if Metric.ediam (Set.univ : Set A) ≤ 2 ∧ Metric.ediam (Set.univ : Set B) ≤ 2 then
          correspondences A B else {R | (∃ e : A ≃ᵢ B, R = relGraph e) ∨ R = Set.univ}) →
        relInv T ∈ (if Metric.ediam (Set.univ : Set B) ≤ 2 ∧ Metric.ediam (Set.univ : Set A) ≤ 2
          then correspondences B A else {R | (∃ e : B ≃ᵢ A, R = relGraph e) ∨ R = Set.univ}) := by
      intro A B _ _ T hT; split_ifs at hT with hAB
      · rw [ite_eq_left ⟨hAB.2, hAB.1⟩]
        exact mem_correspondences_iff.mpr (mem_correspondences_iff.mp hT).inv
      · rw [ite_eq_right (fun h ↦ hAB ⟨h.2, h.1⟩)]; rcases hT with ⟨e, rfl⟩ | rfl
        · exact Or.inl ⟨e.symm, relInv_relGraph_equiv e.toEquiv⟩
        · exact Or.inr rfl
    exact ⟨fun h ↦ relInv_relInv R ▸ haux h, haux⟩

/-- Every isometric equivalence graph belongs to `leTwoCorrespondenceFamily.relSet`, showing that
`gGHEDist leTwoCorrespondenceFamily` is invariant under isometric equivalence. -/
theorem isometryEquiv_mem_leTwoCorrespondenceFamily {X Y : Type}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ᵢ Y) :
    relGraph e ∈ leTwoCorrespondenceFamily.relSet X Y := by
  dsimp only [leTwoCorrespondenceFamily]; split_ifs with h
  · exact mem_correspondences_iff.mpr (isCorrespondence_relGraph_surjective e.surjective)
  · exact Or.inl ⟨e, rfl⟩

/-- Isometric spaces in `Type` have zero distance under `leTwoCorrespondenceFamily`. -/
theorem gGHEDist_leTwo_eq_zero_of_isIsometric {X Y : Type}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) :
    gGHEDist leTwoCorrespondenceFamily X Y = 0 := by
  obtain ⟨e⟩ := hXY; rw [gGHEDist_def]
  have hdis :=
    ((correspondence_edistortion_zero_iff_exists_isometryEquiv (R := relGraph e)).mpr ⟨e, rfl⟩).2
  have h0 : (⨅ R ∈ leTwoCorrespondenceFamily.relSet X Y, Metric.edistortion R) ≤ 0 :=
    iInf₂_le_of_le (relGraph e) (isometryEquiv_mem_leTwoCorrespondenceFamily e) hdis.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

private abbrev TwoPt : Type := ({(0 : ℝ), 2} : Set ℝ)
private abbrev ThreePt : Type := ({(0 : ℝ), 1, 2} : Set ℝ)

private lemma ediam_univ_twoPoint : Metric.ediam (Set.univ : Set TwoPt) = 2 := by
  let x₀ : TwoPt := ⟨0, Or.inl rfl⟩; let x₂ : TwoPt := ⟨2, Or.inr rfl⟩
  have huniv : (Set.univ : Set TwoPt) = {x₀, x₂} := by ext ⟨r, rfl | rfl⟩ <;> simp [x₀, x₂]
  rw [huniv, Metric.ediam_pair, edist_dist, Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, x₂]

private lemma ediam_univ_threePoint : Metric.ediam (Set.univ : Set ThreePt) = 2 := by
  let y₀ : ThreePt := ⟨0, Or.inl rfl⟩; let y₁ : ThreePt := ⟨1, Or.inr (Or.inl rfl)⟩
  let y₂ : ThreePt := ⟨2, Or.inr (Or.inr rfl)⟩
  have huniv : (Set.univ : Set ThreePt) = {y₀, y₁, y₂} := by
    ext ⟨r, rfl | rfl | rfl⟩ <;> simp [y₀, y₁, y₂]
  rw [huniv, Metric.ediam_triple]; simp only [edist_dist, Subtype.dist_eq, Real.dist_eq]
  norm_num [y₀, y₁, y₂]

/-- Counterexample to unguarded cone scaling for `gGHEDist`: on $X = \{0, 2\} \subseteq \mathbb{R}$,
`2 * gGHEDist leTwoCorrespondenceFamily (ScaledMetric 1 X) (ScaledMetric 2 X) = 4 ≠ 2`. -/
theorem two_mul_gGHEDist_leTwo_scaledMetric_ne :
    2 * gGHEDist leTwoCorrespondenceFamily
        (ScaledMetric 1 ({(0 : ℝ), 2} : Set ℝ)) (ScaledMetric 2 ({(0 : ℝ), 2} : Set ℝ)) ≠
      ENNReal.ofReal |(1 : ℝ) - 2| * Metric.ediam (Set.univ : Set ({(0 : ℝ), 2} : Set ℝ)) := by
  have hdX := ediam_univ_twoPoint
  have hd1 : Metric.ediam (Set.univ : Set (ScaledMetric 1 TwoPt)) = 2 := by
    rw [ediam_scaledMetric_pos zero_lt_one, hdX, ENNReal.ofReal_one, one_mul]
  have hd2 : Metric.ediam (Set.univ : Set (ScaledMetric 2 TwoPt)) = 4 := by
    rw [ediam_scaledMetric_pos zero_lt_two, hdX, ENNReal.ofReal_ofNat]; norm_num
  have hrel : leTwoCorrespondenceFamily.relSet (ScaledMetric 1 TwoPt) (ScaledMetric 2 TwoPt) =
      {Set.univ} := by
    dsimp only [leTwoCorrespondenceFamily]; rw [ite_eq_right (by rw [hd1, hd2]; norm_num)]
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_right_iff_imp]
    rintro ⟨e, _⟩; have heq := ediam_univ_congr_isometryEquiv e; rw [hd1, hd2] at heq
    norm_num at heq
  have hlhs : 2 * gGHEDist leTwoCorrespondenceFamily (ScaledMetric 1 TwoPt)
      (ScaledMetric 2 TwoPt) = 4 := by
    rw [gGHEDist_def, two_mul_div_two, hrel, iInf_singleton, edistortion_univ_eq_max_ediam,
      hd1, hd2]; norm_num
  have hrhs : ENNReal.ofReal |(1 : ℝ) - 2| * Metric.ediam (Set.univ : Set TwoPt) = 2 := by
    rw [hdX]; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to unguarded positive homogeneity for `gGHEDist`: on
$X = \{0, 2\} \subseteq \mathbb{R}$ and $Y = \{0, 1, 2\} \subseteq \mathbb{R}$,
`gGHEDist leTwoCorrespondenceFamily (ScaledMetric 2 X) (ScaledMetric 2 Y) = 2`, whereas
`ENNReal.ofReal 2 * gGHEDist leTwoCorrespondenceFamily X Y ≤ 1`. -/
theorem gGHEDist_leTwo_scaledMetric_ne :
    gGHEDist leTwoCorrespondenceFamily
        (ScaledMetric 2 ({(0 : ℝ), 2} : Set ℝ)) (ScaledMetric 2 ({(0 : ℝ), 1, 2} : Set ℝ)) ≠
      ENNReal.ofReal 2 * gGHEDist leTwoCorrespondenceFamily
        ({(0 : ℝ), 2} : Set ℝ) ({(0 : ℝ), 1, 2} : Set ℝ) := by
  have hdX := ediam_univ_twoPoint; have hdY := ediam_univ_threePoint
  have hd2X : Metric.ediam (Set.univ : Set (ScaledMetric 2 TwoPt)) = 4 := by
    rw [ediam_scaledMetric_pos zero_lt_two, hdX, ENNReal.ofReal_ofNat]; norm_num
  have hd2Y : Metric.ediam (Set.univ : Set (ScaledMetric 2 ThreePt)) = 4 := by
    rw [ediam_scaledMetric_pos zero_lt_two, hdY, ENNReal.ofReal_ofNat]; norm_num
  have hno_equiv : IsEmpty (ScaledMetric 2 TwoPt ≃ᵢ ScaledMetric 2 ThreePt) := ⟨fun e ↦ by
    let φ : ThreePt ≃ TwoPt := (scaledMetricHomeomorph zero_lt_two _).toEquiv.trans
      (e.symm.toEquiv.trans (scaledMetricHomeomorph zero_lt_two _).toEquiv.symm)
    let y₀ : ThreePt := ⟨0, Or.inl rfl⟩; let y₁ : ThreePt := ⟨1, Or.inr (Or.inl rfl)⟩
    let y₂ : ThreePt := ⟨2, Or.inr (Or.inr rfl)⟩
    have hy01 : y₀ ≠ y₁ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [y₀, y₁] at hv
    have hy02 : y₀ ≠ y₂ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [y₀, y₂] at hv
    have hy12 : y₁ ≠ y₂ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [y₁, y₂] at hv
    rcases (φ y₀).2 with h0 | h0 <;> rcases (φ y₁).2 with h1 | h1 <;>
      rcases (φ y₂).2 with h2 | h2 <;>
      first
      | exact hy01 (φ.injective (Subtype.ext (h0.trans h1.symm)))
      | exact hy02 (φ.injective (Subtype.ext (h0.trans h2.symm)))
      | exact hy12 (φ.injective (Subtype.ext (h1.trans h2.symm)))⟩
  have hrel2 : leTwoCorrespondenceFamily.relSet (ScaledMetric 2 TwoPt) (ScaledMetric 2 ThreePt) =
      {Set.univ} := by
    dsimp only [leTwoCorrespondenceFamily]; rw [ite_eq_right (by rw [hd2X, hd2Y]; norm_num)]
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_right_iff_imp]
    rintro ⟨e, _⟩; exact (hno_equiv.false e).elim
  have hlhs : gGHEDist leTwoCorrespondenceFamily (ScaledMetric 2 TwoPt)
      (ScaledMetric 2 ThreePt) = 2 := by
    rw [gGHEDist_def, hrel2, iInf_singleton, edistortion_univ_eq_max_ediam, hd2X, hd2Y, max_self,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_two_div_two]
  have hrhs_le : ENNReal.ofReal 2 * gGHEDist leTwoCorrespondenceFamily TwoPt ThreePt ≤ 1 := by
    rw [ENNReal.ofReal_ofNat, gGHEDist_def, two_mul_div_two]
    have hrelXY : leTwoCorrespondenceFamily.relSet TwoPt ThreePt = correspondences TwoPt ThreePt :=
      by dsimp only [leTwoCorrespondenceFamily]; rw [ite_eq_left ⟨hdX.le, hdY.le⟩]
    rw [hrelXY]
    let x₀ : TwoPt := ⟨0, Or.inl rfl⟩; let x₂ : TwoPt := ⟨2, Or.inr rfl⟩
    let y₀ : ThreePt := ⟨0, Or.inl rfl⟩; let y₁ : ThreePt := ⟨1, Or.inr (Or.inl rfl)⟩
    let y₂ : ThreePt := ⟨2, Or.inr (Or.inr rfl)⟩
    let R₀ : Set (TwoPt × ThreePt) := {(x₀, y₀), (x₀, y₁), (x₂, y₂)}
    have hR₀_corr : R₀ ∈ correspondences TwoPt ThreePt := by
      rw [mem_correspondences_iff]; refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
      · rcases hr with rfl | rfl; exacts [⟨y₀, Or.inl rfl⟩, ⟨y₂, Or.inr (Or.inr rfl)⟩]
      · rcases hr with rfl | rfl | rfl
        exacts [⟨x₀, Or.inl rfl⟩, ⟨x₀, Or.inr (Or.inl rfl)⟩, ⟨x₂, Or.inr (Or.inr rfl)⟩]
    have hR₀_dis : Metric.edistortion R₀ ≤ 1 := by
      rw [Metric.edistortion_le_iff]
      rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) <;>
        · simp only [edist_dist, Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, x₂, y₀, y₁, y₂]
    exact iInf₂_le_of_le R₀ hR₀_corr hR₀_dis
  rw [hlhs]; intro heq; rw [← heq] at hrhs_le; norm_num at hrhs_le

/-- Scale-compatibility condition on a `CorrespondenceFamily`: for every nonempty metric space $X$
and every $c > 0$, the graph of the underlying identity homeomorphism $X \to c X$ belongs to
$\mathcal{R}_g(X, c X)$. -/
def IsScaleCompatible (g : CorrespondenceFamily.{u}) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X] {c : ℝ} (hc : 0 < c),
    relGraph (scaledMetricHomeomorph hc X) ∈ g.relSet X (ScaledMetric c X)

/-- Equational unfolding of `IsScaleCompatible`. -/
theorem isScaleCompatible_def (g : CorrespondenceFamily.{u}) :
    IsScaleCompatible g = (∀ (X : Type u) [MetricSpace X] [Nonempty X] {c : ℝ} (hc : 0 < c),
      relGraph (scaledMetricHomeomorph hc X) ∈ g.relSet X (ScaledMetric c X)) := rfl

/-- Logical characterization of `IsScaleCompatible`. -/
@[simp, grind =] theorem isScaleCompatible_iff {g : CorrespondenceFamily.{u}} :
    IsScaleCompatible g ↔ ∀ (X : Type u) [MetricSpace X] [Nonempty X] {c : ℝ} (hc : 0 < c),
      relGraph (scaledMetricHomeomorph hc X) ∈ g.relSet X (ScaledMetric c X) := Iff.rfl

/-- All four Gromov–Hausdorff correspondence systems satisfy `IsScaleCompatible`. -/
theorem isScaleCompatible_genCorrespondenceFamily (v : GHVariant) :
    IsScaleCompatible (genCorrespondenceFamily.{u} v) :=
  fun X _ _ _ hc ↦ relGraph_homeomorph_mem_genCorrespondences v (scaledMetricHomeomorph hc X)

/-- Repaired cone distance formula for `gGHEDist` under `IsScaleCompatible`: if $X$ has finite
extended diameter and $c_1, c_2 \ge 0$, then $2 d_{\mathrm{GH}}^g(c_1 X, c_2 X) =
|c_1 - c_2|\,\mathrm{ediam}(X)$. -/
theorem two_mul_gGHEDist_scaledMetric {g : CorrespondenceFamily.{u}} (hg : IsScaleCompatible g)
    (X : Type u) [MetricSpace X] [Nonempty X] (hdiam : Metric.ediam (Set.univ : Set X) ≠ ⊤)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    2 * gGHEDist g (ScaledMetric c₁ X) (ScaledMetric c₂ X) =
      ENNReal.ofReal |c₁ - c₂| * Metric.ediam (Set.univ : Set X) := by
  refine le_antisymm ?_ (edist_ediam_scaledMetric_eq hdiam hc₁ hc₂ ▸
    edist_ediam_le_two_mul_gGHEDist g _ _ (Or.inl (ediam_scaledMetric hc₁ X hdiam ▸
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiam)))
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · simp
    · rw [two_mul_gGHEDist_subsingleton_left, ediam_scaledMetric_pos hc₂_pos, zero_sub,
        abs_neg, abs_of_pos hc₂_pos]
  · rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · rw [gGHEDist_comm, two_mul_gGHEDist_subsingleton_left, ediam_scaledMetric_pos hc₁_pos,
        sub_zero, abs_of_pos hc₁_pos]
    · rw [gGHEDist_def, two_mul_div_two]
      exact iInf₂_le_of_le _ (g.comp_mem (hg X hc₂_pos) (g.inv_mem_iff.mpr (hg X hc₁_pos)))
        (edistortion_relComp_scaledMetric_le hc₁_pos hc₂_pos)

/-- Repaired positive homogeneity for `gGHEDist` under `IsScaleCompatible`: for $c > 0$,
$d_{\mathrm{GH}}^g(c X, c Y) = c\,d_{\mathrm{GH}}^g(X, Y)$. -/
theorem gGHEDist_scaledMetric_pos {g : CorrespondenceFamily.{u}} (hg : IsScaleCompatible g)
    {c : ℝ} (hc : 0 < c) (X Y : Type u) [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist g (ScaledMetric c X) (ScaledMetric c Y) = ENNReal.ofReal c * gGHEDist g X Y := by
  rw [gGHEDist_def, gGHEDist_def]
  exact iInf_edistortion_scaled_eq hc
    (fun hR ↦ g.comp_mem (hg Y hc) (g.comp_mem hR (g.inv_mem_iff.mpr (hg X hc))))
    (fun hS ↦ g.comp_mem (g.inv_mem_iff.mpr (hg Y hc)) (g.comp_mem hS (hg X hc)))

/-- Repaired nonnegative homogeneity on bounded nonempty metric spaces for `gGHEDist` under
`IsScaleCompatible`. -/
theorem gGHEDist_scaledMetric_of_bounded {g : CorrespondenceFamily.{u}} (hg : IsScaleCompatible g)
    {c : ℝ} (hc : 0 ≤ c) (X Y : Type u) [MetricSpace X] [MetricSpace Y]
    [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y] :
    gGHEDist g (ScaledMetric c X) (ScaledMetric c Y) = ENNReal.ofReal c * gGHEDist g X Y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hmax : max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≠ ⊤ :=
      (max_lt_iff.mpr ⟨BoundedSpace.bounded_univ.ediam_ne_top.lt_top,
        BoundedSpace.bounded_univ.ediam_ne_top.lt_top⟩).ne
    have hfin : gGHEDist g X Y ≠ ⊤ := fun htop ↦ hmax (top_unique <| by
      have hle := two_mul_gGHEDist_le_max_ediam g X Y
      rwa [htop, ENNReal.mul_top two_ne_zero] at hle)
    rw [← mul_two_div_two (gGHEDist g (ScaledMetric 0 X) (ScaledMetric 0 Y)),
      two_mul_gGHEDist_subsingleton_left,
      Metric.ediam_subsingleton Set.subsingleton_of_subsingleton, ENNReal.zero_div,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul le_rfl, zero_mul, ENNReal.ofReal_zero]
  · exact gGHEDist_scaledMetric_pos hg hc_pos X Y

/-- `leTwoCorrespondenceFamily` is not scale-compatible. -/
theorem not_isScaleCompatible_leTwoCorrespondenceFamily :
    ¬ IsScaleCompatible leTwoCorrespondenceFamily := fun hg ↦
  two_mul_gGHEDist_leTwo_scaledMetric_ne
    (two_mul_gGHEDist_scaledMetric hg ({(0 : ℝ), 2} : Set ℝ)
      (by rw [ediam_univ_twoPoint]; exact ENNReal.ofNat_ne_top) zero_le_one zero_le_two)

end CounterexampleAndScaleCompatibility

end Papers.arxiv_2603_26428
