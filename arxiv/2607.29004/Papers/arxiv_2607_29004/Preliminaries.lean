module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Han, "Global and local error bounds:
   characterizations via directional derivatives and tangent cones", arXiv:2607.29004,
   https://arxiv.org/abs/2607.29004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import Mathlib.Analysis.Calculus.TangentCone.Real
import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple

/-!
# Preliminaries and Core Variational Carriers for Global and Local Error Bounds

This module formalizes, under standard Lean axioms, the preliminary concepts, error-bound
predicates, tangent-cone characterizations, extended-real Ekeland variational principle, and
core slope and directional-derivative carriers for Yu Han, *"Global and local error bounds:
characterizations via directional derivatives and tangent cones"* (`arXiv:2607.29004`).

## Main declarations

- **Zero sets, classical sublevel sets, and error bounds**:
  `zeroSet`, `zeroSet_def`, `mem_zeroSet_iff`, `zeroSet_subset`, `sublevelZeroSet`,
  `sublevelZeroSet_def`, `mem_sublevelZeroSet_iff`, `posPartEReal`, `posPartEReal_def`,
  `posPartEReal_apply`, `posPartEReal_nonneg`, `HasClassicalSublevelErrorBound`,
  `hasClassicalSublevelErrorBound_def`, `hasClassicalSublevelErrorBound_iff`,
  `HasErrorBoundOn`, `hasErrorBoundOn_def`, `hasErrorBoundOn_iff`, `infEDist_zeroSet_toEReal`,
  `hasErrorBoundOn_coe_iff`, `zeroSet_posPartEReal_univ`, `hasErrorBoundOn_posPartEReal_univ_iff`,
  `HasLocalErrorBoundAt`, `hasLocalErrorBoundAt_def`, `hasLocalErrorBoundAt_iff`,
  `HasUniformLocalErrorBound`, `hasUniformLocalErrorBound_def`, `hasUniformLocalErrorBound_iff`,
  `HasErrorBoundOn.hasUniformLocalErrorBound`, `HasUniformLocalErrorBound.hasLocalErrorBoundAt`.
- **Hausdorff distance, sublevel mappings, global slope, and infimal extension**:
  `hausdorffEDist_eq_max_iSup_infEDist`, `sublevelSet`, `sublevelSet_def`, `mem_sublevelSet_iff`,
  `sublevelSet_subset`, `sublevelSet_mono`, `zeroSet_subset_sublevelSet`,
  `sublevelSet_zero_eq_zeroSet`, `sublevelInv`, `sublevelInv_def`, `mem_sublevelInv_iff`,
  `sublevelInv_eq_Ici_of_ne_top`, `sublevelInv_eq_empty_of_eq_top`,
  `infEDist_zero_sublevelInv_toEReal`, `globalSlope`, `globalSlope_def`,
  `toENNReal_sub_div_norm_of_ne_top`, `toENNReal_sub_div_norm_of_lt`, `le_globalSlope_of_lt`,
  `globalSlope_eq_top_of_eq_top`, `extInfFun`, `extInfFun_def`, `extInfFun_le_of_mem`,
  `extInfFun_le_self`.
- **Positive (Bouligand) tangent cone properties**:
  `mem_posTangentConeAt_iff_exists_seq`, `mem_posTangentConeAt_iff_antitone_seq`,
  `exists_infDist_ray_ge_of_notMem_posTangentConeAt`, `isClosed_posTangentConeAt_any`,
  `posTangentConeAt_eq_closure_iUnion_smul_sub_of_convex`.
- **Extended-real Ekeland variational principle**:
  `ekeland_variational_principle_ereal`.
- **Lipschitz, convex/concave, directional-derivative, sharp-minimum, and optimal-modulus APIs**:
  `IsLipschitzWith`, `isLipschitzWith_def`, `isLipschitzWith_iff`, `isLipschitzWith_coe_iff`,
  `IsLipschitzWith.nonneg`, `IsLipschitzWith.ne_bot`, `IsLipschitzWith.ne_top`,
  `IsLipschitzWith.abs_toReal_sub_le`, `IsLipschitzWith.coe_toReal`,
  `IsLipschitzWith.lipschitzWith_toReal`, `IsLipschitzWith.continuous_toReal`,
  `IsLipschitzWith.continuous`, `IsLipschitzWith.lowerSemicontinuousOn`,
  `IsConvexOnEReal`, `isConvexOnEReal_def`, `isConvexOnEReal_iff`, `isConvexOnEReal_coe_iff`,
  `IsConvexOnEReal.convex`, `IsConvexOnEReal.convexOn_toReal_of_ne_top`,
  `IsConcaveOnEReal`, `isConcaveOnEReal_def`, `isConcaveOnEReal_iff`, `isConcaveOnEReal_coe_iff`,
  `IsConcaveOnEReal.convex`, `IsConcaveOnEReal.concaveOn_toReal_of_ne_top`,
  `HasDirDerivAt`, `hasDirDerivAt_def`, `hasDirDerivAt_iff`, `hasDirDerivAt_coe_iff`,
  `HasDirDerivAt.ne_bot`, `HasDirDerivAt.ne_top`, `HasDirDerivAt.tendsto_div`,
  `HasDirDerivAt.hasDerivWithinAt`, `DirDifferentiableAt`, `dirDifferentiableAt_def`,
  `dirDifferentiableAt_iff`, `dirDeriv`, `dirDeriv_def`, `HasDirDerivAt.dirDeriv_eq`,
  `DirDifferentiableAt.hasDirDerivAt`, `HasDirDerivAt.unique`, `hasDirDerivAt_zero_right`,
  `dirDeriv_zero_right`, `HasDirDerivAt.smul_dir`, `DirDifferentiableAt.dirDeriv_smul`,
  `unitSphereMinDirDeriv`, `unitSphereMinDirDeriv_def`, `unitSphereMinDirDeriv_le_of_mem`,
  `le_unitSphereMinDirDeriv_iff`, `HasLocalSharpMinimumAt`, `hasLocalSharpMinimumAt_def`,
  `hasLocalSharpMinimumAt_iff`, `sharpMinimumModulus`, `sharpMinimumModulus_def`,
  `le_sharpMinimumModulus_of_bound`, `sharpMinimumModulus_pos_iff`,
  `sharpMinimumModulus_eq_zero_iff`, `optimalLocalErrorBoundConst`,
  `optimalLocalErrorBoundConst_def`, `optimalLocalErrorBoundConst_le_of_bound`,
  `optimalLocalErrorBoundConst_lt_top_iff`, `optimalLocalErrorBoundConst_eq_top_iff`.

## Source correspondence

Read against `Global_and_local_error_bounds.tex`:

- Introduction `\eqref{EWJ1}` and Section 2 `\eqref{EWJ2}` (lines 48–55, 88–93):
  `sublevelZeroSet`, `posPartEReal`, `HasClassicalSublevelErrorBound`, `zeroSet`,
  `HasErrorBoundOn`, `infEDist_zeroSet_toEReal`, `hasErrorBoundOn_coe_iff`.
- Remark 2.1 (lines 96–100): `zeroSet_posPartEReal_univ`,
  `hasErrorBoundOn_posPartEReal_univ_iff`.
- Section 2 Hausdorff distance formula (lines 103–108): `hausdorffEDist_eq_max_iSup_infEDist`.
- Definition 2.1 and Section 3 `\label{thm:localglobal}` (lines 110–117, 677–694):
  `HasLocalErrorBoundAt`, `HasUniformLocalErrorBound`,
  `HasErrorBoundOn.hasUniformLocalErrorBound`, `HasUniformLocalErrorBound.hasLocalErrorBoundAt`.
- Definition 2.2 (lines 122–125) and Section 4 `\eqref{EmkiX1}` (lines 1156–1159):
  `mem_posTangentConeAt_iff_exists_seq`, `mem_posTangentConeAt_iff_antitone_seq`,
  `exists_infDist_ray_ge_of_notMem_posTangentConeAt`.
- Remark 2.2 (line 126): `isClosed_posTangentConeAt_any`.
- Remark 2.3 (`\label{RtDFxl}`, lines 129–130):
  `posTangentConeAt_eq_closure_iUnion_smul_sub_of_convex`.
- Lemma 2.1 (`\label{ELdaz}`, lines 138–152): `ekeland_variational_principle_ereal`.
- Section 3 definitions (lines 163–169, 355–377, 450–461): `sublevelSet`, `sublevelInv`,
  `infEDist_zero_sublevelInv_toEReal`, `globalSlope`, `extInfFun`.
- Section 4 definitions (lines 748–752, 879–884, 982–988, 1067–1072):
  `IsLipschitzWith`, `IsConvexOnEReal`, `IsConcaveOnEReal`, `HasDirDerivAt`,
  `DirDifferentiableAt`, `dirDeriv`, `unitSphereMinDirDeriv`, `HasLocalSharpMinimumAt`,
  `sharpMinimumModulus`, `optimalLocalErrorBoundConst`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_29004

/-! ### Zero sets, classical sublevel sets, and error bounds -/

section ZeroAndSublevelSets

variable {X : Type*}

/-- The zero set `{x ∈ A | θ x = 0}` of an extended-real function `θ : X → EReal` on `A : Set X`.
-/
def zeroSet (θ : X → EReal) (A : Set X) : Set X :=
  {x ∈ A | θ x = 0}

/-- Definitional equality for `zeroSet`. -/
theorem zeroSet_def (θ : X → EReal) (A : Set X) :
    zeroSet θ A = {x ∈ A | θ x = 0} :=
  rfl

/-- Membership characterization for `zeroSet θ A`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {θ : X → EReal} {A : Set X} {x : X} :
    x ∈ zeroSet θ A ↔ x ∈ A ∧ θ x = 0 :=
  Iff.rfl

/-- The zero set `zeroSet θ A` is contained in `A`. -/
theorem zeroSet_subset (θ : X → EReal) (A : Set X) : zeroSet θ A ⊆ A :=
  fun _ hx ↦ hx.1

/-- The nonpositive sublevel set `{x : X | f x ≤ 0}` of `f : X → EReal`. -/
def sublevelZeroSet (f : X → EReal) : Set X :=
  {x : X | f x ≤ 0}

/-- Definitional equality for `sublevelZeroSet`. -/
theorem sublevelZeroSet_def (f : X → EReal) :
    sublevelZeroSet f = {x : X | f x ≤ 0} :=
  rfl

/-- Membership characterization for `sublevelZeroSet f`. -/
@[simp, grind =]
theorem mem_sublevelZeroSet_iff {f : X → EReal} {x : X} :
    x ∈ sublevelZeroSet f ↔ f x ≤ 0 :=
  Iff.rfl

/-- Pointwise positive part `[f(x)]_+ = max (f x) 0` of an extended-real function `f : X → EReal`.
-/
noncomputable def posPartEReal (f : X → EReal) (x : X) : EReal :=
  max (f x) 0

/-- Definitional equality for `posPartEReal`. -/
theorem posPartEReal_def (f : X → EReal) :
    posPartEReal f = fun x ↦ max (f x) 0 :=
  rfl

/-- Pointwise evaluation of `posPartEReal f x`. -/
@[simp, grind =]
theorem posPartEReal_apply (f : X → EReal) (x : X) :
    posPartEReal f x = max (f x) 0 :=
  rfl

/-- The positive part `posPartEReal f x` is nonnegative everywhere. -/
theorem posPartEReal_nonneg (f : X → EReal) (x : X) : 0 ≤ posPartEReal f x :=
  le_max_right _ _

/-- The zero set of `posPartEReal f` over the whole space `Set.univ` coincides with the sublevel
set `sublevelZeroSet f`. -/
theorem zeroSet_posPartEReal_univ (f : X → EReal) :
    zeroSet (posPartEReal f) Set.univ = sublevelZeroSet f := by
  ext x
  simp only [mem_zeroSet_iff, mem_univ, true_and, posPartEReal_apply, mem_sublevelZeroSet_iff]
  exact ⟨fun h ↦ h ▸ le_max_left (f x) 0, fun h ↦ max_eq_right h⟩

end ZeroAndSublevelSets

section ErrorBoundPredicates

variable {X : Type*} [PseudoMetricSpace X]

/-- Classical global sublevel error bound: there exists `τ > 0` such that the extended distance
from every `x : X` to `sublevelZeroSet f` is at most `τ * posPartEReal f x`. -/
def HasClassicalSublevelErrorBound (f : X → EReal) : Prop :=
  ∃ τ > (0 : ℝ), ∀ x : X,
    (Metric.infEDist x (sublevelZeroSet f)).toEReal ≤ (τ : EReal) * posPartEReal f x

/-- Definitional equality for `HasClassicalSublevelErrorBound`. -/
theorem hasClassicalSublevelErrorBound_def (f : X → EReal) :
    HasClassicalSublevelErrorBound f =
      (∃ τ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (sublevelZeroSet f)).toEReal ≤ (τ : EReal) * posPartEReal f x) :=
  rfl

/-- Logical characterization of `HasClassicalSublevelErrorBound`. -/
@[simp, grind =]
theorem hasClassicalSublevelErrorBound_iff {f : X → EReal} :
    HasClassicalSublevelErrorBound f ↔
      ∃ τ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (sublevelZeroSet f)).toEReal ≤ (τ : EReal) * posPartEReal f x :=
  Iff.rfl

/-- Global error bound for `θ : X → EReal` on `A : Set X`: there exists `τ > 0` such that for all
`x ∈ A`, the extended distance from `x` to `zeroSet θ A` is at most `τ * θ x`. -/
def HasErrorBoundOn (θ : X → EReal) (A : Set X) : Prop :=
  ∃ τ > (0 : ℝ), ∀ x ∈ A,
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x

/-- Definitional equality for `HasErrorBoundOn`. -/
theorem hasErrorBoundOn_def (θ : X → EReal) (A : Set X) :
    HasErrorBoundOn θ A =
      (∃ τ > (0 : ℝ), ∀ x ∈ A,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x) :=
  rfl

/-- Logical characterization of `HasErrorBoundOn`. -/
@[simp, grind =]
theorem hasErrorBoundOn_iff {θ : X → EReal} {A : Set X} :
    HasErrorBoundOn θ A ↔
      ∃ τ > (0 : ℝ), ∀ x ∈ A,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x :=
  Iff.rfl

/-- When the zero set `zeroSet θ A` is nonempty, the extended distance `(Metric.infEDist x S₀)`
coerced to `EReal` agrees with the real metric distance `Metric.infDist x S₀`. -/
theorem infEDist_zeroSet_toEReal {θ : X → EReal} {A : Set X} (hS₀ : (zeroSet θ A).Nonempty)
    (x : X) :
    (Metric.infEDist x (zeroSet θ A)).toEReal = (Metric.infDist x (zeroSet θ A) : EReal) :=
  (EReal.coe_ennreal_toReal (Metric.infEDist_ne_top hS₀)).symm

/-- For a real-valued function `f : X → ℝ` with nonempty zero set on `A`, `HasErrorBoundOn`
coincides with the real-valued distance estimate `Metric.infDist x {y ∈ A | f y = 0} ≤ τ * f x`.
-/
theorem hasErrorBoundOn_coe_iff {f : X → ℝ} {A : Set X}
    (hS₀ : (zeroSet (fun z ↦ (f z : EReal)) A).Nonempty) :
    HasErrorBoundOn (fun z ↦ (f z : EReal)) A ↔
      ∃ τ > (0 : ℝ), ∀ x ∈ A, Metric.infDist x {y ∈ A | f y = 0} ≤ τ * f x := by
  have hset : zeroSet (fun z ↦ (f z : EReal)) A = {y ∈ A | f y = 0} := by
    ext y
    simp
  rw [hasErrorBoundOn_iff]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [infEDist_zeroSet_toEReal hS₀ x, hset, ← EReal.coe_mul, EReal.coe_le_coe_iff]

/-- Equivalence between `HasErrorBoundOn (posPartEReal f) Set.univ` and the classical sublevel
error bound `HasClassicalSublevelErrorBound f`. -/
theorem hasErrorBoundOn_posPartEReal_univ_iff (f : X → EReal) :
    HasErrorBoundOn (posPartEReal f) Set.univ ↔ HasClassicalSublevelErrorBound f := by
  simp [HasErrorBoundOn, HasClassicalSublevelErrorBound, zeroSet_posPartEReal_univ]

/-- Local error bound for `θ : X → EReal` on `A : Set X` at a point `x₀ : X`: there exist `τ > 0`
and `δ > 0` such that `(Metric.infEDist x (zeroSet θ A)).toEReal ≤ τ * θ x` for every
`x ∈ A ∩ Metric.ball x₀ δ`. -/
def HasLocalErrorBoundAt (θ : X → EReal) (A : Set X) (x₀ : X) : Prop :=
  ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x

/-- Definitional equality for `HasLocalErrorBoundAt`. -/
theorem hasLocalErrorBoundAt_def (θ : X → EReal) (A : Set X) (x₀ : X) :
    HasLocalErrorBoundAt θ A x₀ =
      (∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x) :=
  rfl

/-- Logical characterization of `HasLocalErrorBoundAt`. -/
@[simp, grind =]
theorem hasLocalErrorBoundAt_iff {θ : X → EReal} {A : Set X} {x₀ : X} :
    HasLocalErrorBoundAt θ A x₀ ↔
      ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x :=
  Iff.rfl

/-- Uniform local error bound for `θ : X → EReal` on `A : Set X`: there exist `τ > 0` and `δ > 0`
such that for every `x₀ ∈ zeroSet θ A` and every `x ∈ A ∩ Metric.ball x₀ δ`,
`(Metric.infEDist x (zeroSet θ A)).toEReal ≤ τ * θ x`. -/
def HasUniformLocalErrorBound (θ : X → EReal) (A : Set X) : Prop :=
  ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ zeroSet θ A, ∀ x ∈ A ∩ Metric.ball x₀ δ,
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x

/-- Definitional equality for `HasUniformLocalErrorBound`. -/
theorem hasUniformLocalErrorBound_def (θ : X → EReal) (A : Set X) :
    HasUniformLocalErrorBound θ A =
      (∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ zeroSet θ A, ∀ x ∈ A ∩ Metric.ball x₀ δ,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x) :=
  rfl

/-- Logical characterization of `HasUniformLocalErrorBound`. -/
@[simp, grind =]
theorem hasUniformLocalErrorBound_iff {θ : X → EReal} {A : Set X} :
    HasUniformLocalErrorBound θ A ↔
      ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ zeroSet θ A, ∀ x ∈ A ∩ Metric.ball x₀ δ,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x :=
  Iff.rfl

/-- A global error bound on `A` implies a uniform local error bound on `A`. -/
theorem HasErrorBoundOn.hasUniformLocalErrorBound {θ : X → EReal} {A : Set X}
    (h : HasErrorBoundOn θ A) : HasUniformLocalErrorBound θ A := by
  rcases h with ⟨τ, hτ, hbound⟩
  exact ⟨τ, hτ, 1, one_pos, fun _ _ x hx ↦ hbound x hx.1⟩

/-- A uniform local error bound on `A` implies a local error bound at every `x₀ ∈ zeroSet θ A`. -/
theorem HasUniformLocalErrorBound.hasLocalErrorBoundAt {θ : X → EReal} {A : Set X} {x₀ : X}
    (h : HasUniformLocalErrorBound θ A) (hx₀ : x₀ ∈ zeroSet θ A) :
    HasLocalErrorBoundAt θ A x₀ := by
  rcases h with ⟨τ, hτ, δ, hδ, hbound⟩
  exact ⟨τ, hτ, δ, hδ, hbound x₀ hx₀⟩

end ErrorBoundPredicates

/-! ### Hausdorff distance, sublevel mappings, global slope, and infimal extension -/

section HausdorffAndSublevels

/-- Representation of the Hausdorff extended distance `Metric.hausdorffEDist Q D` as the maximum of
the two directed excess suprema `⨆ x ∈ Q, Metric.infEDist x D` and `⨆ y ∈ D, Metric.infEDist y Q`.
-/
theorem hausdorffEDist_eq_max_iSup_infEDist {M : Type*} [PseudoEMetricSpace M] (Q D : Set M) :
    Metric.hausdorffEDist Q D =
      max (⨆ x ∈ Q, Metric.infEDist x D) (⨆ y ∈ D, Metric.infEDist y Q) :=
  Metric.hausdorffEDist_def Q D

variable {X : Type*}

/-- Sublevel-set mapping `Φ(t) = {x ∈ A | θ x ≤ t}` of `θ : X → EReal` on `A : Set X` at real
threshold `t : ℝ`. -/
def sublevelSet (θ : X → EReal) (A : Set X) (t : ℝ) : Set X :=
  {x ∈ A | θ x ≤ (t : EReal)}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def (θ : X → EReal) (A : Set X) (t : ℝ) :
    sublevelSet θ A t = {x ∈ A | θ x ≤ (t : EReal)} :=
  rfl

/-- Membership characterization for `sublevelSet θ A t`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {θ : X → EReal} {A : Set X} {t : ℝ} {x : X} :
    x ∈ sublevelSet θ A t ↔ x ∈ A ∧ θ x ≤ (t : EReal) :=
  Iff.rfl

/-- Every sublevel set `sublevelSet θ A t` is contained in `A`. -/
theorem sublevelSet_subset (θ : X → EReal) (A : Set X) (t : ℝ) :
    sublevelSet θ A t ⊆ A :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `sublevelSet θ A` in the threshold `t`. -/
theorem sublevelSet_mono {θ : X → EReal} {A : Set X} {s t : ℝ} (hst : s ≤ t) :
    sublevelSet θ A s ⊆ sublevelSet θ A t :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (EReal.coe_le_coe_iff.mpr hst)⟩

/-- For any `t ≥ 0`, the zero set `zeroSet θ A` is contained in `sublevelSet θ A t`. -/
theorem zeroSet_subset_sublevelSet {θ : X → EReal} {A : Set X} {t : ℝ} (ht : 0 ≤ t) :
    zeroSet θ A ⊆ sublevelSet θ A t :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans_le (EReal.coe_nonneg.mpr ht)⟩

/-- When `θ` is nonnegative on `A`, the zero-level set `sublevelSet θ A 0` equals `zeroSet θ A`. -/
@[simp]
theorem sublevelSet_zero_eq_zeroSet {θ : X → EReal} {A : Set X} (hθ : ∀ x ∈ A, 0 ≤ θ x) :
    sublevelSet θ A 0 = zeroSet θ A := by
  ext x
  simp only [mem_sublevelSet_iff, EReal.coe_zero, mem_zeroSet_iff]
  exact ⟨fun ⟨hxA, hx0⟩ ↦ ⟨hxA, le_antisymm hx0 (hθ x hxA)⟩, fun ⟨hxA, hx0⟩ ↦ ⟨hxA, hx0.le⟩⟩

/-- Inverse image `Φ⁻¹(x) = {t : ℝ | 0 ≤ t ∧ x ∈ sublevelSet θ A t}` of the sublevel-set mapping
restricted to `[0, +∞)`. -/
def sublevelInv (θ : X → EReal) (A : Set X) (x : X) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ x ∈ sublevelSet θ A t}

/-- Definitional equality for `sublevelInv`. -/
theorem sublevelInv_def (θ : X → EReal) (A : Set X) (x : X) :
    sublevelInv θ A x = {t : ℝ | 0 ≤ t ∧ x ∈ sublevelSet θ A t} :=
  rfl

/-- Membership characterization for `sublevelInv θ A x`. -/
@[simp, grind =]
theorem mem_sublevelInv_iff {θ : X → EReal} {A : Set X} {x : X} {t : ℝ} :
    t ∈ sublevelInv θ A x ↔ 0 ≤ t ∧ x ∈ sublevelSet θ A t :=
  Iff.rfl

/-- For `x ∈ A` with finite nonnegative value `0 ≤ θ x` and `θ x ≠ ⊤`, `sublevelInv θ A x` equals
the closed ray `Set.Ici (θ x).toReal`. -/
theorem sublevelInv_eq_Ici_of_ne_top {θ : X → EReal} {A : Set X} {x : X}
    (hxA : x ∈ A) (hθ0 : 0 ≤ θ x) (hθtop : θ x ≠ ⊤) :
    sublevelInv θ A x = Set.Ici (θ x).toReal := by
  have hbot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hθ0
  have hcoe : ((θ x).toReal : EReal) = θ x := EReal.coe_toReal hθtop hbot
  have hr0 : 0 ≤ (θ x).toReal := EReal.toReal_nonneg hθ0
  ext t
  simp only [mem_sublevelInv_iff, mem_sublevelSet_iff, mem_Ici]
  constructor
  · rintro ⟨-, -, hle⟩
    exact EReal.coe_le_coe_iff.mp (hcoe.trans_le hle)
  · intro hle
    exact ⟨hr0.trans hle, hxA, hcoe ▸ EReal.coe_le_coe_iff.mpr hle⟩

/-- When `θ x = ⊤`, the inverse sublevel set `sublevelInv θ A x` is empty. -/
theorem sublevelInv_eq_empty_of_eq_top {θ : X → EReal} {A : Set X} {x : X} (hθtop : θ x = ⊤) :
    sublevelInv θ A x = ∅ := by
  ext t
  simp [hθtop]

/-- For every `x ∈ A` with `0 ≤ θ x`, the extended distance from `0 : ℝ` to `sublevelInv θ A x`
coerced to `EReal` equals `θ x` (including the infinite case `θ x = ⊤`). -/
theorem infEDist_zero_sublevelInv_toEReal {θ : X → EReal} {A : Set X} {x : X}
    (hxA : x ∈ A) (hθ0 : 0 ≤ θ x) :
    (Metric.infEDist (0 : ℝ) (sublevelInv θ A x)).toEReal = θ x := by
  rcases eq_or_ne (θ x) ⊤ with htop | htop
  · rw [sublevelInv_eq_empty_of_eq_top htop, Metric.infEDist_empty, EReal.coe_ennreal_top, htop]
  · rw [sublevelInv_eq_Ici_of_ne_top hxA hθ0 htop]
    set r : ℝ := (θ x).toReal
    have hr0 : 0 ≤ r := EReal.toReal_nonneg hθ0
    have hbot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hθ0
    have hdist : Metric.infEDist (0 : ℝ) (Set.Ici r) = ENNReal.ofReal r := by
      refine le_antisymm ?_ ?_
      · refine (Metric.infEDist_le_edist_of_mem (le_rfl : r ∈ Set.Ici r)).trans_eq ?_
        rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr0]
      · rw [Metric.le_infEDist]
        intro t ht
        rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hr0.trans ht)]
        exact ENNReal.ofReal_le_ofReal ht
    change ((Metric.infEDist (0 : ℝ) (Set.Ici r) : ℝ≥0∞) : EReal) = θ x
    rw [hdist, EReal.coe_ennreal_ofReal, max_eq_left hr0]
    exact EReal.coe_toReal htop hbot

end HausdorffAndSublevels

section GlobalSlopeAndExtInf

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Global descending slope `m(x)` of `θ : X → EReal` relative to `A : Set X` at `x : X`, valued in
`ℝ≥0∞`. -/
noncomputable def globalSlope (θ : X → EReal) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨆ (y ∈ A) (_ : θ y < θ x), ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal

/-- Definitional equality for `globalSlope`. -/
theorem globalSlope_def (θ : X → EReal) (A : Set X) (x : X) :
    globalSlope θ A x =
      ⨆ (y ∈ A) (_ : θ y < θ x), ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal :=
  rfl

/-- When both `θ x` and `θ y` are finite extended reals, the difference quotient in `EReal`
converts via `EReal.toENNReal` to `ENNReal.ofReal` of the real difference quotient. -/
theorem toENNReal_sub_div_norm_of_ne_top {θ : X → EReal} {x y : X}
    (hx_bot : θ x ≠ ⊥) (hx_top : θ x ≠ ⊤) (hy_bot : θ y ≠ ⊥) (hy_top : θ y ≠ ⊤) :
    ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal =
      ENNReal.ofReal (((θ x).toReal - (θ y).toReal) / ‖x - y‖) := by
  have hx_coe : θ x = ((θ x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hy_coe : θ y = ((θ y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  conv_lhs => rw [hx_coe, hy_coe, ← EReal.coe_sub, ← EReal.coe_div, EReal.real_coe_toENNReal]

/-- When `θ x ≠ ⊤`, `θ y ≠ ⊥`, and `θ y < θ x`, the difference quotient in `EReal` converts via
`EReal.toENNReal` to `ENNReal.ofReal` of the real difference quotient. -/
theorem toENNReal_sub_div_norm_of_lt {θ : X → EReal} {x y : X}
    (hx_top : θ x ≠ ⊤) (hy_bot : θ y ≠ ⊥) (hxy : θ y < θ x) :
    ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal =
      ENNReal.ofReal (((θ x).toReal - (θ y).toReal) / ‖x - y‖) :=
  toENNReal_sub_div_norm_of_ne_top (ne_bot_of_le_ne_bot hy_bot hxy.le) hx_top hy_bot hxy.ne_top

/-- Lower bound on `globalSlope θ A x` from any feasible point `y ∈ A` with `θ y < θ x`. -/
theorem le_globalSlope_of_lt {θ : X → EReal} {A : Set X} {x y : X}
    (hyA : y ∈ A) (hxy : θ y < θ x) :
    ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal ≤ globalSlope θ A x := by
  rw [globalSlope_def]
  exact le_iSup₂_of_le y hyA (le_iSup_of_le hxy le_rfl)

/-- If `θ x = ⊤` and there exists a distinct point `y ∈ A` (`y ≠ x`) where `θ y < ⊤`, then the
global slope `globalSlope θ A x` is `⊤`. -/
theorem globalSlope_eq_top_of_eq_top {Y : Type*} [NormedAddCommGroup Y]
    {θ : Y → EReal} {A : Set Y} {x y : Y}
    (hx : θ x = ⊤) (hyA : y ∈ A) (hy_top : θ y < ⊤) (hyx : y ≠ x) :
    globalSlope θ A x = ⊤ := by
  refine top_unique ?_
  have hxy : θ y < θ x := hx ▸ hy_top
  have hnorm_pos : 0 < (‖x - y‖ : EReal) :=
    EReal.coe_pos.mpr (norm_sub_pos_iff.mpr hyx.symm)
  have hquot : ((θ x - θ y) / (‖x - y‖ : EReal)).toENNReal = ⊤ := by
    rw [hx, EReal.top_sub hy_top.ne,
      EReal.top_div_of_pos_ne_top hnorm_pos (EReal.coe_ne_top _), EReal.toENNReal_top]
  exact hquot ▸ le_globalSlope_of_lt hyA hxy

/-- Infimal extension `ζ(x) = ⨅ a ∈ A, (θ a + ‖x - a‖)` of `θ : X → EReal` from `A : Set X` to
the ambient space `X`. -/
noncomputable def extInfFun (θ : X → EReal) (A : Set X) (x : X) : EReal :=
  ⨅ a ∈ A, (θ a + (‖x - a‖ : EReal))

/-- Definitional equality for `extInfFun`. -/
theorem extInfFun_def (θ : X → EReal) (A : Set X) (x : X) :
    extInfFun θ A x = ⨅ a ∈ A, (θ a + (‖x - a‖ : EReal)) :=
  rfl

/-- Upper bound `extInfFun θ A x ≤ θ a + ‖x - a‖` for any `a ∈ A`. -/
theorem extInfFun_le_of_mem {θ : X → EReal} {A : Set X} {a : X} (ha : a ∈ A) (x : X) :
    extInfFun θ A x ≤ θ a + (‖x - a‖ : EReal) :=
  iInf₂_le a ha

/-- At any point `x ∈ A`, the infimal extension satisfies `extInfFun θ A x ≤ θ x`. -/
theorem extInfFun_le_self {θ : X → EReal} {A : Set X} {x : X} (hx : x ∈ A) :
    extInfFun θ A x ≤ θ x := by
  simpa using extInfFun_le_of_mem hx x

end GlobalSlopeAndExtInf

/-! ### Positive (Bouligand) tangent cone characterizations and ray lower bounds -/

section TangentCone

/-- Sequential positive-step characterization of `posTangentConeAt D x` in a real seminormed
space. -/
theorem mem_posTangentConeAt_iff_exists_seq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} {x d : X} :
    d ∈ posTangentConeAt D x ↔
      ∃ (t : ℕ → ℝ) (v : ℕ → X), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto v atTop (𝓝 d) ∧ ∀ k, x + t k • v k ∈ D :=
  VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos

/-- Monotone-step sequential characterization of the positive tangent cone `posTangentConeAt D x`:
`d ∈ posTangentConeAt D x` if and only if there exist a positive antitone sequence `t_k ↓ 0` and a
sequence `v_k → d` with `x + t_k • v_k ∈ D` for all `k`. -/
theorem mem_posTangentConeAt_iff_antitone_seq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} {x d : X} :
    d ∈ posTangentConeAt D x ↔
      ∃ (t : ℕ → ℝ) (v : ℕ → X), (∀ k, 0 < t k) ∧ Antitone t ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 d) ∧ ∀ k, x + t k • v k ∈ D := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨t, v, ht_pos, ht_lim, hv_lim, hmem⟩
    have hex : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ t m < t k := fun k ↦
      ((eventually_gt_atTop k).and (ht_lim.eventually (Iio_mem_nhds (ht_pos k)))).exists
    choose next hnext_gt hnext_lt using hex
    let φ : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ m ↦ next m) k
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k)
    have ht_anti : Antitone (t ∘ φ) :=
      (strictAnti_nat_of_succ_lt fun k ↦ hnext_lt (φ k)).antitone
    exact ⟨t ∘ φ, v ∘ φ, fun k ↦ ht_pos (φ k), ht_anti,
      ht_lim.comp hφ_mono.tendsto_atTop, hv_lim.comp hφ_mono.tendsto_atTop,
      fun k ↦ hmem (φ k)⟩
  · rintro ⟨t, v, ht_pos, -, ht_lim, hv_lim, hmem⟩
    exact ⟨t, v, ht_pos, ht_lim, hv_lim, hmem⟩

/-- Quantitative ray distance lower bound outside the positive tangent cone: if `D` is nonempty and
`v₀ ∉ posTangentConeAt D x₀`, then there exist `α > 0` and `t₀ > 0` such that
`α * t ≤ Metric.infDist (x₀ + t • v₀) D` for all `t ∈ (0, t₀)`. -/
theorem exists_infDist_ray_ge_of_notMem_posTangentConeAt {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} {x₀ v₀ : X}
    (hD : D.Nonempty) (hv₀ : v₀ ∉ posTangentConeAt D x₀) :
    ∃ α > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      α * t ≤ Metric.infDist (x₀ + t • v₀) D := by
  by_contra! h
  have hex : ∀ k : ℕ, ∃ t : ℝ, (0 < t ∧ t < 1 / ((k : ℝ) + 1)) ∧
      ∃ y ∈ D, dist (x₀ + t • v₀) y < (1 / ((k : ℝ) + 1)) * t := fun k ↦ by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases h (1 / ((k : ℝ) + 1)) hk (1 / ((k : ℝ) + 1)) hk with ⟨t, ht, hlt⟩
    exact ⟨t, ht, (Metric.infDist_lt_iff hD).mp hlt⟩
  choose t ht y hyD hydist using hex
  let w : ℕ → X := fun k ↦ (t k)⁻¹ • (y k - x₀)
  refine hv₀ (VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨t, w, fun k ↦ (ht k).1, ?_, ?_, ?_⟩)
  · refine squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htk : 0 < t k := (ht k).1
    have hsub : w k - v₀ = (t k)⁻¹ • (y k - (x₀ + t k • v₀)) := by
      simp only [w, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ htk.ne' v₀]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htk.le), ← dist_eq_norm,
      dist_comm, inv_mul_le_iff₀ htk, mul_comm]
    exact (hydist k).le
  · intro k
    have htk : (t k) ≠ 0 := (ht k).1.ne'
    dsimp only [w]
    rw [smul_inv_smul₀ htk, add_sub_cancel]
    exact hyD k

/-- Closedness of the positive tangent cone `posTangentConeAt D x` without assuming `IsClosed D`.
-/
theorem isClosed_posTangentConeAt_any {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (D : Set E) (x : E) :
    IsClosed (posTangentConeAt D x) :=
  VariationalAnalysis.isClosed_posTangentConeAt D x

/-- Radial-cone closure representation of `posTangentConeAt D x` for a convex set `D` at `x ∈ D`:
`posTangentConeAt D x = closure (⋃ (t : ℝ) (_ : 0 < t), (fun y ↦ t • (y - x)) '' D)`. -/
theorem posTangentConeAt_eq_closure_iUnion_smul_sub_of_convex {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] {D : Set E} (hD : Convex ℝ D)
    {x : E} (hx : x ∈ D) :
    posTangentConeAt D x = closure (⋃ (t : ℝ) (_ : 0 < t), (fun y ↦ t • (y - x)) '' D) := by
  rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hD hx]
  congr 1
  ext v
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact ⟨1, one_pos, x, hx, by simp⟩
    · exact ⟨t, ht_pos, y, hy, rfl⟩
  · rintro ⟨t, ht_pos, y, hy, hvy⟩
    exact ⟨t, ht_pos.le, y, hy, hvy.symm⟩

end TangentCone

/-! ### Extended-real Ekeland variational principle -/

section EkelandEReal

/-- **Extended-real Ekeland variational principle**: on a complete metric space `M`, if
`f : M → EReal` avoids `⊥`, is lower semicontinuous, is bounded below by a real constant `b`, and
`x₀ : M` satisfies `f x₀ ≠ ⊤` and `f x₀ ≤ sInf (Set.range f) + ε` with `ε > 0` and `lam > 0`, then
there exists `y : M` with `f y ≤ f x₀`, `f y ≠ ⊤`, `dist x₀ y ≤ lam`, and
`f y - ((ε / lam) * dist x y : EReal) < f x` for every `x ≠ y`. -/
theorem ekeland_variational_principle_ereal {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    {b : ℝ} (hbdd : ∀ x, (b : EReal) ≤ f x) {x₀ : M} (hx₀ : f x₀ ≠ ⊤)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hmin : f x₀ ≤ sInf (Set.range f) + (ε : EReal)) :
    ∃ y : M, f y ≤ f x₀ ∧ f y ≠ ⊤ ∧ dist x₀ y ≤ lam ∧
      ∀ x : M, x ≠ y → f y - (((ε / lam) * dist x y : ℝ) : EReal) < f x := by
  have hx₀_coe : ((f x₀).toReal : EReal) = f x₀ := EReal.coe_toReal hx₀ (hf_bot x₀)
  let C : ℝ := (f x₀).toReal + 1
  have hx₀_lt_C : f x₀ < (C : EReal) := by
    rw [← hx₀_coe, EReal.coe_lt_coe_iff]
    linarith
  have hbC : (b : EReal) ≤ (C : EReal) := (hbdd x₀).trans hx₀_lt_C.le
  let g : M → ℝ := fun x ↦ (min (f x) (C : EReal)).toReal
  have hg_coe : ∀ x : M, (g x : EReal) = min (f x) (C : EReal) := fun x ↦ by
    have hbot : min (f x) (C : EReal) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) (le_min (hbdd x) hbC)
    have htop : min (f x) (C : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top C) (min_le_right _ _)
    exact EReal.coe_toReal htop hbot
  have hg_lsc : LowerSemicontinuous g := by
    intro x r hr
    have hr' : (r : EReal) < min (f x) (C : EReal) := by
      rw [← hg_coe x, EReal.coe_lt_coe_iff]
      exact hr
    rw [lt_min_iff] at hr'
    filter_upwards [hf_lsc x r hr'.1] with z hz
    change r < g z
    rw [← EReal.coe_lt_coe_iff, hg_coe z, lt_min_iff]
    exact ⟨hz, hr'.2⟩
  have hsInf_le_x₀ : sInf (Set.range f) ≤ f x₀ := sInf_le (mem_range_self x₀)
  have hsInf_ge_b : (b : EReal) ≤ sInf (Set.range f) := by
    refine le_sInf ?_
    rintro _ ⟨x, rfl⟩
    exact hbdd x
  have hsInf_top : sInf (Set.range f) ≠ ⊤ := ne_top_of_le_ne_top hx₀ hsInf_le_x₀
  have hsInf_bot : sInf (Set.range f) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) hsInf_ge_b
  let m : ℝ := (sInf (Set.range f)).toReal
  have hm_coe : (m : EReal) = sInf (Set.range f) := EReal.coe_toReal hsInf_top hsInf_bot
  have hm_le_g : ∀ z : M, m ≤ g z := fun z ↦ by
    rw [← EReal.coe_le_coe_iff, hm_coe, hg_coe z, le_min_iff]
    exact ⟨sInf_le (mem_range_self z), hsInf_le_x₀.trans hx₀_lt_C.le⟩
  have hgx₀_coe : (g x₀ : EReal) = f x₀ := by
    rw [hg_coe x₀, min_eq_left hx₀_lt_C.le]
  have hgx₀_le : g x₀ ≤ m + ε := by
    rw [← EReal.coe_le_coe_iff, hgx₀_coe, EReal.coe_add, hm_coe]
    exact hmin
  obtain ⟨y, hy_le, hy_dist, hy_min, -⟩ :=
    VariationalAnalysis.exists_ekeland_two_param hg_lsc hm_le_g hε hlam hgx₀_le
  have hgx₀_eq : g x₀ = (f x₀).toReal := EReal.coe_injective (hgx₀_coe.trans hx₀_coe.symm)
  have hgy_lt_C : g y < C := by
    have hdist_nonneg : 0 ≤ (ε / lam) * dist y x₀ :=
      mul_nonneg (div_nonneg hε.le hlam.le) dist_nonneg
    dsimp only [C]
    linarith
  have hfy_lt_C : f y < (C : EReal) := by
    by_contra! hge
    have heq : (g y : EReal) = (C : EReal) := by
      rw [hg_coe y, min_eq_right hge]
    exact hgy_lt_C.ne (EReal.coe_injective heq)
  have hfy_top : f y ≠ ⊤ := (hfy_lt_C.trans (EReal.coe_lt_top C)).ne
  have hgy_coe : (g y : EReal) = f y := by
    rw [hg_coe y, min_eq_left hfy_lt_C.le]
  refine ⟨y, ?_, hfy_top, dist_comm x₀ y ▸ hy_dist, fun x hx ↦ ?_⟩
  · rw [← hgy_coe, ← hgx₀_coe, EReal.coe_le_coe_iff]
    have hdist_nonneg : 0 ≤ (ε / lam) * dist y x₀ :=
      mul_nonneg (div_nonneg hε.le hlam.le) dist_nonneg
    linarith
  · have hlt_real : g y - (ε / lam) * dist x y < g x := by linarith [hy_min x hx]
    calc
      f y - (((ε / lam) * dist x y : ℝ) : EReal)
        = ((g y - (ε / lam) * dist x y : ℝ) : EReal) := by
          rw [← hgy_coe, EReal.coe_sub]
      _ < (g x : EReal) := EReal.coe_lt_coe_iff.mpr hlt_real
      _ ≤ f x := by
          rw [hg_coe x]
          exact min_le_left _ _

end EkelandEReal

/-! ### Lipschitz, convex/concave, directional-derivative, and local modulus carriers -/

section LipschitzEReal

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Global real-valued Lipschitz continuity of an extended-real function `θ : X → EReal` with
constant `L`: `0 ≤ L`, `θ` takes finite real values everywhere, and
`|(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖` for all `x, y : X`. -/
def IsLipschitzWith (L : ℝ) (θ : X → EReal) : Prop :=
  0 ≤ L ∧ (∀ x, θ x ≠ ⊥ ∧ θ x ≠ ⊤) ∧ ∀ x y : X, |(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖

/-- Definitional equality for `IsLipschitzWith`. -/
theorem isLipschitzWith_def (L : ℝ) (θ : X → EReal) :
    IsLipschitzWith L θ =
      (0 ≤ L ∧ (∀ x, θ x ≠ ⊥ ∧ θ x ≠ ⊤) ∧
        ∀ x y : X, |(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖) :=
  rfl

/-- Logical characterization of `IsLipschitzWith`. -/
@[simp, grind =]
theorem isLipschitzWith_iff {L : ℝ} {θ : X → EReal} :
    IsLipschitzWith L θ ↔
      0 ≤ L ∧ (∀ x, θ x ≠ ⊥ ∧ θ x ≠ ⊤) ∧
        ∀ x y : X, |(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Characterization of `IsLipschitzWith` for a real-valued function `g : X → ℝ` coerced to
`EReal`. -/
theorem isLipschitzWith_coe_iff {L : ℝ} {g : X → ℝ} :
    IsLipschitzWith L (fun x ↦ (g x : EReal)) ↔
      0 ≤ L ∧ ∀ x y : X, |g x - g y| ≤ L * ‖x - y‖ := by
  simp [IsLipschitzWith]

/-- Nonnegativity of the Lipschitz constant `L` from `IsLipschitzWith L θ`. -/
theorem IsLipschitzWith.nonneg {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) : 0 ≤ L :=
  h.1

/-- An `IsLipschitzWith` function never takes the value `⊥`. -/
theorem IsLipschitzWith.ne_bot {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) (x : X) :
    θ x ≠ ⊥ :=
  (h.2.1 x).1

/-- An `IsLipschitzWith` function never takes the value `⊤`. -/
theorem IsLipschitzWith.ne_top {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) (x : X) :
    θ x ≠ ⊤ :=
  (h.2.1 x).2

/-- Real Lipschitz inequality `|(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖` from
`IsLipschitzWith L θ`. -/
theorem IsLipschitzWith.abs_toReal_sub_le {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ)
    (x y : X) : |(θ x).toReal - (θ y).toReal| ≤ L * ‖x - y‖ :=
  h.2.2 x y

/-- Every point value `θ x` of an `IsLipschitzWith` function equals `((θ x).toReal : EReal)`. -/
theorem IsLipschitzWith.coe_toReal {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) (x : X) :
    θ x = ((θ x).toReal : EReal) :=
  (EReal.coe_toReal (h.ne_top x) (h.ne_bot x)).symm

/-- Bridge from `IsLipschitzWith L θ` to Mathlib's `LipschitzWith` on `fun x ↦ (θ x).toReal`. -/
theorem IsLipschitzWith.lipschitzWith_toReal {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) :
    LipschitzWith ⟨L, h.1⟩ (fun x ↦ (θ x).toReal) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact h.2.2 x y

/-- Continuity of `fun x ↦ (θ x).toReal` for `IsLipschitzWith L θ`. -/
theorem IsLipschitzWith.continuous_toReal {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) :
    Continuous (fun x ↦ (θ x).toReal) :=
  h.lipschitzWith_toReal.continuous

/-- Continuity of `θ : X → EReal` for `IsLipschitzWith L θ`. -/
theorem IsLipschitzWith.continuous {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ) :
    Continuous θ := by
  have heq : θ = fun x ↦ ((θ x).toReal : EReal) := funext fun x ↦ h.coe_toReal x
  rw [heq]
  exact continuous_coe_real_ereal.comp h.continuous_toReal

/-- Lower semicontinuity of `θ` on any subset `A : Set X` when `IsLipschitzWith L θ` holds. -/
theorem IsLipschitzWith.lowerSemicontinuousOn {L : ℝ} {θ : X → EReal} (h : IsLipschitzWith L θ)
    (A : Set X) : LowerSemicontinuousOn θ A :=
  h.continuous.continuousOn.lowerSemicontinuousOn

end LipschitzEReal

section ConvexConcaveEReal

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Convexity of an extended-real function `θ : X → EReal` on a set `A : Set X`. -/
def IsConvexOnEReal (A : Set X) (θ : X → EReal) : Prop :=
  Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → θ (a • x + b • y) ≤ (a : EReal) * θ x + (b : EReal) * θ y

/-- Definitional equality for `IsConvexOnEReal`. -/
theorem isConvexOnEReal_def (A : Set X) (θ : X → EReal) :
    IsConvexOnEReal A θ =
      (Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → θ (a • x + b • y) ≤ (a : EReal) * θ x + (b : EReal) * θ y) :=
  rfl

/-- Logical characterization of `IsConvexOnEReal`. -/
@[simp, grind =]
theorem isConvexOnEReal_iff {A : Set X} {θ : X → EReal} :
    IsConvexOnEReal A θ ↔
      Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → θ (a • x + b • y) ≤ (a : EReal) * θ x + (b : EReal) * θ y :=
  Iff.rfl

/-- For a real-valued function `g : X → ℝ` coerced to `EReal`, `IsConvexOnEReal` coincides with
`ConvexOn ℝ A g`. -/
theorem isConvexOnEReal_coe_iff {A : Set X} {g : X → ℝ} :
    IsConvexOnEReal A (fun x ↦ (g x : EReal)) ↔ ConvexOn ℝ A g := by
  rw [isConvexOnEReal_iff, ConvexOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    smul_eq_mul, smul_eq_mul]

/-- Extracts convexity of the domain `A` from `IsConvexOnEReal A θ`. -/
theorem IsConvexOnEReal.convex {A : Set X} {θ : X → EReal} (h : IsConvexOnEReal A θ) :
    Convex ℝ A :=
  h.1

/-- If `θ` satisfies `IsConvexOnEReal A θ` and takes finite values (neither `⊥` nor `⊤`) on `A`,
then `fun x ↦ (θ x).toReal` is convex on `A`. -/
theorem IsConvexOnEReal.convexOn_toReal_of_ne_top {A : Set X} {θ : X → EReal}
    (h : IsConvexOnEReal A θ) (hbot : ∀ x ∈ A, θ x ≠ ⊥) (htop : ∀ x ∈ A, θ x ≠ ⊤) :
    ConvexOn ℝ A (fun x ↦ (θ x).toReal) := by
  refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hzA : a • x + b • y ∈ A := h.1 hx hy ha hb hab
  have hineq := h.2 hx hy ha hb hab
  rw [← EReal.coe_toReal (htop _ hzA) (hbot _ hzA), ← EReal.coe_toReal (htop x hx) (hbot x hx),
    ← EReal.coe_toReal (htop y hy) (hbot y hy), ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  simpa only [smul_eq_mul] using hineq

/-- Concavity of an extended-real function `θ : X → EReal` on a set `A : Set X`. -/
def IsConcaveOnEReal (A : Set X) (θ : X → EReal) : Prop :=
  Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * θ x + (b : EReal) * θ y ≤ θ (a • x + b • y)

/-- Definitional equality for `IsConcaveOnEReal`. -/
theorem isConcaveOnEReal_def (A : Set X) (θ : X → EReal) :
    IsConcaveOnEReal A θ =
      (Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * θ x + (b : EReal) * θ y ≤ θ (a • x + b • y)) :=
  rfl

/-- Logical characterization of `IsConcaveOnEReal`. -/
@[simp, grind =]
theorem isConcaveOnEReal_iff {A : Set X} {θ : X → EReal} :
    IsConcaveOnEReal A θ ↔
      Convex ℝ A ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → (a : EReal) * θ x + (b : EReal) * θ y ≤ θ (a • x + b • y) :=
  Iff.rfl

/-- For a real-valued function `g : X → ℝ` coerced to `EReal`, `IsConcaveOnEReal` coincides with
`ConcaveOn ℝ A g`. -/
theorem isConcaveOnEReal_coe_iff {A : Set X} {g : X → ℝ} :
    IsConcaveOnEReal A (fun x ↦ (g x : EReal)) ↔ ConcaveOn ℝ A g := by
  rw [isConcaveOnEReal_iff, ConcaveOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    smul_eq_mul, smul_eq_mul]

/-- Extracts convexity of the domain `A` from `IsConcaveOnEReal A θ`. -/
theorem IsConcaveOnEReal.convex {A : Set X} {θ : X → EReal} (h : IsConcaveOnEReal A θ) :
    Convex ℝ A :=
  h.1

/-- If `θ` satisfies `IsConcaveOnEReal A θ` and takes finite values (neither `⊥` nor `⊤`) on `A`,
then `fun x ↦ (θ x).toReal` is concave on `A`. -/
theorem IsConcaveOnEReal.concaveOn_toReal_of_ne_top {A : Set X} {θ : X → EReal}
    (h : IsConcaveOnEReal A θ) (hbot : ∀ x ∈ A, θ x ≠ ⊥) (htop : ∀ x ∈ A, θ x ≠ ⊤) :
    ConcaveOn ℝ A (fun x ↦ (θ x).toReal) := by
  refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hzA : a • x + b • y ∈ A := h.1 hx hy ha hb hab
  have hineq := h.2 hx hy ha hb hab
  rw [← EReal.coe_toReal (htop _ hzA) (hbot _ hzA), ← EReal.coe_toReal (htop x hx) (hbot x hx),
    ← EReal.coe_toReal (htop y hy) (hbot y hy), ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  simpa only [smul_eq_mul] using hineq

end ConvexConcaveEReal

section DirectionalDerivatives

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Right-hand directional derivative predicate `θ'(x; v) = d`: `θ` is finite at `x`, eventually
finite along `x + t • v` for small `t > 0`, and the difference quotient
`((θ (x + t • v)).toReal - (θ x).toReal) / t` tends to `d` along `𝓝[>] 0`. -/
def HasDirDerivAt (θ : X → EReal) (d : ℝ) (x v : X) : Prop :=
  θ x ≠ ⊥ ∧ θ x ≠ ⊤ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), θ (x + t • v) ≠ ⊥ ∧ θ (x + t • v) ≠ ⊤) ∧
    Tendsto (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (𝓝[>] 0) (𝓝 d)

/-- Definitional equality for `HasDirDerivAt`. -/
theorem hasDirDerivAt_def (θ : X → EReal) (d : ℝ) (x v : X) :
    HasDirDerivAt θ d x v =
      (θ x ≠ ⊥ ∧ θ x ≠ ⊤ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), θ (x + t • v) ≠ ⊥ ∧ θ (x + t • v) ≠ ⊤) ∧
        Tendsto (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (𝓝[>] 0) (𝓝 d)) :=
  rfl

/-- Logical characterization of `HasDirDerivAt`. -/
@[simp, grind =]
theorem hasDirDerivAt_iff {θ : X → EReal} {d : ℝ} {x v : X} :
    HasDirDerivAt θ d x v ↔
      θ x ≠ ⊥ ∧ θ x ≠ ⊤ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), θ (x + t • v) ≠ ⊥ ∧ θ (x + t • v) ≠ ⊤) ∧
        Tendsto (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

/-- For a real-valued function `g : X → ℝ` coerced to `EReal`, `HasDirDerivAt` reduces to right
convergence of `(g (x + t • v) - g x) / t` along `𝓝[>] 0`. -/
theorem hasDirDerivAt_coe_iff {g : X → ℝ} {d : ℝ} {x v : X} :
    HasDirDerivAt (fun z ↦ (g z : EReal)) d x v ↔
      Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t) (𝓝[>] 0) (𝓝 d) := by
  simp [HasDirDerivAt]

/-- Extracts `θ x ≠ ⊥` from `HasDirDerivAt θ d x v`. -/
theorem HasDirDerivAt.ne_bot {θ : X → EReal} {d : ℝ} {x v : X} (h : HasDirDerivAt θ d x v) :
    θ x ≠ ⊥ :=
  h.1

/-- Extracts `θ x ≠ ⊤` from `HasDirDerivAt θ d x v`. -/
theorem HasDirDerivAt.ne_top {θ : X → EReal} {d : ℝ} {x v : X} (h : HasDirDerivAt θ d x v) :
    θ x ≠ ⊤ :=
  h.2.1

/-- Extracts difference-quotient convergence along `𝓝[>] 0` from `HasDirDerivAt θ d x v`. -/
theorem HasDirDerivAt.tendsto_div {θ : X → EReal} {d : ℝ} {x v : X} (h : HasDirDerivAt θ d x v) :
    Tendsto (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (𝓝[>] 0) (𝓝 d) :=
  h.2.2.2

/-- Converts `HasDirDerivAt θ d x v` to `HasDerivWithinAt` on `Set.Ioi 0` at `0`. -/
theorem HasDirDerivAt.hasDerivWithinAt {θ : X → EReal} {d : ℝ} {x v : X}
    (h : HasDirDerivAt θ d x v) :
    HasDerivWithinAt (fun t : ℝ ↦ (θ (x + t • v)).toReal) d (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))]
  refine h.2.2.2.congr fun t ↦ ?_
  simp [slope_def_field]

/-- Existence of a finite directional derivative of `θ` at `x` in direction `v`. -/
def DirDifferentiableAt (θ : X → EReal) (x v : X) : Prop :=
  ∃ d : ℝ, HasDirDerivAt θ d x v

/-- Definitional equality for `DirDifferentiableAt`. -/
theorem dirDifferentiableAt_def (θ : X → EReal) (x v : X) :
    DirDifferentiableAt θ x v = (∃ d : ℝ, HasDirDerivAt θ d x v) :=
  rfl

/-- Logical characterization of `DirDifferentiableAt`. -/
@[simp, grind =]
theorem dirDifferentiableAt_iff {θ : X → EReal} {x v : X} :
    DirDifferentiableAt θ x v ↔ ∃ d : ℝ, HasDirDerivAt θ d x v :=
  Iff.rfl

/-- Directional derivative `θ'(x; v)` of `θ : X → EReal` at `x` in direction `v`, defined via the
right-hand derivative `derivWithin (fun t : ℝ ↦ (θ (x + t • v)).toReal) (Set.Ioi 0) 0`. -/
noncomputable def dirDeriv (θ : X → EReal) (x v : X) : ℝ :=
  derivWithin (fun t : ℝ ↦ (θ (x + t • v)).toReal) (Set.Ioi 0) 0

/-- Definitional equality for `dirDeriv`. -/
theorem dirDeriv_def (θ : X → EReal) (x v : X) :
    dirDeriv θ x v = derivWithin (fun t : ℝ ↦ (θ (x + t • v)).toReal) (Set.Ioi 0) 0 :=
  rfl

/-- If `HasDirDerivAt θ d x v` holds, then `dirDeriv θ x v = d`. -/
theorem HasDirDerivAt.dirDeriv_eq {θ : X → EReal} {d : ℝ} {x v : X} (h : HasDirDerivAt θ d x v) :
    dirDeriv θ x v = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))

/-- Directional differentiability implies `HasDirDerivAt θ (dirDeriv θ x v) x v`. -/
theorem DirDifferentiableAt.hasDirDerivAt {θ : X → EReal} {x v : X}
    (h : DirDifferentiableAt θ x v) : HasDirDerivAt θ (dirDeriv θ x v) x v := by
  rcases h with ⟨d, hd⟩
  rwa [hd.dirDeriv_eq]

/-- Uniqueness of the directional derivative `HasDirDerivAt`. -/
theorem HasDirDerivAt.unique {θ : X → EReal} {d₁ d₂ : ℝ} {x v : X}
    (h₁ : HasDirDerivAt θ d₁ x v) (h₂ : HasDirDerivAt θ d₂ x v) : d₁ = d₂ :=
  h₁.dirDeriv_eq.symm.trans h₂.dirDeriv_eq

/-- At any finite-valued point `x`, the directional derivative in the zero direction is `0`. -/
theorem hasDirDerivAt_zero_right {θ : X → EReal} {x : X} (hbot : θ x ≠ ⊥) (htop : θ x ≠ ⊤) :
    HasDirDerivAt θ 0 x 0 := by
  refine ⟨hbot, htop, Eventually.of_forall fun t ↦ ?_, ?_⟩
  · simp [hbot, htop]
  · simp

/-- The directional derivative `dirDeriv θ x 0` in the zero direction vanishes identically. -/
@[simp]
theorem dirDeriv_zero_right (θ : X → EReal) (x : X) : dirDeriv θ x 0 = 0 := by
  simp [dirDeriv_def]

/-- Positive homogeneity of `HasDirDerivAt` in the direction argument for `0 ≤ α`. -/
theorem HasDirDerivAt.smul_dir {θ : X → EReal} {d α : ℝ} {x v : X}
    (hα : 0 ≤ α) (h : HasDirDerivAt θ d x v) : HasDirDerivAt θ (α * d) x (α • v) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simpa using hasDirDerivAt_zero_right h.1 h.2.1
  · have htend : Tendsto (fun t : ℝ ↦ α * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul α).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos hα_pos ht
    have hpt : ∀ t : ℝ, x + t • (α • v) = x + (α * t) • v := fun t ↦ by
      rw [smul_smul, mul_comm]
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · refine (htend.eventually h.2.2.1).mono fun t ht ↦ ?_
      simpa only [hpt t] using ht
    · have hlim := (h.2.2.2.comp htend).const_mul α
      refine hlim.congr fun t ↦ ?_
      change α * (((θ (x + (α * t) • v)).toReal - (θ x).toReal) / (α * t)) =
        ((θ (x + t • (α • v))).toReal - (θ x).toReal) / t
      rw [hpt t, ← mul_div_assoc, mul_div_mul_left _ t hα_pos.ne']

/-- Positive homogeneity `dirDeriv θ x (α • v) = α * dirDeriv θ x v` for `0 ≤ α` under
`DirDifferentiableAt θ x v`. -/
theorem DirDifferentiableAt.dirDeriv_smul {θ : X → EReal} {α : ℝ} {x v : X}
    (hα : 0 ≤ α) (h : DirDifferentiableAt θ x v) :
    dirDeriv θ x (α • v) = α * dirDeriv θ x v :=
  (h.hasDirDerivAt.smul_dir hα).dirDeriv_eq

end DirectionalDerivatives

section UnitSphereAndLocalModuli

/-- Unit-sphere minimal directional derivative
`φ(x) = inf { θ'(x; v) | v ∈ posTangentConeAt A x, ‖v‖ = 1 }` valued in `EReal`. -/
noncomputable def unitSphereMinDirDeriv {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : X → EReal) (A : Set X) (x : X) : EReal :=
  sInf ((fun v ↦ (dirDeriv θ x v : EReal)) '' {v ∈ posTangentConeAt A x | ‖v‖ = 1})

/-- Definitional equality for `unitSphereMinDirDeriv`. -/
theorem unitSphereMinDirDeriv_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : X → EReal) (A : Set X) (x : X) :
    unitSphereMinDirDeriv θ A x =
      sInf ((fun v ↦ (dirDeriv θ x v : EReal)) '' {v ∈ posTangentConeAt A x | ‖v‖ = 1}) :=
  rfl

/-- Upper bound `unitSphereMinDirDeriv θ A x ≤ dirDeriv θ x v` for any unit tangent vector
`v ∈ posTangentConeAt A x` with `‖v‖ = 1`. -/
theorem unitSphereMinDirDeriv_le_of_mem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {x v : X} (hv : v ∈ posTangentConeAt A x) (hnorm : ‖v‖ = 1) :
    unitSphereMinDirDeriv θ A x ≤ (dirDeriv θ x v : EReal) :=
  sInf_le ⟨v, ⟨hv, hnorm⟩, rfl⟩

/-- Universal property for lower bounds on `unitSphereMinDirDeriv θ A x`. -/
theorem le_unitSphereMinDirDeriv_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {x : X} {c : EReal} :
    c ≤ unitSphereMinDirDeriv θ A x ↔
      ∀ v ∈ posTangentConeAt A x, ‖v‖ = 1 → c ≤ (dirDeriv θ x v : EReal) := by
  rw [unitSphereMinDirDeriv_def, le_sInf_iff]
  constructor
  · intro h v hv hnorm
    exact h _ ⟨v, ⟨hv, hnorm⟩, rfl⟩
  · rintro h _ ⟨v, ⟨hv, hnorm⟩, rfl⟩
    exact h v hv hnorm

/-- Local sharp minimum of `θ : X → EReal` on `A : Set X` at `x₀ : X`: there exist `κ > 0` and
`δ > 0` such that `κ * ‖x - x₀‖ ≤ θ x` for all `x ∈ A ∩ Metric.ball x₀ δ`. -/
def HasLocalSharpMinimumAt {X : Type*} [SeminormedAddCommGroup X]
    (θ : X → EReal) (A : Set X) (x₀ : X) : Prop :=
  ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
    ((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x

/-- Definitional equality for `HasLocalSharpMinimumAt`. -/
theorem hasLocalSharpMinimumAt_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : X → EReal) (A : Set X) (x₀ : X) :
    HasLocalSharpMinimumAt θ A x₀ =
      (∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
        ((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x) :=
  rfl

/-- Logical characterization of `HasLocalSharpMinimumAt`. -/
@[simp, grind =]
theorem hasLocalSharpMinimumAt_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : X → EReal} {A : Set X} {x₀ : X} :
    HasLocalSharpMinimumAt θ A x₀ ↔
      ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ,
        ((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x :=
  Iff.rfl

/-- Sharp-minimum modulus `β` of `θ : X → EReal` on `A : Set X` at `x₀ : X`, defined in `ℝ≥0∞` as
the supremum of all positive sharp-minimum constants `r > 0`. -/
noncomputable def sharpMinimumModulus {X : Type*} [SeminormedAddCommGroup X]
    (θ : X → EReal) (A : Set X) (x₀ : X) : ℝ≥0∞ :=
  sSup {κ : ℝ≥0∞ | ∃ r > (0 : ℝ), κ = ENNReal.ofReal r ∧ ∃ δ > (0 : ℝ),
    ∀ x ∈ A ∩ Metric.ball x₀ δ, ((r * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x}

/-- Definitional equality for `sharpMinimumModulus`. -/
theorem sharpMinimumModulus_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : X → EReal) (A : Set X) (x₀ : X) :
    sharpMinimumModulus θ A x₀ =
      sSup {κ : ℝ≥0∞ | ∃ r > (0 : ℝ), κ = ENNReal.ofReal r ∧ ∃ δ > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball x₀ δ, ((r * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x} :=
  rfl

/-- Any admissible local sharp-minimum constant `r > 0` bounds `sharpMinimumModulus θ A x₀` from
below. -/
theorem le_sharpMinimumModulus_of_bound {X : Type*} [SeminormedAddCommGroup X]
    {θ : X → EReal} {A : Set X} {x₀ : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hbound : ∀ x ∈ A ∩ Metric.ball x₀ δ, ((r * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x) :
    ENNReal.ofReal r ≤ sharpMinimumModulus θ A x₀ :=
  le_sSup ⟨r, hr, rfl, δ, hδ, hbound⟩

/-- Positivity of `sharpMinimumModulus θ A x₀` is equivalent to `HasLocalSharpMinimumAt θ A x₀`. -/
@[simp, grind =]
theorem sharpMinimumModulus_pos_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : X → EReal} {A : Set X} {x₀ : X} :
    0 < sharpMinimumModulus θ A x₀ ↔ HasLocalSharpMinimumAt θ A x₀ := by
  rw [sharpMinimumModulus_def, lt_sSup_iff, hasLocalSharpMinimumAt_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl, δ, hδ, hbound⟩, -⟩
    exact ⟨r, hr, δ, hδ, hbound⟩
  · rintro ⟨r, hr, δ, hδ, hbound⟩
    exact ⟨ENNReal.ofReal r, ⟨r, hr, rfl, δ, hδ, hbound⟩, ENNReal.ofReal_pos.mpr hr⟩

/-- Vanishing of `sharpMinimumModulus θ A x₀` is equivalent to failure of
`HasLocalSharpMinimumAt θ A x₀`. -/
theorem sharpMinimumModulus_eq_zero_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : X → EReal} {A : Set X} {x₀ : X} :
    sharpMinimumModulus θ A x₀ = 0 ↔ ¬ HasLocalSharpMinimumAt θ A x₀ := by
  rw [← sharpMinimumModulus_pos_iff, pos_iff_ne_zero, Classical.not_not]

/-- Optimal local error bound constant `τ*(x₀)` of `θ : X → EReal` on `A : Set X` at `x₀ : X`,
valued in `ℝ≥0∞` (taking `⊤` when no local error bound exists). -/
noncomputable def optimalLocalErrorBoundConst {X : Type*} [PseudoMetricSpace X]
    (θ : X → EReal) (A : Set X) (x₀ : X) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | ∃ r > (0 : ℝ), τ = ENNReal.ofReal r ∧ ∃ δ > (0 : ℝ),
    ∀ x ∈ A ∩ Metric.ball x₀ δ, (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (r : EReal) * θ x}

/-- Definitional equality for `optimalLocalErrorBoundConst`. -/
theorem optimalLocalErrorBoundConst_def {X : Type*} [PseudoMetricSpace X]
    (θ : X → EReal) (A : Set X) (x₀ : X) :
    optimalLocalErrorBoundConst θ A x₀ =
      sInf {τ : ℝ≥0∞ | ∃ r > (0 : ℝ), τ = ENNReal.ofReal r ∧ ∃ δ > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball x₀ δ,
          (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (r : EReal) * θ x} :=
  rfl

/-- Any admissible local error-bound constant `r > 0` bounds `optimalLocalErrorBoundConst θ A x₀`
from above. -/
theorem optimalLocalErrorBoundConst_le_of_bound {X : Type*} [PseudoMetricSpace X]
    {θ : X → EReal} {A : Set X} {x₀ : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hbound : ∀ x ∈ A ∩ Metric.ball x₀ δ,
      (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (r : EReal) * θ x) :
    optimalLocalErrorBoundConst θ A x₀ ≤ ENNReal.ofReal r :=
  sInf_le ⟨r, hr, rfl, δ, hδ, hbound⟩

/-- Finiteness `optimalLocalErrorBoundConst θ A x₀ < ⊤` is equivalent to
`HasLocalErrorBoundAt θ A x₀`. -/
@[simp, grind =]
theorem optimalLocalErrorBoundConst_lt_top_iff {X : Type*} [PseudoMetricSpace X]
    {θ : X → EReal} {A : Set X} {x₀ : X} :
    optimalLocalErrorBoundConst θ A x₀ < ⊤ ↔ HasLocalErrorBoundAt θ A x₀ := by
  rw [optimalLocalErrorBoundConst_def, sInf_lt_iff, hasLocalErrorBoundAt_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl, δ, hδ, hbound⟩, -⟩
    exact ⟨r, hr, δ, hδ, hbound⟩
  · rintro ⟨r, hr, δ, hδ, hbound⟩
    exact ⟨ENNReal.ofReal r, ⟨r, hr, rfl, δ, hδ, hbound⟩, ENNReal.ofReal_lt_top⟩

/-- Infinite optimal constant `optimalLocalErrorBoundConst θ A x₀ = ⊤` is equivalent to failure of
`HasLocalErrorBoundAt θ A x₀`. -/
theorem optimalLocalErrorBoundConst_eq_top_iff {X : Type*} [PseudoMetricSpace X]
    {θ : X → EReal} {A : Set X} {x₀ : X} :
    optimalLocalErrorBoundConst θ A x₀ = ⊤ ↔ ¬ HasLocalErrorBoundAt θ A x₀ := by
  rw [← optimalLocalErrorBoundConst_lt_top_iff, not_lt, top_le_iff]

end UnitSphereAndLocalModuli

end Papers.arxiv_2607_29004
