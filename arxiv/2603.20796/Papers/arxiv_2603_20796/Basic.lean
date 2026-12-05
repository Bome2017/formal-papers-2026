module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshmi Kanta Dey, Subhadip Pal, "On the
   geometry of $G$-norm", arXiv:2603.20796, https://arxiv.org/abs/2603.20796. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry
public import PaperLib.Analysis.Normed.NumericalRange
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Analysis.Normed.BohnenblustKarlin
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Basic Definitions: Classical and Relative Numerical Ranges, $G$-Norm, and Indices

This module formalizes Section 1 of Lakshmi Kanta Dey and Subhadip Pal,
*On the geometry of $G$-norm* (`arXiv:2603.20796`), under standard Lean axioms.

## Main declarations

* `unitCircle`, `supportFunctionals`, `normAttainingSet`: unit circle `S^1`, support functionals
  `J_{‖·‖}(x)`, and norm-attaining unit vectors `M_G`.
* `classicalNumericalRange`, `classicalNumericalRadius`, `classicalNumericalIndex`: classical
  spatial numerical range `V(T)`, radius `ν(T)`, and numerical index `n(X)`.
* `relNumericalRange`, `relNumericalRadius`, `IsSpearOperator`: relative numerical range `V_G(T)`,
  radius `ν_G(T)`, compactness, maximum attainment, the inf-sup formula, and spear operators.
* `gNorm`, `gSeminorm`, `IsGNorm`, `GNormSpace`: the `G`-(semi-)norm `‖T‖_G`, its bundled
  `Seminorm 𝕜 (X →L[𝕜] Z)`, the seminormed operator space `GNormSpace G Z`, and the canonical
  dual embedding `GNormSpace.dualToStrongDual`.
* `relNumericalIndex`, `relNumericalIndexOne`, `relNumericalIndexTwo`, `IsRelativeSpearOperator`:
  the three relative numerical indices `n_G`, `n_G^(1)`, `n_G^(2)` and relative spear operators.

## Source correspondence

* Section 1 (`arXiv:2603.20796`, Introduction): `unitCircle` (`S^1`), `supportFunctionals`
  (`J_{‖·‖}`), `normAttainingSet` (`M_G`), `classicalNumericalRange` (`V(T)`),
  `classicalNumericalRadius` (`ν(T)`), `classicalNumericalIndex` (`n(X)`),
  `relNumericalRange` (`V_G(T)`), `relNumericalRadius` (`ν_G(T)`),
  `relNumericalRadius_eq_sInf_sSup`, `IsSpearOperator`, `gNorm` (Definition 1.1),
  `relNumericalRadius_le_gNorm`, `relNumericalIndex` (`n_G`), `relNumericalIndexOne` (`n_G^(1)`),
  `relNumericalIndexTwo` (`n_G^(2)`), `IsGNorm`, `IsRelativeSpearOperator` (Definition 1.2), and
  `isRelativeSpearOperator_iff_relNumericalIndexTwo_eq_one`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2603_20796

/-! ### Section 1: Basic sets and classical numerical invariants -/

section UnitCircleAndSupport

/-- The unit circle `S^1 = {ω ∈ 𝕜 | ‖ω‖ = 1}` in `𝕜` (`ℝ` or `ℂ`). -/
def unitCircle (𝕜 : Type*) [RCLike 𝕜] : Set 𝕜 := {ω : 𝕜 | ‖ω‖ = 1}

theorem unitCircle_def (𝕜 : Type*) [RCLike 𝕜] : unitCircle 𝕜 = {ω : 𝕜 | ‖ω‖ = 1} := rfl

@[simp, grind =]
theorem mem_unitCircle_iff {𝕜 : Type*} [RCLike 𝕜] {ω : 𝕜} :
    ω ∈ unitCircle 𝕜 ↔ ‖ω‖ = 1 := Iff.rfl

theorem unitCircle_eq_sphere (𝕜 : Type*) [RCLike 𝕜] :
    unitCircle 𝕜 = Metric.sphere (0 : 𝕜) 1 := by ext; simp

theorem one_mem_unitCircle (𝕜 : Type*) [RCLike 𝕜] : (1 : 𝕜) ∈ unitCircle 𝕜 := by simp

theorem neg_mem_unitCircle_iff {𝕜 : Type*} [RCLike 𝕜] {ω : 𝕜} :
    -ω ∈ unitCircle 𝕜 ↔ ω ∈ unitCircle 𝕜 := by simp

theorem mul_mem_unitCircle {𝕜 : Type*} [RCLike 𝕜] {ω₁ ω₂ : 𝕜}
    (h₁ : ω₁ ∈ unitCircle 𝕜) (h₂ : ω₂ ∈ unitCircle 𝕜) : ω₁ * ω₂ ∈ unitCircle 𝕜 := by
  simp [mem_unitCircle_iff.mp h₁, mem_unitCircle_iff.mp h₂]

theorem conj_mem_unitCircle {𝕜 : Type*} [RCLike 𝕜] {ω : 𝕜} (h : ω ∈ unitCircle 𝕜) :
    star ω ∈ unitCircle 𝕜 := by simpa using h

theorem unitCircle_nonempty (𝕜 : Type*) [RCLike 𝕜] : (unitCircle 𝕜).Nonempty :=
  ⟨1, one_mem_unitCircle 𝕜⟩

theorem isCompact_unitCircle (𝕜 : Type*) [RCLike 𝕜] : IsCompact (unitCircle 𝕜) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [unitCircle_eq_sphere]; exact isCompact_sphere (0 : 𝕜) 1

theorem exists_unitCircle_mul_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ∃ ω ∈ unitCircle 𝕜, ω * z = (‖z‖ : 𝕜) := by
  obtain ⟨ω, hω, hmul⟩ := RCLike.exists_norm_eq_mul_self z
  exact ⟨ω, hω, hmul.symm⟩

/-- The set `J_{‖·‖}(x) = {f ∈ S_{X^*} | f x = ‖x‖}` of support functionals at `x : X`,
reusing canonical `BishopPhelpsBollobas.normingStates`. -/
abbrev supportFunctionals (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) : Set (StrongDual 𝕜 X) :=
  PaperLib.BishopPhelpsBollobas.normingStates 𝕜 X x

theorem supportFunctionals_def (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) :
    supportFunctionals 𝕜 x = {f : StrongDual 𝕜 X | ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜)} := by
  ext f
  exact PaperLib.BishopPhelpsBollobas.mem_normingStates_iff

@[grind =]
theorem mem_supportFunctionals_iff {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} {f : StrongDual 𝕜 X} :
    f ∈ supportFunctionals 𝕜 x ↔ ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜) :=
  PaperLib.BishopPhelpsBollobas.mem_normingStates_iff

theorem mem_supportFunctionals_iff_norm_le {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : ‖x‖ ≠ 0)
    {f : StrongDual 𝕜 X} :
    f ∈ supportFunctionals 𝕜 x ↔ ‖f‖ ≤ 1 ∧ f x = (‖x‖ : 𝕜) := by
  rw [mem_supportFunctionals_iff]
  refine ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun ⟨hle, hfx⟩ ↦ ⟨le_antisymm hle ?_, hfx⟩⟩
  have hb := f.le_opNorm x
  rw [hfx, RCLike.norm_ofReal, abs_norm] at hb
  exact one_le_of_le_mul_right₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)) hb

theorem supportFunctionals_nonempty_of_norm_ne_zero (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : ‖x‖ ≠ 0) :
    (supportFunctionals 𝕜 x).Nonempty :=
  PaperLib.BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero hx

theorem supportFunctionals_nonempty_of_exists_norm_ne_zero (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ∃ y : X, ‖y‖ ≠ 0) (x : X) :
    (supportFunctionals 𝕜 x).Nonempty := by
  by_cases hx : ‖x‖ = 0
  · obtain ⟨y, hy⟩ := hX
    obtain ⟨f, hf, _⟩ := exists_dual_vector 𝕜 y hy
    refine ⟨f, mem_supportFunctionals_iff.mpr ⟨hf, ?_⟩⟩
    have hfx0 : ‖f x‖ ≤ 0 := by simpa [hx] using f.le_opNorm x
    simp [norm_le_zero_iff.mp hfx0, hx]
  · exact supportFunctionals_nonempty_of_norm_ne_zero 𝕜 hx

theorem supportFunctionals_nonempty (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] (x : X) :
    (supportFunctionals 𝕜 x).Nonempty :=
  PaperLib.BishopPhelpsBollobas.normingStates_nonempty x

theorem supportFunctionals_subset_closedBall {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) :
    supportFunctionals 𝕜 x ⊆ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := fun _ hf ↦
  Metric.sphere_subset_closedBall hf.1

theorem convex_supportFunctionals_of_norm_ne_zero {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : ‖x‖ ≠ 0) :
    Convex ℝ (supportFunctionals 𝕜 x) :=
  PaperLib.BishopPhelpsBollobas.convex_normingStates hx

theorem isCompact_weakDual_supportFunctionals_of_norm_ne_zero {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : ‖x‖ ≠ 0) :
    IsCompact (WeakDual.toStrongDual ⁻¹' supportFunctionals 𝕜 x) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have heq : WeakDual.toStrongDual ⁻¹' supportFunctionals 𝕜 x =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩
        {φ : WeakDual 𝕜 X | φ x = (‖x‖ : 𝕜)} := by
    ext φ
    rw [Set.mem_preimage, mem_supportFunctionals_iff_norm_le hx]
    simp
  rw [heq]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).inter_right
    (isClosed_eq (WeakDual.eval_continuous x) continuous_const)

/-- The norm-attaining unit sphere set `M_G = {x ∈ S_X | ‖G x‖ = ‖G‖}` of `G : X →L[𝕜] Y`. -/
def normAttainingSet {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (G : X →L[𝕜] Y) : Set X :=
  {x : X | ‖x‖ = 1 ∧ ‖G x‖ = ‖G‖}

theorem normAttainingSet_def {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (G : X →L[𝕜] Y) :
    normAttainingSet G = {x : X | ‖x‖ = 1 ∧ ‖G x‖ = ‖G‖} := rfl

@[simp, grind =]
theorem mem_normAttainingSet_iff {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X →L[𝕜] Y} {x : X} :
    x ∈ normAttainingSet G ↔ ‖x‖ = 1 ∧ ‖G x‖ = ‖G‖ := Iff.rfl

theorem normAttainingSet_subset_sphere {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (G : X →L[𝕜] Y) :
    normAttainingSet G ⊆ Metric.sphere (0 : X) 1 := fun _ hx ↦ by simpa using hx.1

theorem isClosed_normAttainingSet {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (G : X →L[𝕜] Y) :
    IsClosed (normAttainingSet G) :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq G.continuous.norm continuous_const)

theorem isCompact_normAttainingSet {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (G : X →L[𝕜] Y) :
    IsCompact (normAttainingSet G) := by
  have : ProperSpace X := FiniteDimensional.proper_rclike 𝕜 X
  exact (isCompact_sphere (0 : X) 1).of_isClosed_subset (isClosed_normAttainingSet G)
    (normAttainingSet_subset_sphere G)

end UnitCircleAndSupport

section ClassicalNumerical

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The classical spatial numerical range `V(T)` of `T : X →L[𝕜] X`,
reusing canonical `NormedSpace.spatialNumericalRange`. -/
abbrev classicalNumericalRange (T : X →L[𝕜] X) : Set 𝕜 :=
  NormedSpace.spatialNumericalRange 𝕜 T

@[grind =]
theorem mem_classicalNumericalRange_iff {T : X →L[𝕜] X} {z : 𝕜} :
    z ∈ classicalNumericalRange T ↔
      ∃ (x : X) (x' : StrongDual 𝕜 X), ‖x‖ = 1 ∧ ‖x'‖ = 1 ∧ x' x = 1 ∧ x' (T x) = z := by
  rw [classicalNumericalRange, NormedSpace.mem_spatialNumericalRange_iff]
  constructor
  · rintro ⟨x, hx, x', hx', rfl⟩
    rw [TauCeti.mem_dualitySet_iff, hx, RCLike.ofReal_one, one_pow] at hx'
    exact ⟨x, x', hx, hx'.2, hx'.1, rfl⟩
  · rintro ⟨x, x', hx, hx', hxx', rfl⟩
    refine ⟨x, hx, x', ?_, rfl⟩
    rw [TauCeti.mem_dualitySet_iff, hx, RCLike.ofReal_one, one_pow]
    exact ⟨hxx', hx'⟩

theorem classicalNumericalRange_def (T : X →L[𝕜] X) :
    classicalNumericalRange T =
      {z : 𝕜 | ∃ (x : X) (x' : StrongDual 𝕜 X), ‖x‖ = 1 ∧ ‖x'‖ = 1 ∧ x' x = 1 ∧ x' (T x) = z} := by
  ext z
  exact mem_classicalNumericalRange_iff

theorem norm_le_of_mem_classicalNumericalRange {T : X →L[𝕜] X} {z : 𝕜}
    (hz : z ∈ classicalNumericalRange T) : ‖z‖ ≤ ‖T‖ :=
  (NormedSpace.norm_le_spatialNumericalRadius hz).trans
    (NormedSpace.spatialNumericalRadius_le_norm T)

theorem classicalNumericalRange_nonempty [Nontrivial X] (T : X →L[𝕜] X) :
    (classicalNumericalRange T).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let x : X := (‖v‖ : 𝕜)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨x', hx', hxx'⟩ := exists_dual_vector 𝕜 x (by simp [hx])
  exact ⟨x' (T x), mem_classicalNumericalRange_iff.mpr
    ⟨x, x', hx, hx', by simpa [hx] using hxx', rfl⟩⟩

/-- The classical numerical radius `ν(T) = sup {|λ| : λ ∈ V(T)}`,
reusing canonical `NormedSpace.spatialNumericalRadius`. -/
abbrev classicalNumericalRadius (T : X →L[𝕜] X) : ℝ :=
  NormedSpace.spatialNumericalRadius 𝕜 T

theorem classicalNumericalRadius_def (T : X →L[𝕜] X) :
    classicalNumericalRadius T = sSup ((fun z : 𝕜 ↦ ‖z‖) '' classicalNumericalRange T) :=
  NormedSpace.spatialNumericalRadius_def 𝕜 T

theorem classicalNumericalRadius_nonneg (T : X →L[𝕜] X) :
    0 ≤ classicalNumericalRadius T :=
  NormedSpace.spatialNumericalRadius_nonneg T

theorem classicalNumericalRadius_le_opNorm (T : X →L[𝕜] X) :
    classicalNumericalRadius T ≤ ‖T‖ :=
  NormedSpace.spatialNumericalRadius_le_norm T

theorem classicalNumericalRadius_zero : classicalNumericalRadius (0 : X →L[𝕜] X) = 0 :=
  NormedSpace.spatialNumericalRadius_zero

theorem classicalNumericalRadius_smul (c : 𝕜) (T : X →L[𝕜] X) :
    classicalNumericalRadius (c • T) = ‖c‖ * classicalNumericalRadius T :=
  NormedSpace.spatialNumericalRadius_smul c T

theorem classicalNumericalRadius_neg (T : X →L[𝕜] X) :
    classicalNumericalRadius (-T) = classicalNumericalRadius T :=
  NormedSpace.spatialNumericalRadius_neg T

variable (𝕜 X) in
/-- The classical numerical index `n(X) = inf {ν(T) | T : X →L[𝕜] X, ‖T‖ = 1}`. -/
def classicalNumericalIndex : ℝ :=
  sInf ((fun T : X →L[𝕜] X ↦ classicalNumericalRadius T) '' {T : X →L[𝕜] X | ‖T‖ = 1})

omit [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] in
theorem classicalNumericalIndex_def (𝕜' X' : Type*) [RCLike 𝕜']
    [NormedAddCommGroup X'] [NormedSpace 𝕜' X'] :
    classicalNumericalIndex 𝕜' X' =
      sInf ((fun T : X' →L[𝕜'] X' ↦ classicalNumericalRadius T) '' {T : X' →L[𝕜'] X' | ‖T‖ = 1}) :=
  rfl

theorem classicalNumericalIndex_nonneg : 0 ≤ classicalNumericalIndex 𝕜 X :=
  Real.sInf_nonneg (by rintro _ ⟨T, _, rfl⟩; exact classicalNumericalRadius_nonneg T)

theorem classicalNumericalIndex_le_one : classicalNumericalIndex 𝕜 X ≤ 1 := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hemp : {T : X →L[𝕜] X | ‖T‖ = 1} = ∅ := by ext T; simp [Subsingleton.elim T 0]
    simp only [classicalNumericalIndex, hemp, Set.image_empty, Real.sInf_empty]
    norm_num
  · have hid : ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := ContinuousLinearMap.norm_id
    have hbdd : BddBelow ((fun T : X →L[𝕜] X ↦ classicalNumericalRadius T) ''
        {T : X →L[𝕜] X | ‖T‖ = 1}) :=
      ⟨0, by rintro _ ⟨T, _, rfl⟩; exact classicalNumericalRadius_nonneg T⟩
    exact (csInf_le hbdd ⟨ContinuousLinearMap.id 𝕜 X, hid, rfl⟩).trans
      ((classicalNumericalRadius_le_opNorm _).trans_eq hid)

end ClassicalNumerical

/-! ### Helper lemmas for norm-one operators and Cantor attainment -/

section NontrivialAndApproxHelpers

theorem nontrivial_domain_of_norm_ne_zero {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X →L[𝕜] Y} (hG : ‖G‖ ≠ 0) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hG (by simp [Subsingleton.elim G 0])

theorem nontrivial_codomain_of_norm_ne_zero {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X →L[𝕜] Y} (hG : ‖G‖ ≠ 0) : Nontrivial Y := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hG (by simp [Subsingleton.elim G 0])

theorem nontrivial_domain_of_norm_eq_one {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) : Nontrivial X :=
  nontrivial_domain_of_norm_ne_zero (hG ▸ one_ne_zero)

theorem nontrivial_codomain_of_norm_eq_one {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) : Nontrivial Y :=
  nontrivial_codomain_of_norm_ne_zero (hG ▸ one_ne_zero)

theorem exists_norm_eq_one_norm_apply_gt {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : X, ‖x‖ = 1 ∧ 1 - δ < ‖G x‖ := by
  have hX : Nontrivial X := nontrivial_domain_of_norm_eq_one hG
  by_cases hneg : 1 - δ < 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    refine ⟨(‖v‖ : 𝕜)⁻¹ • v, ?_, hneg.trans_le (norm_nonneg _)⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · push Not at hneg
    by_contra! hle
    have hG_le : ‖G‖ ≤ 1 - δ := G.opNorm_le_bound hneg fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : X := (‖z‖ : 𝕜)⁻¹ • z
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
        have hGz : ‖G z‖ = ‖z‖ * ‖G u‖ := by
          simp only [u, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos]
          rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
        rw [hGz, mul_comm]
        exact mul_le_mul_of_nonneg_right (hle u hu) hz_pos.le
    linarith

theorem exists_norm_eq_one_dual_re_apply_gt {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : X) (y' : StrongDual 𝕜 Y), ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) := by
  have hY : Nontrivial Y := nontrivial_codomain_of_norm_eq_one hG
  obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG hδ
  obtain ⟨y', hy', hy'Gx⟩ := exists_dual_vector' 𝕜 (G x)
  exact ⟨x, y', hx, hy', by simpa [hy'Gx] using hGx⟩

/-- Cantor intersection for a monotone family of closures `δ ↦ closure (S δ)` over `δ > 0`. -/
theorem nonempty_iInter_closure_of_antitone {α : Type*} [TopologicalSpace α]
    {S : ℝ → Set α} (hmono : ∀ ⦃δ₁ δ₂ : ℝ⦄, 0 < δ₁ → δ₁ ≤ δ₂ → S δ₁ ⊆ S δ₂)
    (hne : ∀ δ > 0, (S δ).Nonempty) (hcpt : ∀ δ > 0, IsCompact (closure (S δ))) :
    (⋂ δ ∈ Set.Ioi (0 : ℝ), closure (S δ)).Nonempty := by
  have hdir : Directed (· ⊇ ·) (fun δ : Set.Ioi (0 : ℝ) ↦ closure (S δ.1)) := fun δ₁ δ₂ ↦
    ⟨⟨min δ₁.1 δ₂.1, lt_min δ₁.2 δ₂.2⟩,
      closure_mono (hmono (lt_min δ₁.2 δ₂.2) (min_le_left _ _)),
      closure_mono (hmono (lt_min δ₁.2 δ₂.2) (min_le_right _ _))⟩
  simpa [Set.iInter_subtype] using
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun δ : Set.Ioi (0 : ℝ) ↦ closure (S δ.1)) hdir
      (fun δ ↦ (hne δ.1 δ.2).closure) (fun δ ↦ hcpt δ.1 δ.2) (fun _ ↦ isClosed_closure)

private lemma sSup_image_closure_eq {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} (hg : Continuous g) {S : Set α} (hne : S.Nonempty) (hbdd : BddAbove (g '' S)) :
    sSup (g '' closure S) = sSup (g '' S) := by
  refine le_antisymm ?_ (csSup_le_csSup ?_ (hne.image g) (image_mono subset_closure))
  · refine csSup_le (hne.closure.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact closure_minimal (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)
      (isClosed_Iic.preimage hg) hx
  · obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by
      rintro _ ⟨x, hx, rfl⟩
      exact closure_minimal (fun y hy ↦ hM ⟨y, hy, rfl⟩) (isClosed_Iic.preimage hg) hx⟩

/-- Maximum attainment on `⋂ δ > 0, closure (S δ)` matching `inf_{δ > 0} sup_{x ∈ S δ} g x`. -/
theorem isGreatest_image_iInter_closure_of_antitone {α : Type*} [TopologicalSpace α]
    {S : ℝ → Set α} (hmono : ∀ ⦃δ₁ δ₂ : ℝ⦄, 0 < δ₁ → δ₁ ≤ δ₂ → S δ₁ ⊆ S δ₂)
    (hne : ∀ δ > 0, (S δ).Nonempty) (hcpt : ∀ δ > 0, IsCompact (closure (S δ)))
    {g : α → ℝ} (hg : Continuous g) :
    IsGreatest (g '' (⋂ δ ∈ Set.Ioi (0 : ℝ), closure (S δ)))
      (sInf ((fun δ : ℝ ↦ sSup (g '' S δ)) '' Set.Ioi (0 : ℝ))) := by
  set M := sInf ((fun δ : ℝ ↦ sSup (g '' S δ)) '' Set.Ioi (0 : ℝ))
  have hcl (δ : ℝ) (hδ : 0 < δ) : sSup (g '' closure (S δ)) = sSup (g '' S δ) :=
    sSup_image_closure_eq hg (hne δ hδ)
      (((hcpt δ hδ).image hg).bddAbove.mono (image_mono subset_closure))
  have hnonempty_iInter := nonempty_iInter_closure_of_antitone hmono hne hcpt
  have hM_bdd : BddBelow ((fun δ : ℝ ↦ sSup (g '' S δ)) '' Set.Ioi (0 : ℝ)) := by
    obtain ⟨x₀, hx₀⟩ := hnonempty_iInter
    refine ⟨g x₀, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact (le_csSup ((hcpt δ hδ).image hg).bddAbove
      ⟨x₀, (Set.mem_iInter₂.mp hx₀ δ hδ), rfl⟩).trans_eq (hcl δ hδ)
  have hle : ∀ r ∈ g '' (⋂ δ ∈ Set.Ioi (0 : ℝ), closure (S δ)), r ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact (le_csSup ((hcpt δ hδ).image hg).bddAbove
      ⟨x, (Set.mem_iInter₂.mp hx δ hδ), rfl⟩).trans_eq (hcl δ hδ)
  have hmem : M ∈ g '' (⋂ δ ∈ Set.Ioi (0 : ℝ), closure (S δ)) := by
    let K : Set.Ioi (0 : ℝ) → Set α := fun δ ↦ closure (S δ.1) ∩ {x : α | M ≤ g x}
    have hK_ne : ∀ δ : Set.Ioi (0 : ℝ), (K δ).Nonempty := fun δ ↦ by
      have hne_im : (g '' closure (S δ.1)).Nonempty := (hne δ.1 δ.2).closure.image g
      obtain ⟨x, hx, hgx⟩ := ((hcpt δ.1 δ.2).image hg).sSup_mem hne_im
      refine ⟨x, hx, ?_⟩
      change M ≤ g x
      rw [hgx, hcl δ.1 δ.2]
      exact csInf_le hM_bdd ⟨δ.1, δ.2, rfl⟩
    have hK_dir : Directed (· ⊇ ·) K := fun δ₁ δ₂ ↦
      ⟨⟨min δ₁.1 δ₂.1, lt_min δ₁.2 δ₂.2⟩,
        Set.inter_subset_inter_left _ (closure_mono (hmono (lt_min δ₁.2 δ₂.2) (min_le_left _ _))),
        Set.inter_subset_inter_left _ (closure_mono (hmono (lt_min δ₁.2 δ₂.2) (min_le_right _ _)))⟩
    have hK_closed (δ : Set.Ioi (0 : ℝ)) : IsClosed (K δ) :=
      isClosed_closure.inter (isClosed_le continuous_const hg)
    have hK_cpt (δ : Set.Ioi (0 : ℝ)) : IsCompact (K δ) :=
      (hcpt δ.1 δ.2).of_isClosed_subset (hK_closed δ) Set.inter_subset_left
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir
      hK_ne hK_cpt hK_closed
    have hx_iInter : x ∈ ⋂ δ ∈ Set.Ioi (0 : ℝ), closure (S δ) :=
      Set.mem_iInter₂.mpr fun δ hδ ↦ (Set.mem_iInter.mp hx ⟨δ, hδ⟩).1
    exact ⟨x, hx_iInter, le_antisymm (hle (g x) ⟨x, hx_iInter, rfl⟩)
      (Set.mem_iInter.mp hx ⟨1, zero_lt_one⟩).2⟩
  exact ⟨hmem, hle⟩

end NontrivialAndApproxHelpers

/-! ### Section 1 (continued): Relative numerical range, radius, and spear operators -/

section RelativeNumericalRange

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private abbrev relRangeApprox (G T : X →L[𝕜] Y) (δ : ℝ) : Set 𝕜 :=
  {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = z}

/-- The relative numerical range
`V_G(T) = ⋂ δ > 0, closure {y' (T x) | ‖x‖ = 1, ‖y'‖ = 1, 1 - δ < Re (y' (G x))}`. -/
def relNumericalRange (G T : X →L[𝕜] Y) : Set 𝕜 :=
  ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
    ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = z}

theorem relNumericalRange_def (G T : X →L[𝕜] Y) :
    relNumericalRange G T =
      ⋂ δ ∈ Set.Ioi (0 : ℝ), closure {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = z} := rfl

@[simp, grind =]
theorem mem_relNumericalRange_iff {G T : X →L[𝕜] Y} {z : 𝕜} :
    z ∈ relNumericalRange G T ↔
      ∀ δ > 0, z ∈ closure {w : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = w} := by
  simp [relNumericalRange]

private lemma relRangeApprox_closure_subset_closedBall (G T : X →L[𝕜] Y) (δ : ℝ) :
    closure (relRangeApprox G T δ) ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ := by
  refine closure_minimal ?_ isClosed_closedBall
  rintro _ ⟨x, y', hx, hy', -, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
    _ ≤ 1 * (‖T‖ * ‖x‖) := by rw [hy']; gcongr; exact T.le_opNorm x
    _ = ‖T‖ := by rw [hx, one_mul, mul_one]

theorem relNumericalRange_subset_closedBall (G T : X →L[𝕜] Y) :
    relNumericalRange G T ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ := fun _ hz ↦
  relRangeApprox_closure_subset_closedBall G T 1 (mem_relNumericalRange_iff.mp hz 1 zero_lt_one)

theorem isClosed_relNumericalRange (G T : X →L[𝕜] Y) : IsClosed (relNumericalRange G T) :=
  isClosed_biInter fun _ _ ↦ isClosed_closure

theorem isCompact_relNumericalRange (G T : X →L[𝕜] Y) : IsCompact (relNumericalRange G T) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (isCompact_closedBall (0 : 𝕜) ‖T‖).of_isClosed_subset
    (isClosed_relNumericalRange G T) (relNumericalRange_subset_closedBall G T)

theorem relNumericalRange_nonempty {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    (relNumericalRange G T).Nonempty := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine nonempty_iInter_closure_of_antitone (S := relRangeApprox G T) ?_ ?_ ?_
  · intro δ₁ δ₂ _ hle z hz
    rcases hz with ⟨x, y', hx, hy', hre, rfl⟩
    exact ⟨x, y', hx, hy', lt_of_le_of_lt (sub_le_sub_left hle _) hre, rfl⟩
  · intro δ hδ
    obtain ⟨x, y', hx, hy', hre⟩ := exists_norm_eq_one_dual_re_apply_gt hG hδ
    exact ⟨y' (T x), x, y', hx, hy', hre, rfl⟩
  · intro δ _
    exact (isCompact_closedBall (0 : 𝕜) ‖T‖).of_isClosed_subset isClosed_closure
      (relRangeApprox_closure_subset_closedBall G T δ)

/-- The relative numerical radius `ν_G(T) = sup {|λ| : λ ∈ V_G(T)}`. -/
def relNumericalRadius (G T : X →L[𝕜] Y) : ℝ :=
  sSup ((fun z : 𝕜 ↦ ‖z‖) '' relNumericalRange G T)

theorem relNumericalRadius_def (G T : X →L[𝕜] Y) :
    relNumericalRadius G T = sSup ((fun z : 𝕜 ↦ ‖z‖) '' relNumericalRange G T) := rfl

theorem relNumericalRadius_nonneg (G T : X →L[𝕜] Y) : 0 ≤ relNumericalRadius G T := by
  rw [relNumericalRadius]
  rcases (relNumericalRange G T).eq_empty_or_nonempty with hemp | _
  · simp [hemp]
  · exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z)

theorem norm_le_relNumericalRadius {G T : X →L[𝕜] Y} {z : 𝕜}
    (hz : z ∈ relNumericalRange G T) : ‖z‖ ≤ relNumericalRadius G T := by
  refine le_csSup ⟨‖T‖, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using relNumericalRange_subset_closedBall G T hw

theorem relNumericalRadius_le_opNorm (G T : X →L[𝕜] Y) : relNumericalRadius G T ≤ ‖T‖ := by
  rw [relNumericalRadius]
  rcases (relNumericalRange G T).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using relNumericalRange_subset_closedBall G T hz

theorem isGreatest_norm_relNumericalRange {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    IsGreatest ((fun z : 𝕜 ↦ ‖z‖) '' relNumericalRange G T) (relNumericalRadius G T) := by
  have hcpt := (isCompact_relNumericalRange G T).image continuous_norm
  exact ⟨hcpt.sSup_mem ((relNumericalRange_nonempty hG T).image _),
    fun _ hr ↦ le_csSup hcpt.bddAbove hr⟩

theorem exists_mem_relNumericalRange_norm_eq {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    ∃ z ∈ relNumericalRange G T, ‖z‖ = relNumericalRadius G T :=
  (isGreatest_norm_relNumericalRange hG T).1

/-- Inf-sup representation of the relative numerical radius `ν_G(T)` when `‖G‖ = 1`. -/
theorem relNumericalRadius_eq_sInf_sSup {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T : X →L[𝕜] Y) :
    relNumericalRadius G T =
      sInf ((fun δ : ℝ ↦ sSup ((fun z : 𝕜 ↦ ‖z‖) '' {z : 𝕜 | ∃ (x : X) (y' : StrongDual 𝕜 Y),
        ‖x‖ = 1 ∧ ‖y'‖ = 1 ∧ 1 - δ < RCLike.re (y' (G x)) ∧ y' (T x) = z})) '' Set.Ioi 0) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hgr := isGreatest_image_iInter_closure_of_antitone (S := relRangeApprox G T)
    (fun δ₁ δ₂ _ hle z hz ↦ by
      rcases hz with ⟨x, y', hx, hy', hre, rfl⟩
      exact ⟨x, y', hx, hy', lt_of_le_of_lt (sub_le_sub_left hle _) hre, rfl⟩)
    (fun δ hδ ↦ by
      obtain ⟨x, y', hx, hy', hre⟩ := exists_norm_eq_one_dual_re_apply_gt hG hδ
      exact ⟨y' (T x), x, y', hx, hy', hre, rfl⟩)
    (fun δ _ ↦ (isCompact_closedBall (0 : 𝕜) ‖T‖).of_isClosed_subset isClosed_closure
      (relRangeApprox_closure_subset_closedBall G T δ))
    continuous_norm
  exact (isGreatest_norm_relNumericalRange hG T).unique hgr

@[simp]
theorem relNumericalRadius_zero (G : X →L[𝕜] Y) : relNumericalRadius G 0 = 0 :=
  le_antisymm (by simpa using relNumericalRadius_le_opNorm G 0) (relNumericalRadius_nonneg G 0)

theorem relNumericalRange_smul_of_ne_zero (G T : X →L[𝕜] Y) {c : 𝕜} (hc : c ≠ 0) :
    relNumericalRange G (c • T) = c • relNumericalRange G T := by
  let e : 𝕜 ≃ₜ 𝕜 := Homeomorph.mulLeft₀ c hc
  have he (z : 𝕜) : e z = c * z := rfl
  have hset (δ : ℝ) : relRangeApprox G (c • T) δ = e '' relRangeApprox G T δ := by
    ext u
    simp only [relRangeApprox, Set.mem_ofPred_eq, Set.mem_image, he]
    exact ⟨by rintro ⟨x, y', hx, hy', hre, rfl⟩
              exact ⟨y' (T x), ⟨x, y', hx, hy', hre, rfl⟩, by simp⟩,
      by rintro ⟨_, ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
         exact ⟨x, y', hx, hy', hre, by simp⟩⟩
  ext w
  simp only [Set.mem_smul_set, smul_eq_mul, mem_relNumericalRange_iff]
  constructor
  · intro hw
    refine ⟨c⁻¹ * w, fun δ hδ ↦ ?_, mul_inv_cancel_left₀ hc w⟩
    have hwδ : w ∈ closure (relRangeApprox G (c • T) δ) := hw δ hδ
    rw [hset δ, ← e.image_closure] at hwδ
    obtain ⟨u, hu, huw⟩ := hwδ
    have : u = c⁻¹ * w := by rw [← huw, he, inv_mul_cancel_left₀ hc]
    exact this ▸ hu
  · rintro ⟨u, hu, rfl⟩ δ hδ
    change c * u ∈ closure (relRangeApprox G (c • T) δ)
    rw [hset δ, ← e.image_closure]
    exact Set.mem_image_of_mem e (hu δ hδ)

@[simp]
theorem relNumericalRadius_smul (G : X →L[𝕜] Y) (c : 𝕜) (T : X →L[𝕜] Y) :
    relNumericalRadius G (c • T) = ‖c‖ * relNumericalRadius G T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have himg : (fun z : 𝕜 ↦ ‖z‖) '' relNumericalRange G (c • T) =
      ‖c‖ • ((fun z : 𝕜 ↦ ‖z‖) '' relNumericalRange G T) := by
    rw [relNumericalRange_smul_of_ne_zero G T hc]
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨‖z‖, ⟨z, hz, rfl⟩, (norm_mul c z).symm⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨c * z, ⟨z, hz, rfl⟩, norm_mul c z⟩⟩
  rw [relNumericalRadius, himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
  rfl

@[simp]
theorem relNumericalRadius_neg (G T : X →L[𝕜] Y) :
    relNumericalRadius G (-T) = relNumericalRadius G T := by
  simpa using relNumericalRadius_smul G (-1 : 𝕜) T

theorem relNumericalRadius_add_le {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) (T₁ T₂ : X →L[𝕜] Y) :
    relNumericalRadius G (T₁ + T₂) ≤ relNumericalRadius G T₁ + relNumericalRadius G T₂ := by
  rw [relNumericalRadius_eq_sInf_sSup hG (T₁ + T₂),
    relNumericalRadius_eq_sInf_sSup hG T₁,
    relNumericalRadius_eq_sInf_sSup hG T₂]
  set f : (X →L[𝕜] Y) → ℝ → ℝ := fun T δ ↦ sSup ((fun z : 𝕜 ↦ ‖z‖) '' relRangeApprox G T δ)
  have hf_bdd (T : X →L[𝕜] Y) (δ : ℝ) :
      BddAbove ((fun z : 𝕜 ↦ ‖z‖) '' relRangeApprox G T δ) :=
    ⟨‖T‖, by rintro _ ⟨_, ⟨x, y', hx, hy', -, rfl⟩, rfl⟩
             calc ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
               _ ≤ 1 * (‖T‖ * ‖x‖) := by rw [hy']; gcongr; exact T.le_opNorm x
               _ = ‖T‖ := by rw [hx, one_mul, mul_one]⟩
  have hf_ne (T : X →L[𝕜] Y) {δ : ℝ} (hδ : 0 < δ) :
      ((fun z : 𝕜 ↦ ‖z‖) '' relRangeApprox G T δ).Nonempty := by
    obtain ⟨x, y', hx, hy', hre⟩ := exists_norm_eq_one_dual_re_apply_gt hG hδ
    exact ⟨‖y' (T x)‖, y' (T x), ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
  have hf_mono (T : X →L[𝕜] Y) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
      f T δ₁ ≤ f T δ₂ := by
    refine csSup_le (hf_ne T hδ₁) ?_
    rintro _ ⟨_, ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
    exact le_csSup (hf_bdd T δ₂) ⟨y' (T x), ⟨x, y', hx, hy',
      lt_of_le_of_lt (sub_le_sub_left hle _) hre, rfl⟩, rfl⟩
  have hf_add (δ : ℝ) (hδ : 0 < δ) : f (T₁ + T₂) δ ≤ f T₁ δ + f T₂ δ := by
    refine csSup_le (hf_ne (T₁ + T₂) hδ) ?_
    rintro _ ⟨_, ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
    have h1 : ‖y' (T₁ x)‖ ≤ f T₁ δ :=
      le_csSup (hf_bdd T₁ δ) ⟨y' (T₁ x), ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
    have h2 : ‖y' (T₂ x)‖ ≤ f T₂ δ :=
      le_csSup (hf_bdd T₂ δ) ⟨y' (T₂ x), ⟨x, y', hx, hy', hre, rfl⟩, rfl⟩
    calc ‖y' ((T₁ + T₂) x)‖ = ‖y' (T₁ x) + y' (T₂ x)‖ := by simp
      _ ≤ ‖y' (T₁ x)‖ + ‖y' (T₂ x)‖ := norm_add_le _ _
      _ ≤ f T₁ δ + f T₂ δ := add_le_add h1 h2
  have hle_sum : ∀ δ₁ ∈ Set.Ioi (0 : ℝ), ∀ δ₂ ∈ Set.Ioi (0 : ℝ),
      sInf (f (T₁ + T₂) '' Set.Ioi 0) ≤ f T₁ δ₁ + f T₂ δ₂ := by
    intro δ₁ hδ₁ δ₂ hδ₂
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hbdd_inf : BddBelow (f (T₁ + T₂) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩
             exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)⟩
    calc sInf (f (T₁ + T₂) '' Set.Ioi 0) ≤ f (T₁ + T₂) δ := csInf_le hbdd_inf ⟨δ, hδ, rfl⟩
      _ ≤ f T₁ δ + f T₂ δ := hf_add δ hδ
      _ ≤ f T₁ δ₁ + f T₂ δ₂ :=
          add_le_add (hf_mono T₁ hδ (min_le_left _ _)) (hf_mono T₂ hδ (min_le_right _ _))
  have h1 : ∀ δ₂ ∈ Set.Ioi (0 : ℝ),
      sInf (f (T₁ + T₂) '' Set.Ioi 0) - f T₂ δ₂ ≤ sInf (f T₁ '' Set.Ioi 0) := fun δ₂ hδ₂ ↦
    le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _)
      (by rintro _ ⟨δ₁, hδ₁, rfl⟩; linarith [hle_sum δ₁ hδ₁ δ₂ hδ₂])
  have h2 : sInf (f (T₁ + T₂) '' Set.Ioi 0) - sInf (f T₁ '' Set.Ioi 0) ≤
      sInf (f T₂ '' Set.Ioi 0) :=
    le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _)
      (by rintro _ ⟨δ₂, hδ₂, rfl⟩; linarith [h1 δ₂ hδ₂])
  change sInf (f (T₁ + T₂) '' Set.Ioi 0) ≤ sInf (f T₁ '' Set.Ioi 0) + sInf (f T₂ '' Set.Ioi 0)
  linarith

theorem relNumericalRadius_self {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalRadius G G = 1 := by
  refine le_antisymm ((relNumericalRadius_le_opNorm G G).trans_eq hG) ?_
  rw [relNumericalRadius_eq_sInf_sSup hG G]
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  have hbdd : BddAbove ((fun z : 𝕜 ↦ ‖z‖) '' relRangeApprox G G δ) :=
    ⟨‖G‖, by rintro _ ⟨_, ⟨x, y', hx, hy', -, rfl⟩, rfl⟩
             calc ‖y' (G x)‖ ≤ ‖y'‖ * ‖G x‖ := y'.le_opNorm _
               _ ≤ 1 * (‖G‖ * ‖x‖) := by rw [hy']; gcongr; exact G.le_opNorm x
               _ = ‖G‖ := by rw [hx, one_mul, mul_one]⟩
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨x, y', hx, hy', hre⟩ := exists_norm_eq_one_dual_re_apply_gt hG (lt_min hδ hη)
  have hreδ : 1 - δ < RCLike.re (y' (G x)) :=
    lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hre
  have hreη : 1 - η < RCLike.re (y' (G x)) :=
    lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hre
  have hsup := le_csSup hbdd ⟨y' (G x), ⟨x, y', hx, hy', hreδ, rfl⟩, rfl⟩
  linarith [hreη.trans_le (RCLike.re_le_norm (y' (G x)))]

/-- A norm-one operator `G : X →L[𝕜] Y` is a spear operator if for every `T : X →L[𝕜] Y`
there exists `ω ∈ unitCircle 𝕜` with `‖G + ω • T‖ = 1 + ‖T‖`. -/
def IsSpearOperator (G : X →L[𝕜] Y) : Prop :=
  ‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, ∃ ω ∈ unitCircle 𝕜, ‖G + ω • T‖ = 1 + ‖T‖

theorem isSpearOperator_def (G : X →L[𝕜] Y) :
    IsSpearOperator G =
      (‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, ∃ ω ∈ unitCircle 𝕜, ‖G + ω • T‖ = 1 + ‖T‖) := rfl

@[grind =]
theorem isSpearOperator_iff {G : X →L[𝕜] Y} :
    IsSpearOperator G ↔
      ‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, ∃ ω ∈ unitCircle 𝕜, ‖G + ω • T‖ = 1 + ‖T‖ := Iff.rfl

end RelativeNumericalRange

/-! ### Section 1 (continued): The $G$-(semi-)norm, indices, and relative spear operators -/

section GNormAndSpace

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private abbrev gSlice (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) : Set ℝ :=
  {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}

/-- The `G`-(semi-)norm `‖T‖_G = inf_{δ > 0} sup {‖T x‖ | ‖x‖ = 1, 1 - δ < ‖G x‖}`
of an operator `T : X →L[𝕜] Z` relative to `G : X →L[𝕜] Y`. -/
def gNorm (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : ℝ :=
  sInf ((fun δ : ℝ ↦
    sSup {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}) '' Set.Ioi (0 : ℝ))

theorem gNorm_def (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    gNorm G T = sInf ((fun δ : ℝ ↦
      sSup {‖T x‖ | (x : X) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}) '' Set.Ioi (0 : ℝ)) := rfl

private lemma gSlice_nonneg (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) :
    0 ≤ sSup (gSlice G T δ) := by
  rcases (gSlice G T δ).eq_empty_or_nonempty with h | hne
  · simp [h]
  · exact Real.sSup_nonneg (by rintro _ ⟨x, -, -, rfl⟩; exact norm_nonneg _)

private lemma gSlice_bddAbove (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) :
    BddAbove (gSlice G T δ) :=
  ⟨‖T‖, by rintro _ ⟨x, hx, -, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩

private lemma gSlice_le_opNorm (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) (δ : ℝ) :
    sSup (gSlice G T δ) ≤ ‖T‖ := by
  rcases (gSlice G T δ).eq_empty_or_nonempty with h | hne
  · simp [h]
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, -, rfl⟩
    exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])

private lemma gSlice_bddBelow (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    BddBelow ((fun δ : ℝ ↦ sSup (gSlice G T δ)) '' Set.Ioi (0 : ℝ)) :=
  ⟨0, by rintro _ ⟨δ, _, rfl⟩; exact gSlice_nonneg G T δ⟩

private lemma gSlice_mono (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) :
    sSup (gSlice G T δ₁) ≤ sSup (gSlice G T δ₂) := by
  rcases (gSlice G T δ₁).eq_empty_or_nonempty with h | hne
  · simp [h, gSlice_nonneg]
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, hGx, rfl⟩
    exact le_csSup (gSlice_bddAbove G T δ₂) ⟨x, hx, lt_of_le_of_lt (sub_le_sub_left hle _) hGx, rfl⟩

theorem gNorm_nonneg (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : 0 ≤ gNorm G T :=
  Real.sInf_nonneg (by rintro _ ⟨δ, _, rfl⟩; exact gSlice_nonneg G T δ)

theorem gNorm_le_opNorm (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : gNorm G T ≤ ‖T‖ :=
  (csInf_le (gSlice_bddBelow G T) ⟨1, zero_lt_one, rfl⟩).trans (gSlice_le_opNorm G T 1)

@[simp]
theorem gNorm_zero (G : X →L[𝕜] Y) : gNorm G (0 : X →L[𝕜] Z) = 0 :=
  le_antisymm (by simpa using gNorm_le_opNorm G (0 : X →L[𝕜] Z)) (gNorm_nonneg G 0)

theorem gNorm_smul_field {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Z]
    [SMulCommClass 𝕜 𝕜' Z] (G : X →L[𝕜] Y) (c : 𝕜') (T : X →L[𝕜] Z) :
    gNorm G (c • T) = ‖c‖ * gNorm G T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hslice (δ : ℝ) : sSup (gSlice G (c • T) δ) = ‖c‖ * sSup (gSlice G T δ) := by
    have himg : gSlice G (c • T) δ = ‖c‖ • gSlice G T δ := by
      ext r
      simp only [gSlice, Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, smul_apply, norm_smul]
      exact ⟨by rintro ⟨x, hx, hGx, rfl⟩; exact ⟨‖T x‖, ⟨x, hx, hGx, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨x, hx, hGx, rfl⟩, rfl⟩; exact ⟨x, hx, hGx, rfl⟩⟩
    rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
  have himg_inf : ((fun δ : ℝ ↦ sSup (gSlice G (c • T) δ)) '' Set.Ioi 0) =
      ‖c‖ • ((fun δ : ℝ ↦ sSup (gSlice G T δ)) '' Set.Ioi 0) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨δ, hδ, rfl⟩; exact ⟨_, ⟨δ, hδ, rfl⟩, (hslice δ).symm⟩,
      by rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩; exact ⟨δ, hδ, hslice δ⟩⟩
  change sInf ((fun δ : ℝ ↦ sSup (gSlice G (c • T) δ)) '' Set.Ioi 0) =
    ‖c‖ * sInf ((fun δ : ℝ ↦ sSup (gSlice G T δ)) '' Set.Ioi 0)
  rw [himg_inf, Real.sInf_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

@[simp]
theorem gNorm_smul (G : X →L[𝕜] Y) (c : 𝕜) (T : X →L[𝕜] Z) :
    gNorm G (c • T) = ‖c‖ * gNorm G T :=
  gNorm_smul_field G c T

@[simp]
theorem gNorm_neg (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : gNorm G (-T) = gNorm G T := by
  simpa using gNorm_smul G (-1 : 𝕜) T

theorem gNorm_add_le (G : X →L[𝕜] Y) (T₁ T₂ : X →L[𝕜] Z) :
    gNorm G (T₁ + T₂) ≤ gNorm G T₁ + gNorm G T₂ := by
  have hf_add (δ : ℝ) :
      sSup (gSlice G (T₁ + T₂) δ) ≤ sSup (gSlice G T₁ δ) + sSup (gSlice G T₂ δ) := by
    rcases (gSlice G (T₁ + T₂) δ).eq_empty_or_nonempty with hemp | hne
    · simp only [hemp, Real.sSup_empty]
      exact add_nonneg (gSlice_nonneg G T₁ δ) (gSlice_nonneg G T₂ δ)
    · refine csSup_le hne ?_
      rintro _ ⟨x, hx, hGx, rfl⟩
      have h1 : ‖T₁ x‖ ≤ sSup (gSlice G T₁ δ) :=
        le_csSup (gSlice_bddAbove G T₁ δ) ⟨x, hx, hGx, rfl⟩
      have h2 : ‖T₂ x‖ ≤ sSup (gSlice G T₂ δ) :=
        le_csSup (gSlice_bddAbove G T₂ δ) ⟨x, hx, hGx, rfl⟩
      calc ‖(T₁ + T₂) x‖ = ‖T₁ x + T₂ x‖ := rfl
        _ ≤ ‖T₁ x‖ + ‖T₂ x‖ := norm_add_le _ _
        _ ≤ sSup (gSlice G T₁ δ) + sSup (gSlice G T₂ δ) := add_le_add h1 h2
  have hle_sum : ∀ δ₁ ∈ Set.Ioi (0 : ℝ), ∀ δ₂ ∈ Set.Ioi (0 : ℝ),
      gNorm G (T₁ + T₂) ≤ sSup (gSlice G T₁ δ₁) + sSup (gSlice G T₂ δ₂) := by
    intro δ₁ hδ₁ δ₂ hδ₂
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    calc gNorm G (T₁ + T₂) ≤ sSup (gSlice G (T₁ + T₂) δ) :=
          csInf_le (gSlice_bddBelow G (T₁ + T₂)) ⟨δ, hδ, rfl⟩
      _ ≤ sSup (gSlice G T₁ δ) + sSup (gSlice G T₂ δ) := hf_add δ
      _ ≤ sSup (gSlice G T₁ δ₁) + sSup (gSlice G T₂ δ₂) :=
          add_le_add (gSlice_mono G T₁ (min_le_left _ _)) (gSlice_mono G T₂ (min_le_right _ _))
  have h1 : ∀ δ₂ ∈ Set.Ioi (0 : ℝ), gNorm G (T₁ + T₂) - sSup (gSlice G T₂ δ₂) ≤ gNorm G T₁ :=
    fun δ₂ hδ₂ ↦ le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _)
      (by rintro _ ⟨δ₁, hδ₁, rfl⟩; linarith [hle_sum δ₁ hδ₁ δ₂ hδ₂])
  have h2 : gNorm G (T₁ + T₂) - gNorm G T₁ ≤ gNorm G T₂ :=
    le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _)
      (by rintro _ ⟨δ₂, hδ₂, rfl⟩; linarith [h1 δ₂ hδ₂])
  linarith

theorem gNorm_self {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) : gNorm G G = 1 := by
  refine le_antisymm ((gNorm_le_opNorm G G).trans_eq hG) ?_
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨x, hx, hGx⟩ := exists_norm_eq_one_norm_apply_gt hG (lt_min hδ hη)
  have hGxδ : 1 - δ < ‖G x‖ := lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hGx
  have hGxη : 1 - η < ‖G x‖ := lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hGx
  have hsup : ‖G x‖ ≤ sSup (gSlice G G δ) := le_csSup (gSlice_bddAbove G G δ) ⟨x, hx, hGxδ, rfl⟩
  linarith

/-- Fundamental inequality `ν_G(T) ≤ ‖T‖_G` comparing relative numerical radius and `G`-norm. -/
theorem relNumericalRadius_le_gNorm (G T : X →L[𝕜] Y) : relNumericalRadius G T ≤ gNorm G T := by
  rw [relNumericalRadius]
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  change _ ≤ sSup (gSlice G T δ)
  rcases (relNumericalRange G T).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact gSlice_nonneg G T δ
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hsub : relRangeApprox G T δ ⊆ Metric.closedBall (0 : 𝕜) (sSup (gSlice G T δ)) := by
      rintro w ⟨x, y', hx, hy', hre, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hGx : 1 - δ < ‖G x‖ := by
        calc 1 - δ < RCLike.re (y' (G x)) := hre
          _ ≤ ‖y' (G x)‖ := RCLike.re_le_norm _
          _ ≤ ‖y'‖ * ‖G x‖ := y'.le_opNorm _
          _ = ‖G x‖ := by rw [hy', one_mul]
      calc ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm _
        _ = ‖T x‖ := by rw [hy', one_mul]
        _ ≤ sSup (gSlice G T δ) := le_csSup (gSlice_bddAbove G T δ) ⟨x, hx, hGx, rfl⟩
    have hcl := closure_minimal hsub isClosed_closedBall (mem_relNumericalRange_iff.mp hz δ hδ)
    rwa [Metric.mem_closedBall, dist_zero_right] at hcl

/-- The bundled `Seminorm 𝕜 (X →L[𝕜] Z)` induced by `gNorm G`. -/
def gSeminorm (G : X →L[𝕜] Y) : Seminorm 𝕜 (X →L[𝕜] Z) :=
  Seminorm.of (gNorm G) (gNorm_add_le G) (gNorm_smul G)

@[simp, grind =]
theorem gSeminorm_apply (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) : gSeminorm G T = gNorm G T := rfl

omit [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] in
/-- Predicate expressing that `gNorm G` is a genuine norm (separating) on `X →L[𝕜] Z`. -/
def IsGNorm (Z' : Type*) [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z'] (G : X →L[𝕜] Y) : Prop :=
  ∀ T : X →L[𝕜] Z', gNorm G T = 0 → T = 0

omit [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] in
theorem isGNorm_def (Z' : Type*) [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z'] (G : X →L[𝕜] Y) :
    IsGNorm Z' G = (∀ T : X →L[𝕜] Z', gNorm G T = 0 → T = 0) := rfl

omit [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] in
@[grind =]
theorem isGNorm_iff (Z' : Type*) [NormedAddCommGroup Z'] [NormedSpace 𝕜 Z'] {G : X →L[𝕜] Y} :
    IsGNorm Z' G ↔ ∀ T : X →L[𝕜] Z', gNorm G T = 0 → T = 0 := Iff.rfl

end GNormAndSpace

/-- Type synonym for `X →L[𝕜] Z` equipped with the `G`-(semi-)norm `‖T‖_G`. -/
@[ext]
structure GNormSpace {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (G : X →L[𝕜] Y) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] where
  /-- Constructor wrapping a continuous linear map as an element of `GNormSpace G Z`. -/
  ofCLM ::
  /-- Underlying continuous linear map of an element of `GNormSpace G Z`. -/
  toCLM : X →L[𝕜] Z

namespace GNormSpace

section

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

@[simp] theorem toCLM_ofCLM {G : X →L[𝕜] Y} (T : X →L[𝕜] Z) :
    (ofCLM (G := G) T).toCLM = T := rfl
@[simp] theorem ofCLM_toCLM {G : X →L[𝕜] Y} (T : GNormSpace G Z) : ofCLM T.toCLM = T := rfl

theorem toCLM_injective {G : X →L[𝕜] Y} :
    Function.Injective (toCLM : GNormSpace G Z → (X →L[𝕜] Z)) := fun _ _ h ↦ GNormSpace.ext h

/-- Additive commutative group structure on `GNormSpace G Z`, inherited from `X →L[𝕜] Z`. -/
instance {G : X →L[𝕜] Y} : AddCommGroup (GNormSpace G Z) where
  add a b := ⟨a.toCLM + b.toCLM⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toCLM⟩
  sub a b := ⟨a.toCLM - b.toCLM⟩
  nsmul n a := ⟨n • a.toCLM⟩
  zsmul z a := ⟨z • a.toCLM⟩
  add_assoc _ _ _ := GNormSpace.ext (add_assoc _ _ _)
  zero_add _ := GNormSpace.ext (zero_add _)
  add_zero _ := GNormSpace.ext (add_zero _)
  nsmul_zero _ := GNormSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := GNormSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := GNormSpace.ext (zero_zsmul _)
  zsmul_succ' n a := GNormSpace.ext (by
    change ((n + 1 : ℤ) • a.toCLM) = (n : ℤ) • a.toCLM + a.toCLM
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := GNormSpace.ext (by
    change (Int.negSucc n • a.toCLM) = -(((n + 1 : ℕ) : ℤ) • a.toCLM)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel _ := GNormSpace.ext (neg_add_cancel _)
  add_comm _ _ := GNormSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := GNormSpace.ext (sub_eq_add_neg _ _)

@[simp] theorem toCLM_zero {G : X →L[𝕜] Y} : (0 : GNormSpace G Z).toCLM = 0 := rfl
@[simp] theorem toCLM_add {G : X →L[𝕜] Y} (a b : GNormSpace G Z) :
    (a + b).toCLM = a.toCLM + b.toCLM := rfl
@[simp] theorem toCLM_neg {G : X →L[𝕜] Y} (a : GNormSpace G Z) : (-a).toCLM = -a.toCLM := rfl
@[simp] theorem toCLM_sub {G : X →L[𝕜] Y} (a b : GNormSpace G Z) :
    (a - b).toCLM = a.toCLM - b.toCLM := rfl
@[simp] theorem ofCLM_zero {G : X →L[𝕜] Y} : ofCLM (G := G) (0 : X →L[𝕜] Z) = 0 := rfl
@[simp] theorem ofCLM_add {G : X →L[𝕜] Y} (T₁ T₂ : X →L[𝕜] Z) :
    ofCLM (G := G) (T₁ + T₂) = ofCLM T₁ + ofCLM T₂ := rfl
@[simp] theorem ofCLM_neg {G : X →L[𝕜] Y} (T : X →L[𝕜] Z) :
    ofCLM (G := G) (-T) = -ofCLM T := rfl
@[simp] theorem ofCLM_sub {G : X →L[𝕜] Y} (T₁ T₂ : X →L[𝕜] Z) :
    ofCLM (G := G) (T₁ - T₂) = ofCLM T₁ - ofCLM T₂ := rfl

/-- Seminorm function on `GNormSpace G Z` given by `‖a‖ = gNorm G a.toCLM`. -/
instance {G : X →L[𝕜] Y} : Norm (GNormSpace G Z) where norm a := gNorm G a.toCLM

theorem norm_def {G : X →L[𝕜] Y} (a : GNormSpace G Z) : ‖a‖ = gNorm G a.toCLM := rfl
@[simp] theorem norm_ofCLM {G : X →L[𝕜] Y} (T : X →L[𝕜] Z) : ‖ofCLM (G := G) T‖ = gNorm G T := rfl

/-- Seminormed additive commutative group structure on `GNormSpace G Z` induced by `gNorm G`. -/
instance {G : X →L[𝕜] Y} : SeminormedAddCommGroup (GNormSpace G Z) where
  dist a b := gNorm G (a.toCLM - b.toCLM)
  dist_self a := by simp
  dist_comm a b := by rw [← neg_sub, gNorm_neg]
  dist_triangle a b c := by
    calc gNorm G (a.toCLM - c.toCLM) = gNorm G ((a.toCLM - b.toCLM) + (b.toCLM - c.toCLM)) := by
          congr 1; abel
      _ ≤ gNorm G (a.toCLM - b.toCLM) + gNorm G (b.toCLM - c.toCLM) := gNorm_add_le _ _ _
  dist_eq a b := by
    change gNorm G (a.toCLM - b.toCLM) = gNorm G ((-a).toCLM + b.toCLM)
    rw [toCLM_neg, ← neg_sub, gNorm_neg, sub_eq_add_neg, add_comm]

/-- Module structure on `GNormSpace G Z` over any normed field `𝕜'` acting on `Z` and
commuting with `𝕜`. -/
instance instModuleField {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Z]
    [SMulCommClass 𝕜 𝕜' Z] {G : X →L[𝕜] Y} : Module 𝕜' (GNormSpace G Z) where
  smul c a := ⟨c • a.toCLM⟩
  one_smul _ := GNormSpace.ext (one_smul _ _)
  mul_smul _ _ _ := GNormSpace.ext (mul_smul _ _ _)
  smul_zero _ := GNormSpace.ext (smul_zero _)
  smul_add _ _ _ := GNormSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := GNormSpace.ext (add_smul _ _ _)
  zero_smul _ := GNormSpace.ext (zero_smul _ _)

@[simp] theorem toCLM_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Z]
    [SMulCommClass 𝕜 𝕜' Z] {G : X →L[𝕜] Y} (c : 𝕜') (a : GNormSpace G Z) :
    (c • a).toCLM = c • a.toCLM := rfl
@[simp] theorem ofCLM_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Z]
    [SMulCommClass 𝕜 𝕜' Z] {G : X →L[𝕜] Y} (c : 𝕜') (T : X →L[𝕜] Z) :
    ofCLM (G := G) (c • T) = c • ofCLM T := rfl

/-- Scalar tower compatibility on `GNormSpace G Z` inherited from `Z`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [SMul 𝕜₁ 𝕜₂] [NormedSpace 𝕜₁ Z] [NormedSpace 𝕜₂ Z]
    [SMulCommClass 𝕜 𝕜₁ Z] [SMulCommClass 𝕜 𝕜₂ Z] [IsScalarTower 𝕜₁ 𝕜₂ Z]
    {G : X →L[𝕜] Y} : IsScalarTower 𝕜₁ 𝕜₂ (GNormSpace G Z) where
  smul_assoc _ _ _ := GNormSpace.ext (smul_assoc _ _ _)

/-- Normed space structure on `GNormSpace G Z` over any normed field `𝕜'` acting on `Z` and
commuting with `𝕜`. -/
instance instNormedSpace {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Z]
    [SMulCommClass 𝕜 𝕜' Z] {G : X →L[𝕜] Y} : NormedSpace 𝕜' (GNormSpace G Z) where
  norm_smul_le c a := (gNorm_smul_field G c a.toCLM).le

/-- When `IsGNorm Z G` holds, `GNormSpace G Z` is a genuine `NormedAddCommGroup`. -/
abbrev normedAddCommGroup {G : X →L[𝕜] Y} (hN : IsGNorm Z G) :
    NormedAddCommGroup (GNormSpace G Z) :=
  NormedAddCommGroup.ofSeparation fun a ha ↦ GNormSpace.ext (hN a.toCLM ha)

end

section

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Canonical `𝕜`-linear equivalence `GNormSpace G Z ≃ₗ[𝕜] (X →L[𝕜] Z)`. -/
def equivCLM (G : X →L[𝕜] Y) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    GNormSpace G Z ≃ₗ[𝕜] (X →L[𝕜] Z) where
  toFun := toCLM
  invFun := ofCLM
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contractive continuous linear map `(X →L[𝕜] Z) →L[𝕜] GNormSpace G Z`. -/
def ofCLMContinuous (G : X →L[𝕜] Y) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    (X →L[𝕜] Z) →L[𝕜] GNormSpace G Z where
  toLinearMap := (equivCLM G Z).symm.toLinearMap
  cont := AddMonoidHomClass.continuous_of_bound (equivCLM G Z).symm.toLinearMap 1 fun T ↦ by
    simpa [equivCLM] using gNorm_le_opNorm G T

@[simp] theorem ofCLMContinuous_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (G : X →L[𝕜] Y) (T : X →L[𝕜] Z) :
    ofCLMContinuous G Z T = ofCLM T := rfl

theorem norm_ofCLMContinuous_le (G : X →L[𝕜] Y) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] : ‖ofCLMContinuous G Z‖ ≤ 1 :=
  (ofCLMContinuous G Z).opNorm_le_bound zero_le_one fun T ↦ by simpa using gNorm_le_opNorm G T

/-- The canonical contractive embedding
`StrongDual 𝕜 (GNormSpace G Z) →L[𝕜] StrongDual 𝕜 (X →L[𝕜] Z)`. -/
def dualToStrongDual (G : X →L[𝕜] Y) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    StrongDual 𝕜 (GNormSpace G Z) →L[𝕜] StrongDual 𝕜 (X →L[𝕜] Z) :=
  (ofCLMContinuous G Z).precomp 𝕜

@[simp] theorem dualToStrongDual_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {G : X →L[𝕜] Y} (φ : StrongDual 𝕜 (GNormSpace G Z)) (T : X →L[𝕜] Z) :
    dualToStrongDual G Z φ T = φ (ofCLM T) := rfl

theorem dualToStrongDual_injective (G : X →L[𝕜] Y) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] : Function.Injective (dualToStrongDual G Z) := by
  intro φ₁ φ₂ h; ext a; exact congr_arg (fun f : StrongDual 𝕜 (X →L[𝕜] Z) ↦ f a.toCLM) h

theorem norm_dualToStrongDual_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {G : X →L[𝕜] Y} (φ : StrongDual 𝕜 (GNormSpace G Z)) :
    ‖dualToStrongDual G Z φ‖ ≤ ‖φ‖ :=
  (dualToStrongDual G Z φ).opNorm_le_bound (norm_nonneg φ) fun T ↦ by
    calc ‖φ (ofCLM T)‖ ≤ ‖φ‖ * ‖ofCLM (G := G) T‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * ‖T‖ := by
          rw [norm_ofCLM]; exact mul_le_mul_of_nonneg_left (gNorm_le_opNorm G T) (norm_nonneg φ)

theorem mem_image_closedBall_dualToStrongDual_iff {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {G : X →L[𝕜] Y}
    (ψ : StrongDual 𝕜 (X →L[𝕜] Z)) :
    (∃ φ ∈ Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Z)) 1,
        dualToStrongDual G Z φ = ψ) ↔ ∀ T : X →L[𝕜] Z, ‖ψ T‖ ≤ gNorm G T := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩ T
    rw [Metric.mem_closedBall, dist_zero_right] at hφ
    calc ‖φ (ofCLM T)‖ ≤ ‖φ‖ * ‖ofCLM (G := G) T‖ := φ.le_opNorm _
      _ ≤ 1 * gNorm G T := by
          rw [norm_ofCLM]; exact mul_le_mul_of_nonneg_right hφ (gNorm_nonneg G T)
      _ = gNorm G T := one_mul _
  · intro hψ
    let φlin : GNormSpace G Z →ₗ[𝕜] 𝕜 :=
      { toFun := fun a ↦ ψ a.toCLM, map_add' := fun a b ↦ ψ.map_add a.toCLM b.toCLM,
        map_smul' := fun c a ↦ by simp }
    refine ⟨φlin.mkContinuous 1 fun a ↦ by simpa [φlin, norm_def] using hψ a.toCLM, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact φlin.mkContinuous_norm_le zero_le_one _
    · ext T; rfl

/-- Under `dualToStrongDual G Z`, the closed unit ball of `StrongDual 𝕜 (GNormSpace G Z)`
maps onto the polar of the `gNorm G` closed unit ball `{T | ‖T‖_G ≤ 1}`. -/
theorem image_closedBall_dualToStrongDual_eq_polar (G : X →L[𝕜] Y) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    dualToStrongDual G Z '' Metric.closedBall (0 : StrongDual 𝕜 (GNormSpace G Z)) 1 =
      StrongDual.polar 𝕜 {T : X →L[𝕜] Z | gNorm G T ≤ 1} := by
  ext ψ
  rw [Set.mem_image, mem_image_closedBall_dualToStrongDual_iff, StrongDual.mem_polar_iff]
  refine ⟨fun h T hT ↦ (h T).trans hT, fun h T ↦ ?_⟩
  by_cases hT : gNorm G T = 0
  · by_contra! hpos
    have hn (n : ℕ) : (n : ℝ) * ‖ψ T‖ ≤ 1 := by
      have hmem : ((n : 𝕜) • T) ∈ {S : X →L[𝕜] Z | gNorm G S ≤ 1} := by simp [gNorm_smul, hT]
      simpa [map_smul, norm_smul] using h ((n : 𝕜) • T) hmem
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / ‖ψ T‖)
    have hpos0 : 0 < ‖ψ T‖ := hT ▸ hpos
    linarith [hn n, (div_lt_iff₀ hpos0).mp hn']
  · have hpos : 0 < gNorm G T := lt_of_le_of_ne (gNorm_nonneg G T) (Ne.symm hT)
    have hmem : ((gNorm G T : 𝕜)⁻¹ • T) ∈ {S : X →L[𝕜] Z | gNorm G S ≤ 1} := by
      simp [gNorm_smul, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have h1 := h _ hmem
    simp only [map_smul, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos] at h1
    rwa [inv_mul_le_iff₀ hpos, mul_one] at h1

end

end GNormSpace

section GNormIndices

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The relative numerical index `n_G(X, Y) = inf {ν_G(T) | ‖T‖ = 1}`. -/
def relNumericalIndex (G : X →L[𝕜] Y) : ℝ :=
  sInf ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T : X →L[𝕜] Y | ‖T‖ = 1})

theorem relNumericalIndex_def (G : X →L[𝕜] Y) :
    relNumericalIndex G =
      sInf ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T : X →L[𝕜] Y | ‖T‖ = 1}) := rfl

/-- The first relative numerical index `n_G^(1)(X, Y) = inf {‖T‖_G | ‖T‖ = 1}`. -/
def relNumericalIndexOne (G : X →L[𝕜] Y) : ℝ :=
  sInf ((fun T : X →L[𝕜] Y ↦ gNorm G T) '' {T : X →L[𝕜] Y | ‖T‖ = 1})

theorem relNumericalIndexOne_def (G : X →L[𝕜] Y) :
    relNumericalIndexOne G =
      sInf ((fun T : X →L[𝕜] Y ↦ gNorm G T) '' {T : X →L[𝕜] Y | ‖T‖ = 1}) := rfl

/-- The second relative numerical index `n_G^(2)(X, Y) = inf {ν_G(T) | ‖T‖_G = 1}`. -/
def relNumericalIndexTwo (G : X →L[𝕜] Y) : ℝ :=
  sInf ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T : X →L[𝕜] Y | gNorm G T = 1})

theorem relNumericalIndexTwo_def (G : X →L[𝕜] Y) :
    relNumericalIndexTwo G =
      sInf ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T : X →L[𝕜] Y | gNorm G T = 1}) :=
  rfl

theorem relNumericalIndex_nonneg (G : X →L[𝕜] Y) : 0 ≤ relNumericalIndex G :=
  Real.sInf_nonneg (by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T)

theorem relNumericalIndexOne_nonneg (G : X →L[𝕜] Y) : 0 ≤ relNumericalIndexOne G :=
  Real.sInf_nonneg (by rintro _ ⟨T, _, rfl⟩; exact gNorm_nonneg G T)

theorem relNumericalIndexTwo_nonneg (G : X →L[𝕜] Y) : 0 ≤ relNumericalIndexTwo G :=
  Real.sInf_nonneg (by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T)

/-- When `‖G‖ = 1`, `relNumericalIndex G` is the largest nonnegative constant `k` satisfying
`k * ‖T‖ ≤ ν_G(T)` for all `T : X →L[𝕜] Y`. -/
theorem isGreatest_relNumericalIndex {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsGreatest {k : ℝ | 0 ≤ k ∧ ∀ T : X →L[𝕜] Y, k * ‖T‖ ≤ relNumericalRadius G T}
      (relNumericalIndex G) := by
  have hne : ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | ‖T‖ = 1}).Nonempty :=
    ⟨relNumericalRadius G G, G, hG, rfl⟩
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | ‖T‖ = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T⟩
  refine ⟨⟨relNumericalIndex_nonneg G, fun T ↦ ?_⟩, fun k hk ↦ le_csInf hne ?_⟩
  · by_cases hT : T = 0
    · simp [hT]
    · have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
      have hS : ‖(‖T‖ : 𝕜)⁻¹ • T‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hTpos.ne']
      have hle : relNumericalIndex G ≤ relNumericalRadius G ((‖T‖ : 𝕜)⁻¹ • T) :=
        csInf_le hbdd ⟨_, hS, rfl⟩
      rw [relNumericalRadius_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hTpos,
        le_inv_mul_iff₀ hTpos, mul_comm] at hle
      exact hle
  · rintro _ ⟨T, (hT : ‖T‖ = 1), rfl⟩
    simpa [hT] using hk.2 T

/-- When `‖G‖ = 1`, `relNumericalIndexOne G` is the largest nonnegative constant `k` satisfying
`k * ‖T‖ ≤ ‖T‖_G` for all `T : X →L[𝕜] Y`. -/
theorem isGreatest_relNumericalIndexOne {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsGreatest {k : ℝ | 0 ≤ k ∧ ∀ T : X →L[𝕜] Y, k * ‖T‖ ≤ gNorm G T}
      (relNumericalIndexOne G) := by
  have hne : ((fun T : X →L[𝕜] Y ↦ gNorm G T) '' {T | ‖T‖ = 1}).Nonempty := ⟨gNorm G G, G, hG, rfl⟩
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ gNorm G T) '' {T | ‖T‖ = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact gNorm_nonneg G T⟩
  refine ⟨⟨relNumericalIndexOne_nonneg G, fun T ↦ ?_⟩, fun k hk ↦ le_csInf hne ?_⟩
  · by_cases hT : T = 0
    · simp [hT]
    · have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
      have hS : ‖(‖T‖ : 𝕜)⁻¹ • T‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hTpos.ne']
      have hle : relNumericalIndexOne G ≤ gNorm G ((‖T‖ : 𝕜)⁻¹ • T) :=
        csInf_le hbdd ⟨_, hS, rfl⟩
      rw [gNorm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hTpos,
        le_inv_mul_iff₀ hTpos, mul_comm] at hle
      exact hle
  · rintro _ ⟨T, (hT : ‖T‖ = 1), rfl⟩
    simpa [hT] using hk.2 T

/-- When `‖G‖ = 1`, `relNumericalIndexTwo G` is the largest nonnegative constant `k` satisfying
`k * ‖T‖_G ≤ ν_G(T)` for all `T : X →L[𝕜] Y`. -/
theorem isGreatest_relNumericalIndexTwo {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsGreatest {k : ℝ | 0 ≤ k ∧ ∀ T : X →L[𝕜] Y, k * gNorm G T ≤ relNumericalRadius G T}
      (relNumericalIndexTwo G) := by
  have hne : ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | gNorm G T = 1}).Nonempty :=
    ⟨relNumericalRadius G G, G, gNorm_self hG, rfl⟩
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | gNorm G T = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T⟩
  refine ⟨⟨relNumericalIndexTwo_nonneg G, fun T ↦ ?_⟩, fun k hk ↦ le_csInf hne ?_⟩
  · by_cases hT : gNorm G T = 0
    · simp [hT, relNumericalRadius_nonneg]
    · have hTpos : 0 < gNorm G T := lt_of_le_of_ne (gNorm_nonneg G T) (Ne.symm hT)
      have hS : gNorm G ((gNorm G T : 𝕜)⁻¹ • T) = 1 := by
        simp [gNorm_smul, abs_of_pos hTpos, inv_mul_cancel₀ hTpos.ne']
      have hle : relNumericalIndexTwo G ≤ relNumericalRadius G ((gNorm G T : 𝕜)⁻¹ • T) :=
        csInf_le hbdd ⟨_, hS, rfl⟩
      rw [relNumericalRadius_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hTpos,
        le_inv_mul_iff₀ hTpos, mul_comm] at hle
      exact hle
  · rintro _ ⟨T, (hT : gNorm G T = 1), rfl⟩
    simpa [hT] using hk.2 T

theorem relNumericalIndex_le_one {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) : relNumericalIndex G ≤ 1 := by
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | ‖T‖ = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T⟩
  exact (csInf_le hbdd ⟨G, hG, rfl⟩).trans_eq (relNumericalRadius_self hG)

theorem relNumericalIndexOne_le_one {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalIndexOne G ≤ 1 := by
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ gNorm G T) '' {T | ‖T‖ = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact gNorm_nonneg G T⟩
  exact (csInf_le hbdd ⟨G, hG, rfl⟩).trans_eq (gNorm_self hG)

theorem relNumericalIndexTwo_le_one {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalIndexTwo G ≤ 1 := by
  have hbdd : BddBelow ((fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | gNorm G T = 1}) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact relNumericalRadius_nonneg G T⟩
  exact (csInf_le hbdd ⟨G, gNorm_self hG, rfl⟩).trans_eq (relNumericalRadius_self hG)

/-- When `‖G‖ = 1`, the relative numerical index satisfies `n_G ≤ n_G^(1)`. -/
theorem relNumericalIndex_le_relNumericalIndexOne {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    relNumericalIndex G ≤ relNumericalIndexOne G := by
  refine le_csInf ⟨gNorm G G, G, hG, rfl⟩ ?_
  rintro _ ⟨T, (hT : ‖T‖ = 1), rfl⟩
  calc relNumericalIndex G = relNumericalIndex G * ‖T‖ := by rw [hT, mul_one]
    _ ≤ relNumericalRadius G T := (isGreatest_relNumericalIndex hG).1.2 T
    _ ≤ gNorm G T := relNumericalRadius_le_gNorm G T

/-- An operator `G : X →L[𝕜] Y` with `‖G‖ = 1` is a relative spear operator if
`ν_G(T) = ‖T‖_G` for every `T : X →L[𝕜] Y`. -/
def IsRelativeSpearOperator (G : X →L[𝕜] Y) : Prop :=
  ‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, relNumericalRadius G T = gNorm G T

theorem isRelativeSpearOperator_def (G : X →L[𝕜] Y) :
    IsRelativeSpearOperator G =
      (‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, relNumericalRadius G T = gNorm G T) := rfl

@[grind =]
theorem isRelativeSpearOperator_iff {G : X →L[𝕜] Y} :
    IsRelativeSpearOperator G ↔
      ‖G‖ = 1 ∧ ∀ T : X →L[𝕜] Y, relNumericalRadius G T = gNorm G T := Iff.rfl

/-- For `‖G‖ = 1`, `G` is a relative spear operator if and only if `n_G^(2) = 1`. -/
theorem isRelativeSpearOperator_iff_relNumericalIndexTwo_eq_one {G : X →L[𝕜] Y} (hG : ‖G‖ = 1) :
    IsRelativeSpearOperator G ↔ relNumericalIndexTwo G = 1 := by
  constructor
  · rintro ⟨-, h⟩
    have heq : (fun T : X →L[𝕜] Y ↦ relNumericalRadius G T) '' {T | gNorm G T = 1} = {1} := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, (hT : gNorm G T = 1), rfl⟩; rw [h T, hT]
      · rintro rfl; exact ⟨G, gNorm_self hG, (h G).trans (gNorm_self hG)⟩
    rw [relNumericalIndexTwo, heq, csInf_singleton]
  · intro h2
    refine ⟨hG, fun T ↦ le_antisymm (relNumericalRadius_le_gNorm G T) ?_⟩
    have hle := (isGreatest_relNumericalIndexTwo hG).1.2 T
    rwa [h2, one_mul] at hle

end GNormIndices

end Papers.arxiv_2603_20796
