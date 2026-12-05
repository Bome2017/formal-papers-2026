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

public import Papers.arxiv_2607_29004.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Global Error Bound Characterizations, Perturbation Stability, and Compactness Principles

This module formalizes, under standard Lean axioms, the global error bound characterizations,
stability and perturbation equivalences, and compact local-to-global error bound principles for
Yu Han, *"Global and local error bounds: characterizations via directional derivatives and tangent
cones"* (`arXiv:2607.29004`).

## Main declarations

- **Descent, global-slope, and stability predicates**:
  `HasUniformDescentOn`, `hasUniformDescentOn_def`, `hasUniformDescentOn_iff`,
  `HasStrictDescentOn`, `hasStrictDescentOn_def`, `hasStrictDescentOn_iff`,
  `HasStrengthenedDescentOn`, `hasStrengthenedDescentOn_def`, `hasStrengthenedDescentOn_iff`,
  `HasUniformGlobalSlopeBoundOn`, `hasUniformGlobalSlopeBoundOn_def`,
  `hasUniformGlobalSlopeBoundOn_iff`, `HasExtInfErrorBound`, `hasExtInfErrorBound_def`,
  `hasExtInfErrorBound_iff`, `HasPerturbedErrorBound`, `hasPerturbedErrorBound_def`,
  `hasPerturbedErrorBound_iff`, `HasAmbientDistErrorBound`, `hasAmbientDistErrorBound_def`,
  `hasAmbientDistErrorBound_iff`, `HasSublevelHausdorffStability`,
  `hasSublevelHausdorffStability_def`, `hasSublevelHausdorffStability_iff`,
  `HasSublevelInvErrorBound`, `hasSublevelInvErrorBound_def`, `hasSublevelInvErrorBound_iff`.
- **Five-way equivalence for global error bounds on closed subsets of Banach spaces**:
  `HasErrorBoundOn.hasUniformDescentOn`,
  `HasUniformDescentOn.hasErrorBoundOn`,
  `HasErrorBoundOn.hasStrengthenedDescentOn`,
  `HasStrengthenedDescentOn.hasStrictDescentOn`,
  `HasErrorBoundOn.hasUniformGlobalSlopeBoundOn`,
  `HasUniformGlobalSlopeBoundOn.hasStrictDescentOn`,
  `HasStrictDescentOn.hasErrorBoundOn`,
  `hasErrorBoundOn_iff_hasUniformDescentOn`,
  `hasErrorBoundOn_iff_hasStrictDescentOn`,
  `hasErrorBoundOn_iff_hasStrengthenedDescentOn`,
  `hasErrorBoundOn_iff_hasUniformGlobalSlopeBoundOn`,
  `hasErrorBoundOn_banach_tfae`.
- **Six stability and perturbation characterizations of global error bounds**:
  `HasErrorBoundOn.hasExtInfErrorBound`,
  `HasExtInfErrorBound.hasErrorBoundOn`,
  `hasErrorBoundOn_iff_hasExtInfErrorBound`,
  `HasPerturbedErrorBound.hasErrorBoundOn`,
  `HasAmbientDistErrorBound.hasErrorBoundOn`,
  `HasErrorBoundOn.hasSublevelHausdorffStability`,
  `HasErrorBoundOn.hasSublevelInvErrorBound`,
  `stability_implications_of_nonneg`,
  `HasErrorBoundOn.hasPerturbedErrorBound_of_lipschitz`,
  `HasErrorBoundOn.hasAmbientDistErrorBound_of_lipschitz`,
  `HasErrorBoundOn.perturbed_and_ambientDist_of_lipschitz`,
  `HasSublevelHausdorffStability.hasErrorBoundOn_of_isBounded`,
  `HasSublevelInvErrorBound.hasErrorBoundOn_of_isCompact`.
- **Global, uniform local, and pointwise local error bounds on compact sets**:
  `HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact`,
  `hasErrorBoundOn_iff_hasUniformLocalErrorBound_of_isCompact`,
  `hasErrorBoundOn_iff_forall_hasLocalErrorBoundAt_of_isCompact`,
  `hasUniformLocalErrorBound_iff_forall_hasLocalErrorBoundAt_of_isCompact`,
  `local_global_errorBound_compact_tfae`.

## Source correspondence

Read against `Global_and_local_error_bounds.tex`:

- Section 3 `\label{TTWCJK}` (lines 173–344): `HasUniformDescentOn`, `HasStrictDescentOn`,
  `HasStrengthenedDescentOn`, `HasUniformGlobalSlopeBoundOn`,
  `HasErrorBoundOn.hasUniformDescentOn`, `HasUniformDescentOn.hasErrorBoundOn`,
  `HasErrorBoundOn.hasStrengthenedDescentOn`, `HasStrengthenedDescentOn.hasStrictDescentOn`,
  `HasErrorBoundOn.hasUniformGlobalSlopeBoundOn`,
  `HasUniformGlobalSlopeBoundOn.hasStrictDescentOn`, `HasStrictDescentOn.hasErrorBoundOn`,
  `hasErrorBoundOn_iff_hasUniformDescentOn`, `hasErrorBoundOn_iff_hasStrictDescentOn`,
  `hasErrorBoundOn_iff_hasStrengthenedDescentOn`,
  `hasErrorBoundOn_iff_hasUniformGlobalSlopeBoundOn`, `hasErrorBoundOn_banach_tfae`.
- Section 3 `\label{XLWCJK}` (lines 348–625): `HasExtInfErrorBound`, `HasPerturbedErrorBound`,
  `HasAmbientDistErrorBound`, `HasSublevelHausdorffStability`, `HasSublevelInvErrorBound`,
  `HasErrorBoundOn.hasExtInfErrorBound`, `HasExtInfErrorBound.hasErrorBoundOn`,
  `hasErrorBoundOn_iff_hasExtInfErrorBound`, `HasPerturbedErrorBound.hasErrorBoundOn`,
  `HasAmbientDistErrorBound.hasErrorBoundOn`, `HasErrorBoundOn.hasSublevelHausdorffStability`,
  `HasErrorBoundOn.hasSublevelInvErrorBound`, `stability_implications_of_nonneg`,
  `HasErrorBoundOn.hasPerturbedErrorBound_of_lipschitz`,
  `HasErrorBoundOn.hasAmbientDistErrorBound_of_lipschitz`,
  `HasErrorBoundOn.perturbed_and_ambientDist_of_lipschitz`,
  `HasSublevelHausdorffStability.hasErrorBoundOn_of_isBounded`,
  `HasSublevelInvErrorBound.hasErrorBoundOn_of_isCompact`.
- Section 3 `\label{thm:localglobal}` (lines 677–740):
  `HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact`,
  `hasErrorBoundOn_iff_hasUniformLocalErrorBound_of_isCompact`,
  `hasErrorBoundOn_iff_forall_hasLocalErrorBoundAt_of_isCompact`,
  `hasUniformLocalErrorBound_iff_forall_hasLocalErrorBoundAt_of_isCompact`,
  `local_global_errorBound_compact_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_29004

/-! ### Descent, global-slope, and stability predicates -/

section Predicates

section NormedPredicates

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Uniform geometric descent condition on `A : Set X`: there exist `α > 0` and `β ∈ (0, 1)` such
that for every `x ∈ A`, there exists `y ∈ A` satisfying `‖x - y‖ ≤ α * θ x` and
`θ y ≤ β * θ x`. -/
def HasUniformDescentOn (θ : X → EReal) (A : Set X) : Prop :=
  ∃ α > (0 : ℝ), ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A, ∃ y ∈ A,
    (‖x - y‖ : EReal) ≤ (α : EReal) * θ x ∧ θ y ≤ (β : EReal) * θ x

/-- Definitional equality for `HasUniformDescentOn`. -/
theorem hasUniformDescentOn_def (θ : X → EReal) (A : Set X) :
    HasUniformDescentOn θ A =
      (∃ α > (0 : ℝ), ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A, ∃ y ∈ A,
        (‖x - y‖ : EReal) ≤ (α : EReal) * θ x ∧ θ y ≤ (β : EReal) * θ x) :=
  rfl

/-- Logical characterization of `HasUniformDescentOn`. -/
@[simp, grind =]
theorem hasUniformDescentOn_iff {θ : X → EReal} {A : Set X} :
    HasUniformDescentOn θ A ↔
      ∃ α > (0 : ℝ), ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A, ∃ y ∈ A,
        (‖x - y‖ : EReal) ≤ (α : EReal) * θ x ∧ θ y ≤ (β : EReal) * θ x :=
  Iff.rfl

/-- Strict linear descent condition on `A \ zeroSet θ A`: there exists `c > 0` such that for every
`x ∈ A \ zeroSet θ A`, there exists `y ∈ A` with `y ≠ x` and `θ y ≤ θ x - c * ‖x - y‖`. -/
def HasStrictDescentOn (θ : X → EReal) (A : Set X) : Prop :=
  ∃ c > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
    y ≠ x ∧ θ y ≤ θ x - ((c * ‖x - y‖ : ℝ) : EReal)

/-- Definitional equality for `HasStrictDescentOn`. -/
theorem hasStrictDescentOn_def (θ : X → EReal) (A : Set X) :
    HasStrictDescentOn θ A =
      (∃ c > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
        y ≠ x ∧ θ y ≤ θ x - ((c * ‖x - y‖ : ℝ) : EReal)) :=
  rfl

/-- Logical characterization of `HasStrictDescentOn`. -/
@[simp, grind =]
theorem hasStrictDescentOn_iff {θ : X → EReal} {A : Set X} :
    HasStrictDescentOn θ A ↔
      ∃ c > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
        y ≠ x ∧ θ y ≤ θ x - ((c * ‖x - y‖ : ℝ) : EReal) :=
  Iff.rfl

/-- Strengthened descent condition on `A \ zeroSet θ A`: there exists `η > 0` such that for every
`x ∈ A \ zeroSet θ A`, there exists `y ∈ A` satisfying both `θ y ≤ θ x - η * ‖x - y‖` and
`θ y ≤ θ x - η * (Metric.infEDist x (zeroSet θ A)).toEReal`. -/
def HasStrengthenedDescentOn (θ : X → EReal) (A : Set X) : Prop :=
  ∃ η > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
    θ y ≤ θ x - ((η * ‖x - y‖ : ℝ) : EReal) ∧
      θ y ≤ θ x - (η : EReal) * (Metric.infEDist x (zeroSet θ A)).toEReal

/-- Definitional equality for `HasStrengthenedDescentOn`. -/
theorem hasStrengthenedDescentOn_def (θ : X → EReal) (A : Set X) :
    HasStrengthenedDescentOn θ A =
      (∃ η > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
        θ y ≤ θ x - ((η * ‖x - y‖ : ℝ) : EReal) ∧
          θ y ≤ θ x - (η : EReal) * (Metric.infEDist x (zeroSet θ A)).toEReal) :=
  rfl

/-- Logical characterization of `HasStrengthenedDescentOn`. -/
@[simp, grind =]
theorem hasStrengthenedDescentOn_iff {θ : X → EReal} {A : Set X} :
    HasStrengthenedDescentOn θ A ↔
      ∃ η > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ∃ y ∈ A,
        θ y ≤ θ x - ((η * ‖x - y‖ : ℝ) : EReal) ∧
          θ y ≤ θ x - (η : EReal) * (Metric.infEDist x (zeroSet θ A)).toEReal :=
  Iff.rfl

/-- Uniform positive lower bound on the global descending slope `globalSlope θ A` over
`A \ zeroSet θ A`: there exists `γ > 0` such that `ENNReal.ofReal γ ≤ globalSlope θ A x` for every
`x ∈ A \ zeroSet θ A`. -/
def HasUniformGlobalSlopeBoundOn (θ : X → EReal) (A : Set X) : Prop :=
  ∃ γ > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ENNReal.ofReal γ ≤ globalSlope θ A x

/-- Definitional equality for `HasUniformGlobalSlopeBoundOn`. -/
theorem hasUniformGlobalSlopeBoundOn_def (θ : X → EReal) (A : Set X) :
    HasUniformGlobalSlopeBoundOn θ A =
      (∃ γ > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ENNReal.ofReal γ ≤ globalSlope θ A x) :=
  rfl

/-- Logical characterization of `HasUniformGlobalSlopeBoundOn`. -/
@[simp, grind =]
theorem hasUniformGlobalSlopeBoundOn_iff {θ : X → EReal} {A : Set X} :
    HasUniformGlobalSlopeBoundOn θ A ↔
      ∃ γ > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ENNReal.ofReal γ ≤ globalSlope θ A x :=
  Iff.rfl

/-- Extended-domain infimal error bound via `extInfFun θ A`: there exists `κ > 0` such that
`(Metric.infEDist x (zeroSet θ A)).toEReal ≤ κ * extInfFun θ A x` for every `x : X`. -/
def HasExtInfErrorBound (θ : X → EReal) (A : Set X) : Prop :=
  ∃ κ > (0 : ℝ), ∀ x : X,
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * extInfFun θ A x

/-- Definitional equality for `HasExtInfErrorBound`. -/
theorem hasExtInfErrorBound_def (θ : X → EReal) (A : Set X) :
    HasExtInfErrorBound θ A =
      (∃ κ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * extInfFun θ A x) :=
  rfl

/-- Logical characterization of `HasExtInfErrorBound`. -/
@[simp, grind =]
theorem hasExtInfErrorBound_iff {θ : X → EReal} {A : Set X} :
    HasExtInfErrorBound θ A ↔
      ∃ κ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * extInfFun θ A x :=
  Iff.rfl

/-- Perturbation-stability error bound under displacements `e : X`: there exists `κ > 0` such that
`(Metric.infEDist (x + e) (zeroSet θ A)).toEReal ≤ κ * (θ x + ‖e‖)` for all `x ∈ A` and `e : X`. -/
def HasPerturbedErrorBound (θ : X → EReal) (A : Set X) : Prop :=
  ∃ κ > (0 : ℝ), ∀ x ∈ A, ∀ e : X,
    (Metric.infEDist (x + e) (zeroSet θ A)).toEReal ≤ (κ : EReal) * (θ x + (‖e‖ : EReal))

/-- Definitional equality for `HasPerturbedErrorBound`. -/
theorem hasPerturbedErrorBound_def (θ : X → EReal) (A : Set X) :
    HasPerturbedErrorBound θ A =
      (∃ κ > (0 : ℝ), ∀ x ∈ A, ∀ e : X,
        (Metric.infEDist (x + e) (zeroSet θ A)).toEReal ≤ (κ : EReal) * (θ x + (‖e‖ : EReal))) :=
  rfl

/-- Logical characterization of `HasPerturbedErrorBound`. -/
@[simp, grind =]
theorem hasPerturbedErrorBound_iff {θ : X → EReal} {A : Set X} :
    HasPerturbedErrorBound θ A ↔
      ∃ κ > (0 : ℝ), ∀ x ∈ A, ∀ e : X,
        (Metric.infEDist (x + e) (zeroSet θ A)).toEReal ≤ (κ : EReal) * (θ x + (‖e‖ : EReal)) :=
  Iff.rfl

end NormedPredicates

section MetricPredicates

variable {X : Type*} [PseudoMetricSpace X]

/-- Ambient-space global error bound penalized by the distance to `A`: there exists `γ > 0` such
that `(Metric.infEDist x (zeroSet θ A)).toEReal ≤ γ * (posPartEReal θ x + d(x, A))` for every
`x : X`. -/
def HasAmbientDistErrorBound (θ : X → EReal) (A : Set X) : Prop :=
  ∃ γ > (0 : ℝ), ∀ x : X,
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤
      (γ : EReal) * (posPartEReal θ x + (Metric.infEDist x A).toEReal)

/-- Definitional equality for `HasAmbientDistErrorBound`. -/
theorem hasAmbientDistErrorBound_def (θ : X → EReal) (A : Set X) :
    HasAmbientDistErrorBound θ A =
      (∃ γ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤
          (γ : EReal) * (posPartEReal θ x + (Metric.infEDist x A).toEReal)) :=
  rfl

/-- Logical characterization of `HasAmbientDistErrorBound`. -/
@[simp, grind =]
theorem hasAmbientDistErrorBound_iff {θ : X → EReal} {A : Set X} :
    HasAmbientDistErrorBound θ A ↔
      ∃ γ > (0 : ℝ), ∀ x : X,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤
          (γ : EReal) * (posPartEReal θ x + (Metric.infEDist x A).toEReal) :=
  Iff.rfl

/-- Lipschitz Hausdorff stability of sublevel sets near `0`: there exist `t₀ > 0` and `β > 0` such
that `(Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal ≤ β * t` for all
`t ∈ [0, t₀]`. -/
def HasSublevelHausdorffStability (θ : X → EReal) (A : Set X) : Prop :=
  ∃ t₀ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) t₀,
    (Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal ≤ ((β * t : ℝ) : EReal)

/-- Definitional equality for `HasSublevelHausdorffStability`. -/
theorem hasSublevelHausdorffStability_def (θ : X → EReal) (A : Set X) :
    HasSublevelHausdorffStability θ A =
      (∃ t₀ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) t₀,
        (Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal ≤
          ((β * t : ℝ) : EReal)) :=
  rfl

/-- Logical characterization of `HasSublevelHausdorffStability`. -/
@[simp, grind =]
theorem hasSublevelHausdorffStability_iff {θ : X → EReal} {A : Set X} :
    HasSublevelHausdorffStability θ A ↔
      ∃ t₀ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) t₀,
        (Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal ≤
          ((β * t : ℝ) : EReal) :=
  Iff.rfl

/-- Inverse-sublevel-set error bound on an open neighborhood of `zeroSet θ A`: there exist `κ > 0`
and an open set `U ⊇ zeroSet θ A` such that
`(Metric.infEDist x (sublevelSet θ A 0)).toEReal ≤ κ * (Metric.infEDist 0 (sublevelInv θ A x))`
for all `x ∈ U ∩ A`. -/
def HasSublevelInvErrorBound (θ : X → EReal) (A : Set X) : Prop :=
  ∃ κ > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ zeroSet θ A ⊆ U ∧ ∀ x ∈ U ∩ A,
    (Metric.infEDist x (sublevelSet θ A 0)).toEReal ≤
      (κ : EReal) * (Metric.infEDist (0 : ℝ) (sublevelInv θ A x)).toEReal

/-- Definitional equality for `HasSublevelInvErrorBound`. -/
theorem hasSublevelInvErrorBound_def (θ : X → EReal) (A : Set X) :
    HasSublevelInvErrorBound θ A =
      (∃ κ > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ zeroSet θ A ⊆ U ∧ ∀ x ∈ U ∩ A,
        (Metric.infEDist x (sublevelSet θ A 0)).toEReal ≤
          (κ : EReal) * (Metric.infEDist (0 : ℝ) (sublevelInv θ A x)).toEReal) :=
  rfl

/-- Logical characterization of `HasSublevelInvErrorBound`. -/
@[simp, grind =]
theorem hasSublevelInvErrorBound_iff {θ : X → EReal} {A : Set X} :
    HasSublevelInvErrorBound θ A ↔
      ∃ κ > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ zeroSet θ A ⊆ U ∧ ∀ x ∈ U ∩ A,
        (Metric.infEDist x (sublevelSet θ A 0)).toEReal ≤
          (κ : EReal) * (Metric.infEDist (0 : ℝ) (sublevelInv θ A x)).toEReal :=
  Iff.rfl

end MetricPredicates

end Predicates

/-! ### Private auxiliary lemmas -/

section PrivateHelpers

/-- For a lower semicontinuous nonnegative extended-real function `θ` on a closed set `A`, the zero
set `zeroSet θ A` is closed. -/
private lemma isClosed_zeroSet {X : Type*} [TopologicalSpace X] {θ : X → EReal} {A : Set X}
    (hA_closed : IsClosed A) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (hθ_lsc : LowerSemicontinuousOn θ A) : IsClosed (zeroSet θ A) := by
  obtain ⟨V, hV_closed, hV_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hθ_lsc (0 : EReal)
  have hzero_eq : zeroSet θ A = A ∩ θ ⁻¹' Set.Iic 0 := by
    ext x
    simp only [mem_zeroSet_iff, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hxA, hx0⟩ ↦ ⟨hxA, hx0.le⟩,
      fun ⟨hxA, hx0⟩ ↦ ⟨hxA, le_antisymm hx0 (hθ_nonneg x hxA)⟩⟩
  rw [hzero_eq, hV_eq]
  exact hA_closed.inter hV_closed

/-- At any point `x ∈ A \ zeroSet θ A` of a nonnegative function `θ` on `A`, `θ x` is strictly
positive and avoids `⊥`. -/
private lemma pos_of_mem_diff_zeroSet {X : Type*} {θ : X → EReal} {A : Set X}
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) {x : X} (hx : x ∈ A \ zeroSet θ A) :
    0 < θ x := by
  rcases hx with ⟨hxA, hxS⟩
  rw [mem_zeroSet_iff, not_and] at hxS
  exact lt_of_le_of_ne (hθ_nonneg x hxA) (Ne.symm (hxS hxA))

/-- Real-diameter upper bound on `(Metric.infEDist x S₀).toEReal` when `A` is bounded, `x ∈ A`,
and `S₀ ⊆ A` is nonempty. -/
private lemma infEDist_toEReal_le_diam {X : Type*} [PseudoMetricSpace X]
    {A S₀ : Set X} (hA_bdd : Bornology.IsBounded A) (hsub : S₀ ⊆ A) (hS₀ : S₀.Nonempty)
    {x : X} (hxA : x ∈ A) :
    (Metric.infEDist x S₀).toEReal ≤ (Metric.diam A : EReal) := by
  rcases hS₀ with ⟨y₀, hy₀⟩
  have hdist : Metric.infDist x S₀ ≤ Metric.diam A :=
    (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.dist_le_diam_of_mem hA_bdd hxA (hsub hy₀))
  rw [(EReal.coe_ennreal_toReal (Metric.infEDist_ne_top ⟨y₀, hy₀⟩)).symm]
  exact EReal.coe_le_coe_iff.mpr hdist

/-- When `A` is bounded, `zeroSet θ A` is nonempty, `0 < m`, `m ≤ θ x`, and `Metric.diam A / m ≤ τ`
with `0 < τ`, the extended distance `(Metric.infEDist x (zeroSet θ A)).toEReal` is bounded by
`τ * θ x` (including `θ x = ⊤`). -/
private lemma infEDist_zeroSet_le_mul_of_ge_on_bounded {X : Type*} [PseudoMetricSpace X]
    {θ : X → EReal} {A : Set X} (hA_bdd : Bornology.IsBounded A) (hS₀ : (zeroSet θ A).Nonempty)
    {m τ : ℝ} (hm_pos : 0 < m) (hτ_pos : 0 < τ) (hτ_ge : Metric.diam A / m ≤ τ)
    {x : X} (hxA : x ∈ A) (hm_le : (m : EReal) ≤ θ x) :
    (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x := by
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_mul_top_of_pos hτ_pos]
    exact le_top
  · have hx_nonneg : 0 ≤ θ x := (EReal.coe_nonneg.mpr hm_pos.le).trans hm_le
    have hx_bot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx_nonneg
    set r : ℝ := (θ x).toReal
    have hr_coe : (r : EReal) = θ x := EReal.coe_toReal hx_top hx_bot
    have hm_le_r : m ≤ r := EReal.coe_le_coe_iff.mp (hr_coe ▸ hm_le)
    have hdiam_le : Metric.diam A ≤ τ * r := by
      calc
        Metric.diam A = (Metric.diam A / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (Metric.diam A / m) * r :=
          mul_le_mul_of_nonneg_left hm_le_r (div_nonneg Metric.diam_nonneg hm_pos.le)
        _ ≤ τ * r := mul_le_mul_of_nonneg_right hτ_ge (hm_pos.le.trans hm_le_r)
    calc
      (Metric.infEDist x (zeroSet θ A)).toEReal
        ≤ (Metric.diam A : EReal) := infEDist_toEReal_le_diam hA_bdd (zeroSet_subset θ A) hS₀ hxA
      _ ≤ ((τ * r : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hdiam_le
      _ = (τ : EReal) * θ x := by rw [EReal.coe_mul, hr_coe]

end PrivateHelpers

/-! ### Five-way equivalence for global error bounds on closed subsets of Banach spaces -/

section BanachEquivalences

section NormedImplications

variable {X : Type*} [NormedAddCommGroup X] {θ : X → EReal} {A : Set X}

/-- A global error bound on `A` with nonempty zero set and nonnegative `θ` implies the uniform
geometric descent condition `HasUniformDescentOn θ A`. -/
theorem HasErrorBoundOn.hasUniformDescentOn
    (hS₀ : (zeroSet θ A).Nonempty) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (h : HasErrorBoundOn θ A) : HasUniformDescentOn θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  rw [hasUniformDescentOn_iff]
  refine ⟨τ + 1, by positivity, 1 / 2, ⟨by norm_num, by norm_num⟩, fun x hxA ↦ ?_⟩
  rcases (hθ_nonneg x hxA).eq_or_lt with hx0 | hx_pos
  · exact ⟨x, hxA, by simp [← hx0], by simp [← hx0]⟩
  · rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
    · rcases hS₀ with ⟨y₀, hy₀⟩
      have hα_pos : 0 < τ + 1 := by positivity
      have hβ_pos : 0 < (1 / 2 : ℝ) := by norm_num
      refine ⟨y₀, hy₀.1, ?_, ?_⟩
      · rw [hx_top, EReal.coe_mul_top_of_pos hα_pos]
        exact le_top
      · rw [hy₀.2, hx_top, EReal.coe_mul_top_of_pos hβ_pos]
        exact le_top
    · have hx_bot : θ x ≠ ⊥ := hx_pos.ne_bot
      set r : ℝ := (θ x).toReal
      have hr_coe : (r : EReal) = θ x := EReal.coe_toReal hx_top hx_bot
      have hr_pos : 0 < r := by
        rw [← EReal.coe_pos, hr_coe]
        exact hx_pos
      have hd_le : Metric.infDist x (zeroSet θ A) ≤ τ * r := by
        have h1 := hbound x hxA
        rwa [infEDist_zeroSet_toEReal hS₀ x, ← hr_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
      have hd_lt : Metric.infDist x (zeroSet θ A) < (τ + 1) * r := by linarith
      obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hS₀).mp hd_lt
      refine ⟨y, hyS.1, ?_, ?_⟩
      · rw [← dist_eq_norm, ← hr_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact hydist.le
      · rw [hyS.2]
        exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) hx_pos.le

/-- A global error bound on `A` with nonempty zero set and nonnegative `θ` implies the strengthened
descent condition `HasStrengthenedDescentOn θ A`. -/
theorem HasErrorBoundOn.hasStrengthenedDescentOn
    (hS₀ : (zeroSet θ A).Nonempty) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (h : HasErrorBoundOn θ A) : HasStrengthenedDescentOn θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  rw [hasStrengthenedDescentOn_iff]
  let η : ℝ := 1 / (2 * τ)
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun x hx ↦ ?_⟩
  have hx_pos : 0 < θ x := pos_of_mem_diff_zeroSet hθ_nonneg hx
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · let ⟨y₀, hy₀⟩ := hS₀
    refine ⟨y₀, hy₀.1, ?_, ?_⟩
    · rw [hy₀.2, hx_top, EReal.top_sub_coe]
      exact le_top
    · rw [hy₀.2, hx_top, infEDist_zeroSet_toEReal hS₀ x, ← EReal.coe_mul, EReal.top_sub_coe]
      exact le_top
  · have hx_bot : θ x ≠ ⊥ := hx_pos.ne_bot
    set r : ℝ := (θ x).toReal
    have hr_coe : (r : EReal) = θ x := EReal.coe_toReal hx_top hx_bot
    have hr_pos : 0 < r := by
      rw [← EReal.coe_pos, hr_coe]
      exact hx_pos
    have hd_le : Metric.infDist x (zeroSet θ A) ≤ τ * r := by
      have h1 := hbound x hx.1
      rwa [infEDist_zeroSet_toEReal hS₀ x, ← hr_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
    have hd_lt : Metric.infDist x (zeroSet θ A) < 2 * τ * r := by
      have hτr : 0 < τ * r := mul_pos hτ hr_pos
      linarith
    obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hS₀).mp hd_lt
    have hη_mul : η * ‖x - y‖ ≤ r := by
      rw [← dist_eq_norm]
      have h2τ : (2 * τ : ℝ) ≠ 0 := by positivity
      calc
        η * dist x y ≤ (1 / (2 * τ)) * (2 * τ * r) :=
          mul_le_mul_of_nonneg_left hydist.le hη.le
        _ = r := by field_simp
    have hd_le_norm : Metric.infDist x (zeroSet θ A) ≤ ‖x - y‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hyS
    have hη_dist : η * Metric.infDist x (zeroSet θ A) ≤ r :=
      (mul_le_mul_of_nonneg_left hd_le_norm hη.le).trans hη_mul
    refine ⟨y, hyS.1, ?_, ?_⟩
    · rw [hyS.2, ← hr_coe, ← EReal.coe_sub, EReal.coe_nonneg]
      linarith
    · rw [hyS.2, infEDist_zeroSet_toEReal hS₀ x, ← EReal.coe_mul, ← hr_coe, ← EReal.coe_sub,
        EReal.coe_nonneg]
      linarith

/-- On a closed set `A` with nonempty zero set, nonnegative `θ`, and `LowerSemicontinuousOn θ A`,
the strengthened descent condition `HasStrengthenedDescentOn θ A` implies `HasStrictDescentOn θ A`.
-/
theorem HasStrengthenedDescentOn.hasStrictDescentOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A)
    (h : HasStrengthenedDescentOn θ A) : HasStrictDescentOn θ A := by
  rw [hasStrengthenedDescentOn_iff] at h
  rcases h with ⟨η, hη, hdesc⟩
  have hS₀_closed : IsClosed (zeroSet θ A) := isClosed_zeroSet hA_closed hθ_nonneg hθ_lsc
  rw [hasStrictDescentOn_iff]
  refine ⟨η, hη, fun x hx ↦ ?_⟩
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rcases hS₀ with ⟨y₀, hy₀⟩
    have hy₀x : y₀ ≠ x := fun h_eq ↦ hx.2 (h_eq ▸ hy₀)
    refine ⟨y₀, hy₀.1, hy₀x, ?_⟩
    rw [hy₀.2, hx_top, EReal.top_sub_coe]
    exact le_top
  · obtain ⟨y, hyA, hy_norm, hy_dist⟩ := hdesc x hx
    refine ⟨y, hyA, ?_, hy_norm⟩
    intro hyx
    subst hyx
    have hy_pos : 0 < θ y := pos_of_mem_diff_zeroSet hθ_nonneg hx
    have hd_pos : 0 < Metric.infDist y (zeroSet θ A) :=
      (hS₀_closed.notMem_iff_infDist_pos hS₀).mp hx.2
    rw [infEDist_zeroSet_toEReal hS₀ y, ← EReal.coe_mul] at hy_dist
    have hlt : θ y - ((η * Metric.infDist y (zeroSet θ A) : ℝ) : EReal) < θ y := by
      set r : ℝ := (θ y).toReal
      have hr : (r : EReal) = θ y := EReal.coe_toReal hx_top hy_pos.ne_bot
      rw [← hr, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      have : 0 < η * Metric.infDist y (zeroSet θ A) := mul_pos hη hd_pos
      linarith
    exact (hy_dist.trans_lt hlt).ne rfl

/-- On a closed set `A` with nonempty zero set, nonnegative `θ`, and `LowerSemicontinuousOn θ A`,
a global error bound on `A` implies the uniform global-slope lower bound
`HasUniformGlobalSlopeBoundOn θ A`. -/
theorem HasErrorBoundOn.hasUniformGlobalSlopeBoundOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A)
    (h : HasErrorBoundOn θ A) : HasUniformGlobalSlopeBoundOn θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  have hS₀_closed : IsClosed (zeroSet θ A) := isClosed_zeroSet hA_closed hθ_nonneg hθ_lsc
  rw [hasUniformGlobalSlopeBoundOn_iff]
  refine ⟨1 / τ, by positivity, fun x hx ↦ ?_⟩
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rcases hS₀ with ⟨y₀, hy₀⟩
    have hy₀x : y₀ ≠ x := fun h_eq ↦ hx.2 (h_eq ▸ hy₀)
    have htop : globalSlope θ A x = ⊤ :=
      globalSlope_eq_top_of_eq_top hx_top hy₀.1 (hy₀.2.trans_lt (EReal.coe_lt_top 0)) hy₀x
    rw [htop]
    exact le_top
  · have hx_pos : 0 < θ x := pos_of_mem_diff_zeroSet hθ_nonneg hx
    set r : ℝ := (θ x).toReal
    have hr_coe : (r : EReal) = θ x := EReal.coe_toReal hx_top hx_pos.ne_bot
    set d : ℝ := Metric.infDist x (zeroSet θ A)
    have hd_pos : 0 < d := (hS₀_closed.notMem_iff_infDist_pos hS₀).mp hx.2
    have hd_le : d ≤ τ * r := by
      have h1 := hbound x hx.1
      rwa [infEDist_zeroSet_toEReal hS₀ x, ← hr_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
    have hle_all : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal ((1 / τ) * (d / (d + ε))) ≤ globalSlope θ A x := fun ε hε ↦ by
      have hd_lt : d < d + ε := by linarith
      obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hS₀).mp hd_lt
      have hy_lt_x : θ y < θ x := hyS.2.trans_lt hx_pos
      have hyx_pos : 0 < ‖x - y‖ := by
        rw [← dist_eq_norm]
        exact hd_pos.trans_le (Metric.infDist_le_dist_of_mem hyS)
      have hslope_y := le_globalSlope_of_lt hyS.1 hy_lt_x
      rw [toENNReal_sub_div_norm_of_lt hx_top (by simp [hyS.2]) hy_lt_x] at hslope_y
      have hy_toReal : (θ y).toReal = 0 := by simp [hyS.2]
      refine (ENNReal.ofReal_le_ofReal ?_).trans hslope_y
      rw [hy_toReal, sub_zero]
      have hdε_pos : 0 < d + ε := by linarith
      have hr_ge : d / τ ≤ r := (div_le_iff₀ hτ).mpr (mul_comm τ r ▸ hd_le)
      calc
        (1 / τ) * (d / (d + ε)) = (d / τ) / (d + ε) := by ring
        _ ≤ r / (d + ε) := div_le_div_of_nonneg_right hr_ge hdε_pos.le
        _ ≤ r / ‖x - y‖ :=
          div_le_div_of_nonneg_left (EReal.toReal_nonneg hx_pos.le) hyx_pos
            ((dist_eq_norm x y).symm ▸ hydist.le)
    have htend_real : Tendsto (fun n : ℕ ↦ (1 / τ) * (d / (d + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (1 / τ)) := by
      have hden : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 (d + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hden
      have hdiv : Tendsto (fun n : ℕ ↦ d / (d + 1 / ((n : ℝ) + 1))) atTop (𝓝 (d / d)) :=
        tendsto_const_nhds.div hden hd_pos.ne'
      rw [div_self hd_pos.ne'] at hdiv
      simpa using hdiv.const_mul (1 / τ)
    have htend_ennreal : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal ((1 / τ) * (d / (d + 1 / ((n : ℝ) + 1)))))
        atTop (𝓝 (ENNReal.ofReal (1 / τ))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    exact le_of_tendsto' htend_ennreal fun n ↦
      hle_all (1 / ((n : ℝ) + 1)) (by positivity)

/-- With nonempty zero set and nonnegative `θ` on `A`, a uniform positive lower bound on the global
slope `HasUniformGlobalSlopeBoundOn θ A` implies `HasStrictDescentOn θ A`. -/
theorem HasUniformGlobalSlopeBoundOn.hasStrictDescentOn
    (hS₀ : (zeroSet θ A).Nonempty) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (h : HasUniformGlobalSlopeBoundOn θ A) : HasStrictDescentOn θ A := by
  rw [hasUniformGlobalSlopeBoundOn_iff] at h
  rcases h with ⟨γ, hγ, hslope⟩
  rw [hasStrictDescentOn_iff]
  let c : ℝ := γ / 2
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rcases hS₀ with ⟨y₀, hy₀⟩
    have hy₀x : y₀ ≠ x := fun h_eq ↦ hx.2 (h_eq ▸ hy₀)
    refine ⟨y₀, hy₀.1, hy₀x, ?_⟩
    rw [hy₀.2, hx_top, EReal.top_sub_coe]
    exact le_top
  · have hc_lt : ENNReal.ofReal c < globalSlope θ A x := by
      refine (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (by dsimp [c]; linarith) |>.trans_le ?_
      exact hslope x hx
    rw [globalSlope_def, lt_iSup_iff] at hc_lt
    rcases hc_lt with ⟨y, hy⟩
    rw [lt_iSup_iff] at hy
    rcases hy with ⟨hyA, hy⟩
    rw [lt_iSup_iff] at hy
    rcases hy with ⟨hy_lt_x, hquot⟩
    have hyx : y ≠ x := fun h_eq ↦ hy_lt_x.ne (congrArg θ h_eq)
    have hy_bot : θ y ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hθ_nonneg y hyA)
    rw [toENNReal_sub_div_norm_of_lt hx_top hy_bot hy_lt_x] at hquot
    have hx_bot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot hy_bot hy_lt_x.le
    have hy_top : θ y ≠ ⊤ := hy_lt_x.ne_top
    have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
    have hreal_gt : c < ((θ x).toReal - (θ y).toReal) / ‖x - y‖ := by
      have hq_pos : 0 < ((θ x).toReal - (θ y).toReal) / ‖x - y‖ :=
        ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans hquot)
      exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hquot
    have hmul_lt : c * ‖x - y‖ < (θ x).toReal - (θ y).toReal :=
      (lt_div_iff₀ hnorm_pos).mp hreal_gt
    refine ⟨y, hyA, hyx, ?_⟩
    rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

end NormedImplications

section CompleteImplications

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] {θ : X → EReal} {A : Set X}

/-- On a closed subset `A` of a complete normed group, for a nonnegative lower semicontinuous
function `θ`, the uniform geometric descent condition `HasUniformDescentOn θ A` implies
`HasErrorBoundOn θ A`. -/
theorem HasUniformDescentOn.hasErrorBoundOn
    (hA_closed : IsClosed A) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (hθ_lsc : LowerSemicontinuousOn θ A) (h : HasUniformDescentOn θ A) :
    HasErrorBoundOn θ A := by
  rw [hasUniformDescentOn_iff] at h
  rcases h with ⟨α, hα, β, ⟨hβ0, hβ1⟩, hstep⟩
  let τ : ℝ := α / (1 - β)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hτ : 0 < τ := div_pos hα h1β
  rw [hasErrorBoundOn_iff]
  refine ⟨τ, hτ, fun x hxA ↦ ?_⟩
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_mul_top_of_pos hτ]
    exact le_top
  · have hx_nonneg : 0 ≤ θ x := hθ_nonneg x hxA
    have hx_bot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx_nonneg
    have hstep_sub : ∀ u : A, ∃ v : A,
        (‖u.1 - v.1‖ : EReal) ≤ (α : EReal) * θ u.1 ∧ θ v.1 ≤ (β : EReal) * θ u.1 := fun u ↦ by
      obtain ⟨y, hyA, hnorm, hval⟩ := hstep u.1 u.2
      exact ⟨⟨y, hyA⟩, hnorm, hval⟩
    choose next hnext_norm hnext_val using hstep_sub
    let seq : ℕ → A := fun n ↦ Nat.rec ⟨x, hxA⟩ (fun _ u ↦ next u) n
    set r₀ : ℝ := (θ x).toReal
    have hr₀_coe : (r₀ : EReal) = θ x := EReal.coe_toReal hx_top hx_bot
    have hr₀_nonneg : 0 ≤ r₀ := EReal.toReal_nonneg hx_nonneg
    have hθ_iter : ∀ n : ℕ, θ (seq n).1 ≤ ((β ^ n * r₀ : ℝ) : EReal) := by
      intro n
      induction n with
      | zero =>
        change θ x ≤ ((β ^ 0 * r₀ : ℝ) : EReal)
        rw [pow_zero, one_mul, hr₀_coe]
      | succ n ih =>
        calc
          θ (seq (n + 1)).1 = θ (next (seq n)).1 := rfl
          _ ≤ (β : EReal) * θ (seq n).1 := hnext_val (seq n)
          _ ≤ (β : EReal) * ((β ^ n * r₀ : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left ih (EReal.coe_nonneg.mpr hβ0.le)
          _ = ((β ^ (n + 1) * r₀ : ℝ) : EReal) := by
            rw [← EReal.coe_mul, pow_succ', mul_assoc]
    have hdist_step : ∀ n : ℕ, dist (seq n).1 (seq (n + 1)).1 ≤ (α * r₀) * β ^ n := fun n ↦ by
      have hn_le : (‖(seq n).1 - (seq (n + 1)).1‖ : EReal) ≤
          (α : EReal) * ((β ^ n * r₀ : ℝ) : EReal) :=
        (hnext_norm (seq n)).trans (mul_le_mul_of_nonneg_left (hθ_iter n)
          (EReal.coe_nonneg.mpr hα.le))
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, ← dist_eq_norm] at hn_le
      linarith [hn_le]
    have hcauchy : CauchySeq (fun n : ℕ ↦ (seq n).1) :=
      cauchySeq_of_le_geometric β (α * r₀) hβ1 hdist_step
    obtain ⟨x_bar, hx_bar_A, htend⟩ :=
      cauchySeq_tendsto_of_isComplete hA_closed.isComplete (fun n ↦ (seq n).2) hcauchy
    have hdist_lim : dist x x_bar ≤ τ * r₀ := by
      have h0 : dist x x_bar ≤ α * r₀ / (1 - β) :=
        dist_le_of_le_geometric_of_tendsto₀ β (α * r₀) hβ1 hdist_step htend
      simpa only [τ, mul_div_right_comm] using h0
    have htend_within : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝[A] x_bar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun n ↦ (seq n).2)
    have hθ_bar_le_zero : θ x_bar ≤ 0 := by
      by_contra! hpos
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_between hpos
      have hev_gt : ∀ᶠ n : ℕ in atTop, q < θ (seq n).1 :=
        htend_within.eventually (hθ_lsc x_bar hx_bar_A q hq_lt)
      have htend_geom : Tendsto (fun n : ℕ ↦ ((β ^ n * r₀ : ℝ) : EReal)) atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ β ^ n * r₀) atTop (𝓝 (0 * r₀)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const r₀
        rw [zero_mul] at hreal
        exact (continuous_coe_real_ereal.tendsto 0).comp hreal
      have hev_lt : ∀ᶠ n : ℕ in atTop, ((β ^ n * r₀ : ℝ) : EReal) < q :=
        htend_geom.eventually (Iio_mem_nhds hq_pos)
      obtain ⟨n, hn_gt, hn_lt⟩ := (hev_gt.and hev_lt).exists
      exact (hn_gt.trans_le (hθ_iter n)).not_gt hn_lt
    have hx_bar_S₀ : x_bar ∈ zeroSet θ A :=
      ⟨hx_bar_A, le_antisymm hθ_bar_le_zero (hθ_nonneg x_bar hx_bar_A)⟩
    have hed : Metric.infEDist x (zeroSet θ A) ≤ ENNReal.ofReal (τ * r₀) :=
      (Metric.infEDist_le_edist_of_mem hx_bar_S₀).trans
        (edist_dist x x_bar ▸ ENNReal.ofReal_le_ofReal hdist_lim)
    calc
      (Metric.infEDist x (zeroSet θ A)).toEReal
        ≤ (ENNReal.ofReal (τ * r₀)).toEReal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hed
      _ = ((τ * r₀ : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hτ.le hr₀_nonneg)]
      _ = (τ : EReal) * θ x := by rw [EReal.coe_mul, hr₀_coe]

/-- On a closed subset `A` of a complete normed group with nonempty zero set, nonnegative `θ`, and
`LowerSemicontinuousOn θ A`, the strict descent condition `HasStrictDescentOn θ A` implies
`HasErrorBoundOn θ A` via the extended-real Ekeland variational principle. -/
theorem HasStrictDescentOn.hasErrorBoundOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A)
    (h : HasStrictDescentOn θ A) : HasErrorBoundOn θ A := by
  rw [hasStrictDescentOn_iff] at h
  rcases h with ⟨c, hc, hdesc⟩
  let τ : ℝ := 1 / c
  have hτ : 0 < τ := one_div_pos.mpr hc
  rw [hasErrorBoundOn_iff]
  refine ⟨τ, hτ, fun x₀ hx₀A ↦ ?_⟩
  by_contra! hcontra
  have hed_ne_top : Metric.infEDist x₀ (zeroSet θ A) ≠ ⊤ := Metric.infEDist_ne_top hS₀
  have hx₀_ne_top : θ x₀ ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hτ] at hcontra
    exact not_top_lt hcontra
  have hx₀_nonneg : 0 ≤ θ x₀ := hθ_nonneg x₀ hx₀A
  have hx₀_pos : 0 < θ x₀ := by
    rcases hx₀_nonneg.eq_or_lt with h0 | hpos
    · have hx₀S : x₀ ∈ zeroSet θ A := ⟨hx₀A, h0.symm⟩
      rw [← h0, mul_zero, Metric.infEDist_zero_of_mem hx₀S, EReal.coe_ennreal_zero] at hcontra
      exact absurd hcontra (lt_irrefl 0)
    · exact hpos
  have hx₀_bot : θ x₀ ≠ ⊥ := hx₀_pos.ne_bot
  have hA_complete : CompleteSpace A := hA_closed.isComplete.completeSpace_coe
  let f : A → EReal := fun u ↦ θ u.1
  have hf_nonneg : ∀ u : A, (0 : EReal) ≤ f u := fun u ↦ hθ_nonneg u.1 u.2
  have hf_bot : ∀ u : A, f u ≠ ⊥ := fun u ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hf_nonneg u)
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_restrict_iff.mpr hθ_lsc
  set ε : ℝ := (θ x₀).toReal
  have hε_coe : (ε : EReal) = θ x₀ := EReal.coe_toReal hx₀_ne_top hx₀_bot
  have hε_pos : 0 < ε := by
    rw [← EReal.coe_pos, hε_coe]
    exact hx₀_pos
  let lam : ℝ := ε / c
  have hlam_pos : 0 < lam := div_pos hε_pos hc
  have hsInf_nonneg : (0 : EReal) ≤ sInf (Set.range f) := by
    refine le_sInf ?_
    rintro _ ⟨u, rfl⟩
    exact hf_nonneg u
  let u₀ : A := ⟨x₀, hx₀A⟩
  have hmin : f u₀ ≤ sInf (Set.range f) + (ε : EReal) := by
    calc
      f u₀ = 0 + (ε : EReal) := by rw [zero_add, hε_coe]
      _ ≤ sInf (Set.range f) + (ε : EReal) := add_le_add_left hsInf_nonneg (ε : EReal)
  obtain ⟨u_bar, _, hu_bar_top, hu_bar_dist, hu_bar_min⟩ :=
    ekeland_variational_principle_ereal hf_bot hf_lsc hf_nonneg hx₀_ne_top hε_pos hlam_pos hmin
  have hu_bar_not_S₀ : u_bar.1 ∉ zeroSet θ A := by
    intro huS
    have hd_le : Metric.infDist x₀ (zeroSet θ A) ≤ τ * ε := by
      calc
        Metric.infDist x₀ (zeroSet θ A) ≤ dist x₀ u_bar.1 := Metric.infDist_le_dist_of_mem huS
        _ = dist u₀ u_bar := rfl
        _ ≤ lam := hu_bar_dist
        _ = τ * ε := by dsimp [lam, τ]; ring
    rw [infEDist_zeroSet_toEReal hS₀ x₀, ← hε_coe, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hcontra
    exact hcontra.not_ge hd_le
  obtain ⟨y, hyA, hy_ne, hy_desc⟩ := hdesc u_bar.1 ⟨u_bar.2, hu_bar_not_S₀⟩
  let v : A := ⟨y, hyA⟩
  have hv_ne : v ≠ u_bar := fun h_eq ↦ hy_ne (congrArg Subtype.val h_eq)
  have hek := hu_bar_min v hv_ne
  have hdiv : ε / lam = c := by
    dsimp [lam]
    exact div_div_cancel₀ hε_pos.ne'
  have hdist_eq : dist v u_bar = ‖u_bar.1 - y‖ := by
    change dist y u_bar.1 = ‖u_bar.1 - y‖
    rw [dist_comm, dist_eq_norm]
  rw [hdiv, hdist_eq] at hek
  exact (hy_desc.trans_lt hek).ne rfl

/-- Equivalence between `HasErrorBoundOn θ A` and `HasUniformDescentOn θ A` on a closed subset of a
complete normed group (in particular, any Banach space). -/
theorem hasErrorBoundOn_iff_hasUniformDescentOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ HasUniformDescentOn θ A :=
  ⟨fun h ↦ h.hasUniformDescentOn hS₀ hθ_nonneg,
    fun h ↦ h.hasErrorBoundOn hA_closed hθ_nonneg hθ_lsc⟩

/-- Equivalence between `HasErrorBoundOn θ A` and `HasStrictDescentOn θ A` on a closed subset of a
complete normed group (in particular, any Banach space). -/
theorem hasErrorBoundOn_iff_hasStrictDescentOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ HasStrictDescentOn θ A :=
  ⟨fun h ↦ (h.hasStrengthenedDescentOn hS₀ hθ_nonneg).hasStrictDescentOn
      hA_closed hS₀ hθ_nonneg hθ_lsc,
    fun h ↦ h.hasErrorBoundOn hA_closed hS₀ hθ_nonneg hθ_lsc⟩

/-- Equivalence between `HasErrorBoundOn θ A` and `HasStrengthenedDescentOn θ A` on a closed subset
of a complete normed group (in particular, any Banach space). -/
theorem hasErrorBoundOn_iff_hasStrengthenedDescentOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ HasStrengthenedDescentOn θ A :=
  ⟨fun h ↦ h.hasStrengthenedDescentOn hS₀ hθ_nonneg,
    fun h ↦ (h.hasStrictDescentOn hA_closed hS₀ hθ_nonneg hθ_lsc).hasErrorBoundOn
      hA_closed hS₀ hθ_nonneg hθ_lsc⟩

/-- Equivalence between `HasErrorBoundOn θ A` and `HasUniformGlobalSlopeBoundOn θ A` on a closed
subset of a complete normed group (in particular, any Banach space). -/
theorem hasErrorBoundOn_iff_hasUniformGlobalSlopeBoundOn
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ HasUniformGlobalSlopeBoundOn θ A :=
  ⟨fun h ↦ h.hasUniformGlobalSlopeBoundOn hA_closed hS₀ hθ_nonneg hθ_lsc,
    fun h ↦ (h.hasStrictDescentOn hS₀ hθ_nonneg).hasErrorBoundOn hA_closed hS₀ hθ_nonneg hθ_lsc⟩

/-- **Five-way characterization of global error bounds on closed subsets of complete normed groups
(in particular, Banach spaces)**: for a nonnegative extended-real function `θ : X → EReal` with
nonempty zero set `zeroSet θ A` that is lower semicontinuous on a closed subset `A` of a complete
normed group `X`, the global error bound, uniform geometric descent, strict linear descent,
strengthened distance-penalized descent, and uniform positivity of the global descending slope are
pairwise equivalent. -/
theorem hasErrorBoundOn_banach_tfae
    (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    List.TFAE [
      HasErrorBoundOn θ A,
      HasUniformDescentOn θ A,
      HasStrictDescentOn θ A,
      HasStrengthenedDescentOn θ A,
      HasUniformGlobalSlopeBoundOn θ A] := by
  tfae_have 1 → 2 := fun h ↦ h.hasUniformDescentOn hS₀ hθ_nonneg
  tfae_have 2 → 1 := fun h ↦ h.hasErrorBoundOn hA_closed hθ_nonneg hθ_lsc
  tfae_have 1 → 4 := fun h ↦ h.hasStrengthenedDescentOn hS₀ hθ_nonneg
  tfae_have 4 → 3 := fun h ↦ h.hasStrictDescentOn hA_closed hS₀ hθ_nonneg hθ_lsc
  tfae_have 1 → 5 := fun h ↦ h.hasUniformGlobalSlopeBoundOn hA_closed hS₀ hθ_nonneg hθ_lsc
  tfae_have 5 → 3 := fun h ↦ h.hasStrictDescentOn hS₀ hθ_nonneg
  tfae_have 3 → 1 := fun h ↦ h.hasErrorBoundOn hA_closed hS₀ hθ_nonneg hθ_lsc
  tfae_finish

end CompleteImplications

end BanachEquivalences

/-! ### Six stability and perturbation characterizations of global error bounds -/

section StabilityEquivalences

section StabilitySeminormed

variable {X : Type*} [SeminormedAddCommGroup X] {θ : X → EReal} {A : Set X}

/-- A global error bound on `A` for a nonnegative function `θ` implies the extended-domain infimal
error bound `HasExtInfErrorBound θ A`. -/
theorem HasErrorBoundOn.hasExtInfErrorBound
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (h : HasErrorBoundOn θ A) :
    HasExtInfErrorBound θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  let κ : ℝ := max τ 1
  have hκ : 0 < κ := lt_of_lt_of_le one_pos (le_max_right τ 1)
  have hκ_ne_top : (κ : EReal) ≠ ⊤ := EReal.coe_ne_top κ
  rw [hasExtInfErrorBound_iff]
  refine ⟨κ, hκ, fun x ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · have hinf_top : extInfFun θ ∅ x = ⊤ := by simp [extInfFun_def]
    rw [hinf_top, EReal.coe_mul_top_of_pos hκ]
    exact le_top
  · have h_all : ∀ a ∈ A,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * (θ a + (‖x - a‖ : EReal)) := by
      intro a haA
      have ha_nonneg : 0 ≤ θ a := hθ_nonneg a haA
      have htri_edist : Metric.infEDist x (zeroSet θ A) ≤
          Metric.infEDist a (zeroSet θ A) + edist x a :=
        Metric.infEDist_le_infEDist_add_edist
      have hed_coe : (edist x a).toEReal = (‖x - a‖ : EReal) := by
        rw [edist_dist, dist_eq_norm, EReal.coe_ennreal_ofReal, max_eq_left (norm_nonneg _)]
      have h1 : (Metric.infEDist x (zeroSet θ A)).toEReal ≤
          (Metric.infEDist a (zeroSet θ A)).toEReal + (‖x - a‖ : EReal) := by
        calc
          (Metric.infEDist x (zeroSet θ A)).toEReal
            ≤ (Metric.infEDist a (zeroSet θ A) + edist x a).toEReal :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr htri_edist
          _ = (Metric.infEDist a (zeroSet θ A)).toEReal + (edist x a).toEReal :=
              EReal.coe_ennreal_add _ _
          _ = (Metric.infEDist a (zeroSet θ A)).toEReal + (‖x - a‖ : EReal) := by rw [hed_coe]
      have hτ_le_κ : (τ : EReal) ≤ (κ : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left τ 1)
      have h1_le_κ : (1 : EReal) ≤ (κ : EReal) := EReal.coe_le_coe_iff.mpr (le_max_right τ 1)
      calc
        (Metric.infEDist x (zeroSet θ A)).toEReal
          ≤ (τ : EReal) * θ a + (‖x - a‖ : EReal) :=
            h1.trans (add_le_add_left (hbound a haA) _)
        _ ≤ (κ : EReal) * θ a + (κ : EReal) * (‖x - a‖ : EReal) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hτ_le_κ ha_nonneg) ?_
            simpa using mul_le_mul_of_nonneg_right h1_le_κ (EReal.coe_nonneg.mpr (norm_nonneg _))
        _ = (κ : EReal) * (θ a + (‖x - a‖ : EReal)) :=
            (EReal.left_distrib_of_nonneg_of_ne_top
              (EReal.coe_nonneg.mpr hκ.le) hκ_ne_top _ _).symm
    rcases eq_or_ne (extInfFun θ A x) ⊤ with htop | hne_top
    · rw [htop, EReal.coe_mul_top_of_pos hκ]
      exact le_top
    · have hge_zero : 0 ≤ extInfFun θ A x := by
        rw [extInfFun_def]
        refine le_iInf₂ fun a haA ↦ ?_
        exact add_nonneg (hθ_nonneg a haA) (EReal.coe_nonneg.mpr (norm_nonneg _))
      have hne_bot : extInfFun θ A x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hge_zero
      set r : ℝ := (extInfFun θ A x).toReal
      have hr_coe : (r : EReal) = extInfFun θ A x := EReal.coe_toReal hne_top hne_bot
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          (Metric.infEDist x (zeroSet θ A)).toEReal ≤ ((κ * (r + ε) : ℝ) : EReal) := by
        intro ε hε
        have hlt : extInfFun θ A x < ((r + ε : ℝ) : EReal) := by
          rw [← hr_coe, EReal.coe_lt_coe_iff]
          linarith
        rw [extInfFun_def, iInf_lt_iff] at hlt
        rcases hlt with ⟨a, ha⟩
        rw [iInf_lt_iff] at ha
        rcases ha with ⟨haA, ha_lt⟩
        refine (h_all a haA).trans ?_
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left ha_lt.le (EReal.coe_nonneg.mpr hκ.le)
      have htend : Tendsto (fun n : ℕ ↦ ((κ * (r + 1 / ((n : ℝ) + 1)) : ℝ) : EReal)) atTop
          (𝓝 ((κ * r : ℝ) : EReal)) := by
        have hreal : Tendsto (fun n : ℕ ↦ κ * (r + 1 / ((n : ℝ) + 1))) atTop (𝓝 (κ * (r + 0))) :=
          ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).const_mul κ
        rw [add_zero] at hreal
        exact (continuous_coe_real_ereal.tendsto (κ * r)).comp hreal
      have hlim := ge_of_tendsto' htend fun n ↦
        hle_eps (1 / ((n : ℝ) + 1)) (by positivity)
      rwa [EReal.coe_mul, hr_coe] at hlim

/-- The extended-domain infimal error bound `HasExtInfErrorBound θ A` implies `HasErrorBoundOn θ A`.
-/
theorem HasExtInfErrorBound.hasErrorBoundOn (h : HasExtInfErrorBound θ A) :
    HasErrorBoundOn θ A := by
  rw [hasExtInfErrorBound_iff] at h
  rcases h with ⟨κ, hκ, hbound⟩
  rw [hasErrorBoundOn_iff]
  refine ⟨κ, hκ, fun x hxA ↦ (hbound x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (extInfFun_le_self hxA) (EReal.coe_nonneg.mpr hκ.le)

/-- Equivalence between `HasErrorBoundOn θ A` and `HasExtInfErrorBound θ A` for any nonnegative
function `θ` on `A`. -/
theorem hasErrorBoundOn_iff_hasExtInfErrorBound (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) :
    HasErrorBoundOn θ A ↔ HasExtInfErrorBound θ A :=
  ⟨fun h ↦ h.hasExtInfErrorBound hθ_nonneg, fun h ↦ h.hasErrorBoundOn⟩

/-- The perturbation-stability error bound `HasPerturbedErrorBound θ A` implies
`HasErrorBoundOn θ A` by setting the displacement `e = 0`. -/
theorem HasPerturbedErrorBound.hasErrorBoundOn (h : HasPerturbedErrorBound θ A) :
    HasErrorBoundOn θ A := by
  rw [hasPerturbedErrorBound_iff] at h
  rcases h with ⟨κ, hκ, hbound⟩
  rw [hasErrorBoundOn_iff]
  refine ⟨κ, hκ, fun x hxA ↦ ?_⟩
  simpa using hbound x hxA 0

/-- The ambient-space distance error bound `HasAmbientDistErrorBound θ A` implies
`HasErrorBoundOn θ A` for any nonnegative function `θ` on `A`. -/
theorem HasAmbientDistErrorBound.hasErrorBoundOn
    {M : Type*} [PseudoMetricSpace M] {θ : M → EReal} {A : Set M}
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (h : HasAmbientDistErrorBound θ A) :
    HasErrorBoundOn θ A := by
  rw [hasAmbientDistErrorBound_iff] at h
  rcases h with ⟨γ, hγ, hbound⟩
  rw [hasErrorBoundOn_iff]
  refine ⟨γ, hγ, fun x hxA ↦ ?_⟩
  have h1 := hbound x
  have hx0 : Metric.infEDist x A = 0 := Metric.infEDist_zero_of_mem hxA
  have hpos : posPartEReal θ x = θ x := by
    rw [posPartEReal_apply, max_eq_left (hθ_nonneg x hxA)]
  rwa [hx0, EReal.coe_ennreal_zero, add_zero, hpos] at h1

/-- A global error bound on `A` implies Lipschitz Hausdorff stability
`HasSublevelHausdorffStability θ A` of sublevel sets near `0`. -/
theorem HasErrorBoundOn.hasSublevelHausdorffStability
    {M : Type*} [PseudoMetricSpace M] {θ : M → EReal} {A : Set M}
    (h : HasErrorBoundOn θ A) : HasSublevelHausdorffStability θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  rw [hasSublevelHausdorffStability_iff]
  refine ⟨1, one_pos, τ, hτ, fun t ht ↦ ?_⟩
  have hhd_le : Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A) ≤
      ENNReal.ofReal (τ * t) := by
    rw [hausdorffEDist_eq_max_iSup_infEDist, max_le_iff]
    constructor
    · refine iSup₂_le fun x hx ↦ ?_
      rw [mem_sublevelSet_iff] at hx
      have h1 : (Metric.infEDist x (zeroSet θ A)).toEReal ≤ ((τ * t : ℝ) : EReal) := by
        calc
          (Metric.infEDist x (zeroSet θ A)).toEReal
            ≤ (τ : EReal) * θ x := hbound x hx.1
          _ ≤ (τ : EReal) * (t : EReal) :=
              mul_le_mul_of_nonneg_left hx.2 (EReal.coe_nonneg.mpr hτ.le)
          _ = ((τ * t : ℝ) : EReal) := (EReal.coe_mul τ t).symm
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
      refine h1.trans_eq ?_
      rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hτ.le ht.1)]
    · refine iSup₂_le fun y hy ↦ ?_
      rw [Metric.infEDist_zero_of_mem (zeroSet_subset_sublevelSet ht.1 hy)]
      exact zero_le
  calc
    (Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal
      ≤ (ENNReal.ofReal (τ * t)).toEReal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hhd_le
    _ = ((τ * t : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hτ.le ht.1)]

/-- A global error bound on `A` for a nonnegative function `θ` implies the inverse-sublevel-set
error bound `HasSublevelInvErrorBound θ A` (with `U = Set.univ`). -/
theorem HasErrorBoundOn.hasSublevelInvErrorBound
    {M : Type*} [PseudoMetricSpace M] {θ : M → EReal} {A : Set M}
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (h : HasErrorBoundOn θ A) :
    HasSublevelInvErrorBound θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  rw [hasSublevelInvErrorBound_iff]
  refine ⟨τ, hτ, Set.univ, isOpen_univ, subset_univ _, fun x hx ↦ ?_⟩
  rw [sublevelSet_zero_eq_zeroSet hθ_nonneg,
    infEDist_zero_sublevelInv_toEReal hx.2 (hθ_nonneg x hx.2)]
  exact hbound x hx.2

/-- Combined unconditionally valid implications among the six global error bound and stability
conditions for a nonnegative function `θ` on `A`. -/
theorem stability_implications_of_nonneg (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) :
    (HasErrorBoundOn θ A ↔ HasExtInfErrorBound θ A) ∧
      (HasPerturbedErrorBound θ A → HasErrorBoundOn θ A) ∧
      (HasAmbientDistErrorBound θ A → HasErrorBoundOn θ A) ∧
      (HasErrorBoundOn θ A → HasSublevelHausdorffStability θ A) ∧
      (HasErrorBoundOn θ A → HasSublevelInvErrorBound θ A) :=
  ⟨hasErrorBoundOn_iff_hasExtInfErrorBound hθ_nonneg,
    HasPerturbedErrorBound.hasErrorBoundOn,
    HasAmbientDistErrorBound.hasErrorBoundOn hθ_nonneg,
    HasErrorBoundOn.hasSublevelHausdorffStability,
    HasErrorBoundOn.hasSublevelInvErrorBound hθ_nonneg⟩

/-- Under global Lipschitz continuity `IsLipschitzWith L θ` and nonnegativity of `θ` on `A`, a
global error bound on `A` implies the perturbation-stability error bound
`HasPerturbedErrorBound θ A`. -/
theorem HasErrorBoundOn.hasPerturbedErrorBound_of_lipschitz
    {L : ℝ} (hL : IsLipschitzWith L θ) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (h : HasErrorBoundOn θ A) : HasPerturbedErrorBound θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  have hL_nonneg : 0 ≤ L := hL.nonneg
  let κ : ℝ := τ + 2 * τ * L + 1
  have hκ : 0 < κ := by positivity
  rw [hasPerturbedErrorBound_iff]
  refine ⟨κ, hκ, fun x hxA e ↦ ?_⟩
  rcases (zeroSet θ A).eq_empty_or_nonempty with hS_empty | hS₀
  · exfalso
    have h1 := hbound x hxA
    rw [hS_empty, Metric.infEDist_empty, EReal.coe_ennreal_top, hL.coe_toReal x,
      ← EReal.coe_mul] at h1
    exact (EReal.coe_ne_top _) (top_unique h1)
  · have htri : Metric.infDist (x + e) (zeroSet θ A) ≤
        Metric.infDist x (zeroSet θ A) + dist (x + e) x :=
      Metric.infDist_le_infDist_add_dist
    have hd_x : Metric.infDist x (zeroSet θ A) ≤ τ * (θ x).toReal := by
      have h1 := hbound x hxA
      rwa [infEDist_zeroSet_toEReal hS₀ x, hL.coe_toReal x, ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at h1
    have hdist_xe : dist (x + e) x = ‖e‖ := by simp [dist_eq_norm]
    have hx_real_nonneg : 0 ≤ (θ x).toReal := EReal.toReal_nonneg (hθ_nonneg x hxA)
    have hreal_bound : Metric.infDist (x + e) (zeroSet θ A) ≤ κ * ((θ x).toReal + ‖e‖) := by
      have hτL : 0 ≤ 2 * τ * L := by positivity
      have he_nonneg : 0 ≤ ‖e‖ := norm_nonneg e
      dsimp [κ]
      nlinarith [htri, hd_x, hdist_xe]
    rw [infEDist_zeroSet_toEReal hS₀ (x + e), hL.coe_toReal x, ← EReal.coe_add,
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact hreal_bound

/-- Under global Lipschitz continuity `IsLipschitzWith L θ` on a nonempty set `A`, a global error
bound on `A` implies the ambient-space distance error bound `HasAmbientDistErrorBound θ A`. -/
theorem HasErrorBoundOn.hasAmbientDistErrorBound_of_lipschitz
    {L : ℝ} (hL : IsLipschitzWith L θ) (hA : A.Nonempty)
    (h : HasErrorBoundOn θ A) : HasAmbientDistErrorBound θ A := by
  rw [hasErrorBoundOn_iff] at h
  rcases h with ⟨τ, hτ, hbound⟩
  have hL_nonneg : 0 ≤ L := hL.nonneg
  let γ : ℝ := max τ (1 + τ * L)
  have hγ : 0 < γ := lt_of_lt_of_le hτ (le_max_left _ _)
  rw [hasAmbientDistErrorBound_iff]
  refine ⟨γ, hγ, fun x ↦ ?_⟩
  rcases (zeroSet θ A).eq_empty_or_nonempty with hS_empty | hS₀
  · exfalso
    rcases hA with ⟨a₀, ha₀⟩
    have h1 := hbound a₀ ha₀
    rw [hS_empty, Metric.infEDist_empty, EReal.coe_ennreal_top, hL.coe_toReal a₀,
      ← EReal.coe_mul] at h1
    exact (EReal.coe_ne_top _) (top_unique h1)
  · have hedA_coe : (Metric.infEDist x A).toEReal = (Metric.infDist x A : EReal) :=
      (EReal.coe_ennreal_toReal (Metric.infEDist_ne_top hA)).symm
    have hpos_coe : posPartEReal θ x = ((max ((θ x).toReal) 0 : ℝ) : EReal) := by
      conv_lhs => rw [posPartEReal_apply, hL.coe_toReal x]
      rcases le_or_gt 0 ((θ x).toReal) with h0 | h0
      · rw [max_eq_left (EReal.coe_nonneg.mpr h0), max_eq_left h0]
      · rw [max_eq_right (EReal.coe_nonpos.mpr h0.le), max_eq_right h0.le, EReal.coe_zero]
    rw [infEDist_zeroSet_toEReal hS₀ x, hedA_coe, hpos_coe, ← EReal.coe_add,
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        Metric.infDist x (zeroSet θ A) ≤
          γ * (max ((θ x).toReal) 0 + Metric.infDist x A) + (1 + τ * L) * ε := by
      intro ε hε
      have hd_lt : Metric.infDist x A < Metric.infDist x A + ε := by linarith
      obtain ⟨a, haA, hadist⟩ := (Metric.infDist_lt_iff hA).mp hd_lt
      have htri : Metric.infDist x (zeroSet θ A) ≤ Metric.infDist a (zeroSet θ A) + dist x a :=
        Metric.infDist_le_infDist_add_dist
      have hd_a : Metric.infDist a (zeroSet θ A) ≤ τ * (θ a).toReal := by
        have h1 := hbound a haA
        rwa [infEDist_zeroSet_toEReal hS₀ a, hL.coe_toReal a, ← EReal.coe_mul,
          EReal.coe_le_coe_iff] at h1
      have hlip_ax : (θ a).toReal ≤ (θ x).toReal + L * dist x a := by
        have habs := hL.abs_toReal_sub_le a x
        rw [← dist_eq_norm, dist_comm] at habs
        linarith [(le_abs_self _).trans habs]
      have htx_le : (θ x).toReal ≤ max ((θ x).toReal) 0 := le_max_left _ _
      have hmax_nonneg : 0 ≤ max ((θ x).toReal) 0 := le_max_right _ _
      have hdA_nonneg : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
      have hτ_le_γ : τ ≤ γ := le_max_left _ _
      have h1τL_le_γ : 1 + τ * L ≤ γ := le_max_right _ _
      have hstep2 : (θ a).toReal ≤ max ((θ x).toReal) 0 + L * (Metric.infDist x A + ε) := by
        have hL_dist : L * dist x a ≤ L * (Metric.infDist x A + ε) :=
          mul_le_mul_of_nonneg_left hadist.le hL_nonneg
        linarith
      have hstep3 : τ * (θ a).toReal + dist x a ≤
          τ * (max ((θ x).toReal) 0 + L * (Metric.infDist x A + ε)) +
            (Metric.infDist x A + ε) := by
        have hτ_step : τ * (θ a).toReal ≤
            τ * (max ((θ x).toReal) 0 + L * (Metric.infDist x A + ε)) :=
          mul_le_mul_of_nonneg_left hstep2 hτ.le
        linarith [hadist.le]
      calc
        Metric.infDist x (zeroSet θ A)
          ≤ τ * (θ a).toReal + dist x a := by linarith
        _ ≤ τ * (max ((θ x).toReal) 0 + L * (Metric.infDist x A + ε)) +
              (Metric.infDist x A + ε) := hstep3
        _ = τ * max ((θ x).toReal) 0 + (1 + τ * L) * Metric.infDist x A + (1 + τ * L) * ε := by
              ring
        _ ≤ γ * max ((θ x).toReal) 0 + γ * Metric.infDist x A + (1 + τ * L) * ε := by nlinarith
        _ = γ * (max ((θ x).toReal) 0 + Metric.infDist x A) + (1 + τ * L) * ε := by ring
    have htend : Tendsto
        (fun n : ℕ ↦ γ * (max ((θ x).toReal) 0 + Metric.infDist x A) +
          (1 + τ * L) * (1 / ((n : ℝ) + 1)))
        atTop (𝓝 (γ * (max ((θ x).toReal) 0 + Metric.infDist x A))) := by
      have hmul : Tendsto (fun n : ℕ ↦ (1 + τ * L) * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((1 + τ * L) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + τ * L)
      rw [mul_zero] at hmul
      simpa using tendsto_const_nhds.add hmul
    exact ge_of_tendsto' htend fun n ↦ hle_eps (1 / ((n : ℝ) + 1)) (by positivity)

/-- Combined Lipschitz perturbation and ambient-distance stability theorem: if `IsLipschitzWith L θ`
holds on `X`, `A` is nonempty, and `θ` is nonnegative on `A`, then `HasErrorBoundOn θ A` implies
both `HasPerturbedErrorBound θ A` and `HasAmbientDistErrorBound θ A`. -/
theorem HasErrorBoundOn.perturbed_and_ambientDist_of_lipschitz
    {L : ℝ} (hL : IsLipschitzWith L θ) (hA : A.Nonempty) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (h : HasErrorBoundOn θ A) :
    HasPerturbedErrorBound θ A ∧ HasAmbientDistErrorBound θ A :=
  ⟨h.hasPerturbedErrorBound_of_lipschitz hL hθ_nonneg,
    h.hasAmbientDistErrorBound_of_lipschitz hL hA⟩

end StabilitySeminormed

section StabilityMetricConverses

variable {X : Type*} [PseudoMetricSpace X] {θ : X → EReal} {A : Set X}

/-- On a bounded set `A` with nonempty zero set and nonnegative `θ` on `A`, Lipschitz Hausdorff
stability of sublevel sets near `0` (`HasSublevelHausdorffStability θ A`) implies the global error
bound `HasErrorBoundOn θ A`. -/
theorem HasSublevelHausdorffStability.hasErrorBoundOn_of_isBounded
    (hA_bdd : Bornology.IsBounded A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (h : HasSublevelHausdorffStability θ A) :
    HasErrorBoundOn θ A := by
  rw [hasSublevelHausdorffStability_iff] at h
  rcases h with ⟨t₀, ht₀, β, hβ, hhd⟩
  let η : ℝ := Metric.diam A
  let τ : ℝ := max β (η / t₀)
  have hτ : 0 < τ := lt_of_lt_of_le hβ (le_max_left _ _)
  rw [hasErrorBoundOn_iff]
  refine ⟨τ, hτ, fun x hxA ↦ ?_⟩
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_mul_top_of_pos hτ]
    exact le_top
  · have hx_nonneg : 0 ≤ θ x := hθ_nonneg x hxA
    set t : ℝ := (θ x).toReal
    have ht_coe : (t : EReal) = θ x :=
      EReal.coe_toReal hx_top (ne_bot_of_le_ne_bot EReal.zero_ne_bot hx_nonneg)
    have ht_nonneg : 0 ≤ t := EReal.toReal_nonneg hx_nonneg
    rcases le_or_gt t t₀ with ht_le | ht_gt
    · have hx_sub : x ∈ sublevelSet θ A t := ⟨hxA, ht_coe.symm.le⟩
      have hed_le : Metric.infEDist x (zeroSet θ A) ≤
          Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A) := by
        rw [hausdorffEDist_eq_max_iSup_infEDist]
        exact le_trans (le_iSup₂_of_le x hx_sub le_rfl) (le_max_left _ _)
      have hβ_le_τ : β * t ≤ τ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht_nonneg
      calc
        (Metric.infEDist x (zeroSet θ A)).toEReal
          ≤ (Metric.hausdorffEDist (sublevelSet θ A t) (zeroSet θ A)).toEReal :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hed_le
        _ ≤ ((β * t : ℝ) : EReal) := hhd t ⟨ht_nonneg, ht_le⟩
        _ ≤ ((τ * t : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hβ_le_τ
        _ = (τ : EReal) * θ x := by rw [EReal.coe_mul, ht_coe]
    · exact infEDist_zeroSet_le_mul_of_ge_on_bounded hA_bdd hS₀ ht₀ hτ (le_max_right _ _) hxA
        (ht_coe ▸ EReal.coe_le_coe_iff.mpr ht_gt.le)

/-- On a compact set `A` with nonempty zero set, nonnegative `θ` on `A`, and
`LowerSemicontinuousOn θ A`, the inverse-sublevel-set error bound `HasSublevelInvErrorBound θ A`
implies the global error bound `HasErrorBoundOn θ A`. -/
theorem HasSublevelInvErrorBound.hasErrorBoundOn_of_isCompact
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A)
    (h : HasSublevelInvErrorBound θ A) : HasErrorBoundOn θ A := by
  rw [hasSublevelInvErrorBound_iff] at h
  rcases h with ⟨κ, hκ, U, hU_open, hS₀_sub_U, hU_bound⟩
  let H : Set X := A \ U
  rcases H.eq_empty_or_nonempty with hH_empty | hH_ne
  · rw [hasErrorBoundOn_iff]
    refine ⟨κ, hκ, fun x hxA ↦ ?_⟩
    have hxU : x ∈ U := by
      by_contra hx_not_U
      have hxH : x ∈ H := ⟨hxA, hx_not_U⟩
      rw [hH_empty] at hxH
      exact hxH
    have h1 := hU_bound x ⟨hxU, hxA⟩
    rwa [sublevelSet_zero_eq_zeroSet hθ_nonneg,
      infEDist_zero_sublevelInv_toEReal hxA (hθ_nonneg x hxA)] at h1
  · have hH_compact : IsCompact H := hA_compact.diff hU_open
    have hθ_lsc_H : LowerSemicontinuousOn θ H := hθ_lsc.mono sdiff_subset
    obtain ⟨x_min, hx_min_H, hmin_on⟩ := hθ_lsc_H.exists_isMinOn hH_ne hH_compact
    have hx_min_not_S₀ : x_min ∉ zeroSet θ A := fun hxS ↦ hx_min_H.2 (hS₀_sub_U hxS)
    have hm_ereal_pos : 0 < θ x_min := pos_of_mem_diff_zeroSet hθ_nonneg ⟨hx_min_H.1, hx_min_not_S₀⟩
    rcases eq_or_ne (θ x_min) ⊤ with hm_top | hm_ne_top
    · rw [hasErrorBoundOn_iff]
      refine ⟨κ, hκ, fun x hxA ↦ ?_⟩
      by_cases hxU : x ∈ U
      · have h1 := hU_bound x ⟨hxU, hxA⟩
        rwa [sublevelSet_zero_eq_zeroSet hθ_nonneg,
          infEDist_zero_sublevelInv_toEReal hxA (hθ_nonneg x hxA)] at h1
      · have hx_top : θ x = ⊤ := top_unique (hm_top ▸ hmin_on ⟨hxA, hxU⟩)
        rw [hx_top, EReal.coe_mul_top_of_pos hκ]
        exact le_top
    · set m : ℝ := (θ x_min).toReal
      have hm_coe : (m : EReal) = θ x_min := EReal.coe_toReal hm_ne_top hm_ereal_pos.ne_bot
      have hm_pos : 0 < m := EReal.coe_pos.mp (hm_coe.trans_gt hm_ereal_pos)
      let τ : ℝ := max κ (Metric.diam A / m)
      have hτ : 0 < τ := lt_of_lt_of_le hκ (le_max_left _ _)
      rw [hasErrorBoundOn_iff]
      refine ⟨τ, hτ, fun x hxA ↦ ?_⟩
      by_cases hxU : x ∈ U
      · have h1 := hU_bound x ⟨hxU, hxA⟩
        rw [sublevelSet_zero_eq_zeroSet hθ_nonneg,
          infEDist_zero_sublevelInv_toEReal hxA (hθ_nonneg x hxA)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (EReal.coe_le_coe_iff.mpr (le_max_left _ _)) (hθ_nonneg x hxA))
      · exact infEDist_zeroSet_le_mul_of_ge_on_bounded hA_compact.isBounded hS₀ hm_pos hτ
          (le_max_right _ _) hxA (hm_coe ▸ hmin_on ⟨hxA, hxU⟩)

end StabilityMetricConverses

end StabilityEquivalences

/-! ### Global, uniform local, and pointwise local error bounds on compact sets -/

section CompactLocalGlobal

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {θ : X → EReal}

/-- On a compact set `A` with nonempty zero set, nonnegative `θ` on `A`, and
`LowerSemicontinuousOn θ A`, if `θ` satisfies a pointwise local error bound at every point of
`zeroSet θ A`, then `θ` satisfies a global error bound `HasErrorBoundOn θ A`. -/
theorem HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A)
    (hlocal : ∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀) :
    HasErrorBoundOn θ A := by
  have hS₀_compact : IsCompact (zeroSet θ A) := by
    have hzero_eq : zeroSet θ A = A ∩ θ ⁻¹' Set.Iic 0 := by
      ext x
      simp only [mem_zeroSet_iff, mem_inter_iff, mem_preimage, mem_Iic]
      exact ⟨fun ⟨hxA, hx0⟩ ↦ ⟨hxA, hx0.le⟩,
        fun ⟨hxA, hx0⟩ ↦ ⟨hxA, le_antisymm hx0 (hθ_nonneg x hxA)⟩⟩
    exact hzero_eq ▸ hθ_lsc.isCompact_inter_preimage_Iic hA_compact 0
  have hex : ∀ u : zeroSet θ A, ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ A ∩ Metric.ball u.1 δ,
        (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * θ x := fun u ↦ by
    simpa only [hasLocalErrorBoundAt_iff] using hlocal u.1 u.2
  choose κx hκx δx hδx hboundx using hex
  have hcover : zeroSet θ A ⊆ ⋃ u : zeroSet θ A, Metric.ball u.1 (δx u / 2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hδx ⟨y, hy⟩))⟩
  obtain ⟨s, hs_cover⟩ :=
    hS₀_compact.elim_finite_subcover (fun u : zeroSet θ A ↦ Metric.ball u.1 (δx u / 2))
      (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    rcases hS₀ with ⟨y₀, hy₀⟩
    have hy₀_mem := hs_cover hy₀
    rw [mem_iUnion₂] at hy₀_mem
    rcases hy₀_mem with ⟨u, hu_s, -⟩
    exact ⟨u, hu_s⟩
  let δ : ℝ := s.inf' hs_ne fun u ↦ δx u / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ half_pos (hδx u)
  let κ : ℝ := s.sup' hs_ne κx
  have hκ_pos : 0 < κ := by
    rcases hs_ne with ⟨u₀, hu₀⟩
    exact (hκx u₀).trans_le (Finset.le_sup' κx hu₀)
  have hnear : ∀ x ∈ A, Metric.infDist x (zeroSet θ A) < δ →
      (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (κ : EReal) * θ x := by
    intro x hxA hd_lt
    obtain ⟨y, hyS, hydist⟩ := (Metric.infDist_lt_iff hS₀).mp hd_lt
    have hy_cov := hs_cover hyS
    rw [mem_iUnion₂] at hy_cov
    rcases hy_cov with ⟨u, hu_s, hy_ball⟩
    have hδ_le_u : δ ≤ δx u / 2 := Finset.inf'_le (fun v ↦ δx v / 2) hu_s
    have hx_ball : x ∈ Metric.ball u.1 (δx u) := by
      rw [Metric.mem_ball] at hy_ball ⊢
      have htri : dist x u.1 ≤ dist x y + dist y u.1 := dist_triangle x y u.1
      linarith
    have h1 := hboundx u x ⟨hxA, hx_ball⟩
    have hκu_le : (κx u : EReal) ≤ (κ : EReal) :=
      EReal.coe_le_coe_iff.mpr (Finset.le_sup' κx hu_s)
    exact h1.trans (mul_le_mul_of_nonneg_right hκu_le (hθ_nonneg x hxA))
  let H : Set X := {x ∈ A | δ ≤ Metric.infDist x (zeroSet θ A)}
  rcases H.eq_empty_or_nonempty with hH_empty | hH_ne
  · rw [hasErrorBoundOn_iff]
    refine ⟨κ, hκ_pos, fun x hxA ↦ hnear x hxA ?_⟩
    by_contra! hd_ge
    have hxH : x ∈ H := ⟨hxA, hd_ge⟩
    rw [hH_empty] at hxH
    exact hxH
  · have hH_closed_rel : IsClosed {x : X | δ ≤ Metric.infDist x (zeroSet θ A)} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt (zeroSet θ A))
    have hH_compact : IsCompact H := hA_compact.inter_right hH_closed_rel
    have hθ_lsc_H : LowerSemicontinuousOn θ H := hθ_lsc.mono fun _ hx ↦ hx.1
    obtain ⟨x_min, hx_min_H, hmin_on⟩ := hθ_lsc_H.exists_isMinOn hH_ne hH_compact
    have hx_min_not_S₀ : x_min ∉ zeroSet θ A := by
      intro hxS
      have hd0 : Metric.infDist x_min (zeroSet θ A) = 0 := Metric.infDist_zero_of_mem hxS
      linarith [hx_min_H.2]
    have hm_ereal_pos : 0 < θ x_min :=
      pos_of_mem_diff_zeroSet hθ_nonneg ⟨hx_min_H.1, hx_min_not_S₀⟩
    rcases eq_or_ne (θ x_min) ⊤ with hm_top | hm_ne_top
    · rw [hasErrorBoundOn_iff]
      refine ⟨κ, hκ_pos, fun x hxA ↦ ?_⟩
      rcases lt_or_ge (Metric.infDist x (zeroSet θ A)) δ with hd_lt | hd_ge
      · exact hnear x hxA hd_lt
      · have hx_top : θ x = ⊤ := top_unique (hm_top ▸ hmin_on ⟨hxA, hd_ge⟩)
        rw [hx_top, EReal.coe_mul_top_of_pos hκ_pos]
        exact le_top
    · set m : ℝ := (θ x_min).toReal
      have hm_coe : (m : EReal) = θ x_min := EReal.coe_toReal hm_ne_top hm_ereal_pos.ne_bot
      have hm_pos : 0 < m := EReal.coe_pos.mp (hm_coe.trans_gt hm_ereal_pos)
      let τ : ℝ := max κ (Metric.diam A / m)
      have hτ_pos : 0 < τ := lt_of_lt_of_le hκ_pos (le_max_left _ _)
      rw [hasErrorBoundOn_iff]
      refine ⟨τ, hτ_pos, fun x hxA ↦ ?_⟩
      rcases lt_or_ge (Metric.infDist x (zeroSet θ A)) δ with hd_lt | hd_ge
      · exact (hnear x hxA hd_lt).trans (mul_le_mul_of_nonneg_right
          (EReal.coe_le_coe_iff.mpr (le_max_left _ _)) (hθ_nonneg x hxA))
      · exact infEDist_zeroSet_le_mul_of_ge_on_bounded hA_compact.isBounded hS₀ hm_pos hτ_pos
          (le_max_right _ _) hxA (hm_coe ▸ hmin_on ⟨hxA, hd_ge⟩)

/-- Equivalence between `HasErrorBoundOn θ A` and `HasUniformLocalErrorBound θ A` on a compact set
`A` for a nonnegative lower semicontinuous function `θ` with nonempty zero set. -/
theorem hasErrorBoundOn_iff_hasUniformLocalErrorBound_of_isCompact
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ HasUniformLocalErrorBound θ A :=
  ⟨HasErrorBoundOn.hasUniformLocalErrorBound, fun h ↦
    HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact hA_compact hS₀ hθ_nonneg hθ_lsc
      fun _ hx₀ ↦ h.hasLocalErrorBoundAt hx₀⟩

/-- Equivalence between `HasErrorBoundOn θ A` and pointwise local error bounds
`∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀` on a compact set `A` for a nonnegative lower
semicontinuous function `θ` with nonempty zero set. -/
theorem hasErrorBoundOn_iff_forall_hasLocalErrorBoundAt_of_isCompact
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasErrorBoundOn θ A ↔ ∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀ :=
  ⟨fun h _ hx₀ ↦ h.hasUniformLocalErrorBound.hasLocalErrorBoundAt hx₀,
    HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact hA_compact hS₀ hθ_nonneg hθ_lsc⟩

/-- Equivalence between `HasUniformLocalErrorBound θ A` and pointwise local error bounds
`∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀` on a compact set `A` for a nonnegative lower
semicontinuous function `θ` with nonempty zero set. -/
theorem hasUniformLocalErrorBound_iff_forall_hasLocalErrorBoundAt_of_isCompact
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    HasUniformLocalErrorBound θ A ↔ ∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀ :=
  ⟨fun h _ hx₀ ↦ h.hasLocalErrorBoundAt hx₀, fun h ↦
    (HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact hA_compact hS₀ hθ_nonneg hθ_lsc
      h).hasUniformLocalErrorBound⟩

/-- **Three-way equivalence of global, uniform local, and pointwise local error bounds on compact
sets**: for a nonnegative extended-real function `θ` with nonempty zero set `zeroSet θ A` that is
lower semicontinuous on a compact set `A`, the global error bound, uniform local error bound, and
pointwise local error bound at every point of `zeroSet θ A` are pairwise equivalent. -/
theorem local_global_errorBound_compact_tfae
    (hA_compact : IsCompact A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hθ_lsc : LowerSemicontinuousOn θ A) :
    List.TFAE [
      HasErrorBoundOn θ A,
      HasUniformLocalErrorBound θ A,
      ∀ x₀ ∈ zeroSet θ A, HasLocalErrorBoundAt θ A x₀] := by
  tfae_have 1 → 2 := HasErrorBoundOn.hasUniformLocalErrorBound
  tfae_have 2 → 3 := fun h _ hx₀ ↦ h.hasLocalErrorBoundAt hx₀
  tfae_have 3 → 1 :=
    HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact hA_compact hS₀ hθ_nonneg hθ_lsc
  tfae_finish

end CompactLocalGlobal

end Papers.arxiv_2607_29004
