module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Jasper, Xianfu Wang, "On a
   Non-Prox-Regularity Example by Rockafellar and Wets", arXiv:2609.23279,
   https://arxiv.org/abs/2609.23279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Preliminaries on Set-Valued Mappings, Moreau Envelopes, and Proximal Mappings

Fundamental definitions and variational-analysis properties used throughout the formalization of
Jasper and Wang (2026), built directly on `TauCeti.moreauYosida`, `TauCeti.moreauYosidaResolvent`,
`VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`,
`VariationalAnalysis.IsProxRegularAtFor`, `VariationalAnalysis.IsProxRegularAt`, and
`Dynamics.IsOuterSemicontinuousAt`.

## Main declarations

- `Papers.arxiv_2609_23279.IsMonotoneSetValued`,
  `Papers.arxiv_2609_23279.IsLocallyBoundedSetValued`,
  `Papers.arxiv_2609_23279.setValuedLimsup`,
  `Papers.arxiv_2609_23279.setValuedLiminf`,
  `Papers.arxiv_2609_23279.IsInnerSemicontinuousAt`,
  `Papers.arxiv_2609_23279.IsContinuousSetValuedAt`,
  `Papers.arxiv_2609_23279.IsLipschitzSetValuedOn`,
  `Papers.arxiv_2609_23279.IsProxBounded`,
  `Papers.arxiv_2609_23279.proxBoundedThreshold`.
- `Papers.arxiv_2609_23279.isMonotoneSetValued_moreauYosidaResolvent`,
  `Papers.arxiv_2609_23279.moreauYosidaResolvent_nonempty_of_isProxBounded`,
  `Papers.arxiv_2609_23279.isCompact_moreauYosidaResolvent_of_isProxBounded`,
  `Papers.arxiv_2609_23279.continuousOn_toReal_moreauYosida`,
  `Papers.arxiv_2609_23279.tendsto_moreauYosida_nhdsGT_zero`,
  `Papers.arxiv_2609_23279.moreauYosidaResolvent_nonempty_of_bddBelow`,
  `Papers.arxiv_2609_23279.isOuterSemicontinuousAt_moreauYosidaResolvent_of_lowerSemicontinuous`,
  `Papers.arxiv_2609_23279.isLocallyBoundedSetValued_moreauYosidaResolvent_of_isProxBounded`,
  `Papers.arxiv_2609_23279.isOuterSemicontinuousAt_moreauYosidaResolvent`,
  `Papers.arxiv_2609_23279.isLocallyBoundedSetValued_moreauYosidaResolvent`.
- `Papers.arxiv_2609_23279.innerFrechetSubdiff_eq_singleton_of_hasFDerivAt`,
  `Papers.arxiv_2609_23279.hasDerivAt_innerFrechetSubdiff_coe_eq_singleton`,
  `Papers.arxiv_2609_23279.exists_unique_mem_of_isMonotone_of_isLipschitzOn`,
  `Papers.arxiv_2609_23279.exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn`.

## Source correspondence

Anchored to Section 2 of `main.tex`
(`arXiv:2609.23279`):

- Fact 2.3: `innerFrechetSubdiff_eq_singleton_of_hasFDerivAt`,
  `hasDerivAt_innerFrechetSubdiff_coe_eq_singleton`.
- Definition 2.5: `IsProxBounded`, `proxBoundedThreshold`.
- Fact 2.6: `moreauYosidaResolvent_nonempty_of_isProxBounded`,
  `isCompact_moreauYosidaResolvent_of_isProxBounded`,
  `moreauYosida_ne_bot_of_lt_proxBoundedThreshold`,
  `moreauYosida_ne_top_of_isProperPotential`,
  `continuousOn_toReal_moreauYosida`,
  `tendsto_moreauYosida_nhdsGT_zero`,
  `moreauYosidaResolvent_nonempty_of_bddBelow`.
- Definition 2.7: `IsMonotoneSetValued`.
- Fact 2.8: `isMonotoneSetValued_moreauYosidaResolvent`.
- Definition 2.9: `IsLocallyBoundedSetValued`.
- Definition 2.10: `setValuedLimsup`, `setValuedLiminf`, `IsInnerSemicontinuousAt`,
  `IsContinuousSetValuedAt`.
- Fact 2.11: `forall_isOuterSemicontinuousAt_iff_isClosed_graph`.
- Fact 2.12: `isOuterSemicontinuousAt_moreauYosidaResolvent_of_lowerSemicontinuous`,
  `isLocallyBoundedSetValued_moreauYosidaResolvent_of_isProxBounded`,
  `isOuterSemicontinuousAt_moreauYosidaResolvent`,
  `isLocallyBoundedSetValued_moreauYosidaResolvent`.
- Definition 2.13, Lemma 2.14, Corollary 2.15:
  `IsLipschitzSetValuedOn`, `exists_unique_mem_of_isMonotone_of_isLipschitzOn`,
  `exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2609_23279

/-! ### Set-Valued Mappings: Monotonicity, Local Boundedness, Semicontinuity, and Lipschitzness -/

section SetValuedDefs

/-- A set-valued mapping `S : H → Set H` on a real inner product space is *monotone* if
`⟪y₁ - y₀, x₁ - x₀⟫_ℝ ≥ 0` whenever `y₀ ∈ S x₀` and `y₁ ∈ S x₁`. -/
@[expose] def IsMonotoneSetValued {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H → Set H) : Prop :=
  ∀ ⦃x₀ x₁ : H⦄ ⦃y₀ y₁ : H⦄, y₀ ∈ S x₀ → y₁ ∈ S x₁ → 0 ≤ ⟪y₁ - y₀, x₁ - x₀⟫_ℝ

/-- Definitional unfolding of `IsMonotoneSetValued`. -/
theorem isMonotoneSetValued_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H → Set H) :
    IsMonotoneSetValued S =
      (∀ ⦃x₀ x₁ : H⦄ ⦃y₀ y₁ : H⦄, y₀ ∈ S x₀ → y₁ ∈ S x₁ → 0 ≤ ⟪y₁ - y₀, x₁ - x₀⟫_ℝ) := rfl

/-- Logical characterization of `IsMonotoneSetValued`. -/
@[simp, grind =] theorem isMonotoneSetValued_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : H → Set H} :
    IsMonotoneSetValued S ↔
      ∀ ⦃x₀ x₁ : H⦄ ⦃y₀ y₁ : H⦄, y₀ ∈ S x₀ → y₁ ∈ S x₁ → 0 ≤ ⟪y₁ - y₀, x₁ - x₀⟫_ℝ := Iff.rfl

/-- A set-valued mapping `S : E → Set F` is *locally bounded* if every sequence `u ν ∈ S (x ν)`
along a bounded sequence `x` is bounded. -/
@[expose] def IsLocallyBoundedSetValued {E F : Type*} [Bornology E] [Bornology F] (S : E → Set F) :
    Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃u : ℕ → F⦄,
    Bornology.IsBounded (Set.range x) → (∀ ν, u ν ∈ S (x ν)) → Bornology.IsBounded (Set.range u)

/-- Definitional unfolding of `IsLocallyBoundedSetValued`. -/
theorem isLocallyBoundedSetValued_def {E F : Type*} [Bornology E] [Bornology F] (S : E → Set F) :
    IsLocallyBoundedSetValued S =
      (∀ ⦃x : ℕ → E⦄ ⦃u : ℕ → F⦄,
        Bornology.IsBounded (Set.range x) → (∀ ν, u ν ∈ S (x ν)) →
          Bornology.IsBounded (Set.range u)) := rfl

/-- Logical characterization of `IsLocallyBoundedSetValued`. -/
@[simp, grind =] theorem isLocallyBoundedSetValued_iff {E F : Type*} [Bornology E] [Bornology F]
    {S : E → Set F} :
    IsLocallyBoundedSetValued S ↔
      ∀ ⦃x : ℕ → E⦄ ⦃u : ℕ → F⦄,
        Bornology.IsBounded (Set.range x) → (∀ ν, u ν ∈ S (x ν)) →
          Bornology.IsBounded (Set.range u) := Iff.rfl

/-- The sequential outer limit `\limsup_{x → xBar} S(x)` of a set-valued mapping `S : E → Set F`. -/
@[expose] def setValuedLimsup {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) : Set F :=
  {u | ∃ (x : ℕ → E) (v : ℕ → F),
    Tendsto x atTop (𝓝 xBar) ∧ Tendsto v atTop (𝓝 u) ∧ ∀ ν, v ν ∈ S (x ν)}

/-- Membership characterization for `setValuedLimsup`. -/
@[simp, grind =] theorem mem_setValuedLimsup_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} {xBar : E} {u : F} :
    u ∈ setValuedLimsup S xBar ↔
      ∃ (x : ℕ → E) (v : ℕ → F),
        Tendsto x atTop (𝓝 xBar) ∧ Tendsto v atTop (𝓝 u) ∧ ∀ ν, v ν ∈ S (x ν) := Iff.rfl

/-- Outer semicontinuity at `xBar` (`Dynamics.IsOuterSemicontinuousAt`) is equivalent to
`setValuedLimsup S xBar ⊆ S xBar`. -/
theorem isOuterSemicontinuousAt_iff_limsup_subset {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} {xBar : E} :
    Dynamics.IsOuterSemicontinuousAt S xBar ↔ setValuedLimsup S xBar ⊆ S xBar := by
  refine ⟨fun h u ⟨x, v, hx, hv, hmem⟩ ↦ h hx hmem hv,
    fun h _ _ _ hx hmem hv ↦ h ⟨_, _, hx, hv, hmem⟩⟩

/-- Everywhere outer semicontinuity is equivalent to closedness of the graph
`{(x, y) | y ∈ S x}` in first-countable topological spaces (Rockafellar–Wets, Theorem 5.7(a)). -/
theorem forall_isOuterSemicontinuousAt_iff_isClosed_graph {E F : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [TopologicalSpace F] [FirstCountableTopology F]
    {S : E → Set F} :
    (∀ x : E, Dynamics.IsOuterSemicontinuousAt S x) ↔ IsClosed {p : E × F | p.2 ∈ S p.1} := by
  have h := Dynamics.isOuterSemicontinuousOn_iff_isClosed_graph (M := S) isClosed_univ
  simpa [Dynamics.isOuterSemicontinuousOn_iff,
    Dynamics.isOuterSemicontinuousWithinAt_univ_iff] using h

/-- The sequential inner limit `\liminf_{x → xBar} S(x)` of a set-valued mapping `S : E → Set F`:
those `u` such that for every sequence `x ν → xBar`, there exist `N ∈ 𝓝_∞` (i.e., `∀ᶠ ν, ν ∈ N`)
and `v ν ∈ S (x ν)` for `ν ∈ N` converging to `u`. -/
@[expose] def setValuedLiminf {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) : Set F :=
  {u | ∀ (x : ℕ → E), Tendsto x atTop (𝓝 xBar) →
    ∃ (N : Set ℕ) (v : ℕ → F),
      (∀ᶠ ν in atTop, ν ∈ N) ∧ (∀ ν ∈ N, v ν ∈ S (x ν)) ∧ Tendsto v atTop (𝓝 u)}

/-- Membership characterization for `setValuedLiminf`. -/
@[simp, grind =] theorem mem_setValuedLiminf_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} {xBar : E} {u : F} :
    u ∈ setValuedLiminf S xBar ↔
      ∀ (x : ℕ → E), Tendsto x atTop (𝓝 xBar) →
        ∃ (N : Set ℕ) (v : ℕ → F),
          (∀ᶠ ν in atTop, ν ∈ N) ∧ (∀ ν ∈ N, v ν ∈ S (x ν)) ∧ Tendsto v atTop (𝓝 u) := Iff.rfl

/-- A set-valued mapping `S : E → Set F` is *inner semicontinuous at `xBar`* if
`S xBar ⊆ setValuedLiminf S xBar`. -/
@[expose] def IsInnerSemicontinuousAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) : Prop :=
  S xBar ⊆ setValuedLiminf S xBar

/-- Definitional unfolding of `IsInnerSemicontinuousAt`. -/
theorem isInnerSemicontinuousAt_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) :
    IsInnerSemicontinuousAt S xBar = (S xBar ⊆ setValuedLiminf S xBar) := rfl

/-- Logical characterization of `IsInnerSemicontinuousAt`. -/
@[simp, grind =] theorem isInnerSemicontinuousAt_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} {xBar : E} :
    IsInnerSemicontinuousAt S xBar ↔ S xBar ⊆ setValuedLiminf S xBar := Iff.rfl

/-- A set-valued mapping `S : E → Set F` is *continuous at `xBar`* if it is both outer and inner
semicontinuous at `xBar`. -/
@[expose] def IsContinuousSetValuedAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) : Prop :=
  Dynamics.IsOuterSemicontinuousAt S xBar ∧ IsInnerSemicontinuousAt S xBar

/-- Definitional unfolding of `IsContinuousSetValuedAt`. -/
theorem isContinuousSetValuedAt_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) (xBar : E) :
    IsContinuousSetValuedAt S xBar =
      (Dynamics.IsOuterSemicontinuousAt S xBar ∧ IsInnerSemicontinuousAt S xBar) := rfl

/-- Logical characterization of `IsContinuousSetValuedAt`. -/
@[simp, grind =] theorem isContinuousSetValuedAt_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} {xBar : E} :
    IsContinuousSetValuedAt S xBar ↔
      Dynamics.IsOuterSemicontinuousAt S xBar ∧ IsInnerSemicontinuousAt S xBar := Iff.rfl

/-- A set-valued mapping `S : H → Set H` is *Lipschitz continuous on `X`* if for every `x ∈ X`,
`S x` is nonempty and closed, and there exists `κ > 0` such that
`S x' ⊆ S x + (κ * ‖x' - x‖) • Metric.ball 0 1` for all `x, x' ∈ X`. -/
@[expose] def IsLipschitzSetValuedOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : H → Set H) (X : Set H) : Prop :=
  (∀ x ∈ X, (S x).Nonempty ∧ IsClosed (S x)) ∧
    ∃ κ > (0 : ℝ), ∀ x ∈ X, ∀ x' ∈ X, S x' ⊆ S x + (κ * ‖x' - x‖) • Metric.ball 0 1

/-- Definitional unfolding of `IsLipschitzSetValuedOn`. -/
theorem isLipschitzSetValuedOn_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : H → Set H) (X : Set H) :
    IsLipschitzSetValuedOn S X =
      ((∀ x ∈ X, (S x).Nonempty ∧ IsClosed (S x)) ∧
        ∃ κ > (0 : ℝ), ∀ x ∈ X, ∀ x' ∈ X, S x' ⊆ S x + (κ * ‖x' - x‖) • Metric.ball 0 1) := rfl

/-- Logical characterization of `IsLipschitzSetValuedOn`. -/
@[simp, grind =] theorem isLipschitzSetValuedOn_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {S : H → Set H} {X : Set H} :
    IsLipschitzSetValuedOn S X ↔
      (∀ x ∈ X, (S x).Nonempty ∧ IsClosed (S x)) ∧
        ∃ κ > (0 : ℝ), ∀ x ∈ X, ∀ x' ∈ X, S x' ⊆ S x + (κ * ‖x' - x‖) • Metric.ball 0 1 := Iff.rfl

/-- Restriction of set-valued Lipschitz continuity to a subset. -/
theorem IsLipschitzSetValuedOn.mono {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : H → Set H} {X Y : Set H} (hS : IsLipschitzSetValuedOn S Y) (hXY : X ⊆ Y) :
    IsLipschitzSetValuedOn S X :=
  ⟨fun x hx ↦ hS.1 x (hXY hx),
    let ⟨κ, hκ, hlip⟩ := hS.2
    ⟨κ, hκ, fun x hx x' hx' ↦ hlip x (hXY hx) x' (hXY hx')⟩⟩

end SetValuedDefs

/-! ### Prox-Boundedness and Properties of Moreau Envelopes / Proximal Mappings -/

section ProximalProperties

/-- A function `φ : X → EReal` is *prox-bounded* if there exist `τ : ℝ≥0` with `0 < τ` and
`x : X` such that `TauCeti.moreauYosida φ τ x ≠ ⊥` (Definition 2.5). -/
@[expose] def IsProxBounded {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ x : X, TauCeti.moreauYosida φ τ x ≠ ⊥

/-- Definitional unfolding of `IsProxBounded`. -/
theorem isProxBounded_def {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) :
    IsProxBounded φ =
      (∃ τ : ℝ≥0, 0 < τ ∧ ∃ x : X, TauCeti.moreauYosida φ τ x ≠ ⊥) := rfl

/-- Logical characterization of `IsProxBounded`. -/
@[simp, grind =] theorem isProxBounded_iff {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} :
    IsProxBounded φ ↔
      ∃ τ : ℝ≥0, 0 < τ ∧ ∃ x : X, TauCeti.moreauYosida φ τ x ≠ ⊥ := Iff.rfl

/-- The *threshold of prox-boundedness* `λ_φ` of `φ : X → EReal` (Definition 2.5): the supremum
in `ℝ≥0∞` of all `τ > 0` for which `TauCeti.moreauYosida φ τ x ≠ ⊥` for some `x : X`. -/
@[expose] noncomputable def proxBoundedThreshold {X : Type*} [PseudoEMetricSpace X]
    (φ : X → EReal) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ |
    ∃ τ : ℝ≥0, (τ : ℝ≥0∞) = t ∧ 0 < τ ∧ ∃ x : X, TauCeti.moreauYosida φ τ x ≠ ⊥}

/-- Definitional unfolding of `proxBoundedThreshold`. -/
theorem proxBoundedThreshold_def {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) :
    proxBoundedThreshold φ =
      sSup {t : ℝ≥0∞ |
        ∃ τ : ℝ≥0, (τ : ℝ≥0∞) = t ∧ 0 < τ ∧ ∃ x : X, TauCeti.moreauYosida φ τ x ≠ ⊥} := rfl

/-- A function is prox-bounded iff its threshold of prox-boundedness is positive. -/
theorem isProxBounded_iff_pos_proxBoundedThreshold {X : Type*} [PseudoEMetricSpace X]
    {φ : X → EReal} :
    IsProxBounded φ ↔ 0 < proxBoundedThreshold φ := by
  rw [proxBoundedThreshold, lt_sSup_iff]
  constructor
  · rintro ⟨τ, hτ, x, hx⟩
    exact ⟨(τ : ℝ≥0∞), ⟨τ, rfl, hτ, x, hx⟩, ENNReal.coe_pos.2 hτ⟩
  · rintro ⟨t, ⟨τ, rfl, hτ, x, hx⟩, _⟩
    exact ⟨τ, hτ, x, hx⟩

/-- Below `proxBoundedThreshold φ`, there exists a strictly larger `τ₀` witnessing
`TauCeti.moreauYosida φ τ₀ x₀ ≠ ⊥`. -/
theorem exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold {X : Type*}
    [PseudoEMetricSpace X] {φ : X → EReal} {τ : ℝ≥0}
    (hτ : (τ : ℝ≥0∞) < proxBoundedThreshold φ) :
    ∃ τ₀ : ℝ≥0, τ < τ₀ ∧ ∃ x₀ : X, TauCeti.moreauYosida φ τ₀ x₀ ≠ ⊥ := by
  obtain ⟨t, ⟨τ₀, rfl, _, x₀, hx₀⟩, ht⟩ := lt_sSup_iff.1 hτ
  exact ⟨τ₀, ENNReal.coe_lt_coe.1 ht, x₀, hx₀⟩

/-- A function bounded below by a real constant is prox-bounded with threshold `⊤`. -/
theorem proxBoundedThreshold_eq_top_of_bddBelow {X : Type*} [PseudoEMetricSpace X]
    [Nonempty X] {φ : X → EReal} {c : ℝ} (hc : ∀ z : X, (c : EReal) ≤ φ z) :
    proxBoundedThreshold φ = ⊤ := by
  rw [proxBoundedThreshold, sSup_eq_top]
  intro w hw
  let τ : ℝ≥0 := w.toNNReal
  let τ' : ℝ≥0 := τ + 1
  refine ⟨(τ' : ℝ≥0∞), ⟨τ', rfl, by positivity,
    Classical.arbitrary X, fun hbot ↦ ?_⟩, ?_⟩
  · have hle : (c : EReal) ≤ TauCeti.moreauYosida φ τ' (Classical.arbitrary X) :=
      TauCeti.le_moreauYosida_iff.2 fun y _ ↦
        (hc y).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot c hle
  · rw [← ENNReal.coe_toNNReal hw.ne]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right τ zero_lt_one)

private lemma sq_dist_mul_le_of_mem_moreauYosidaResolvent {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {τ_lo τ' τ_hi τ₂ τ₁ : ℝ≥0} (hlo : 0 < τ_lo) (hlo_le : τ_lo ≤ τ') (hle_hi : τ' ≤ τ_hi)
    (hhi_lt : τ_hi < τ₂) (h₂₁ : τ₂ < τ₁) {x₀ x z₀ u : X} {A D : ℝ}
    (hA : TauCeti.moreauYosida φ τ₁ x₀ = (A : EReal)) (hz₀ : φ z₀ ≠ ⊤)
    (hD : 0 ≤ D) (hxD : dist x x₀ ≤ D)
    (hu : u ∈ TauCeti.moreauYosidaResolvent φ τ' x) :
    dist x u ^ 2 * (1 / (2 * (τ_hi : ℝ)) - 1 / (2 * (τ₂ : ℝ))) ≤
      ((φ z₀).toReal + (D + dist x₀ z₀) ^ 2 / (2 * (τ_lo : ℝ))) -
        (A - D ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ)))) := by
  have hτ' : 0 < τ' := hlo.trans_le hlo_le
  have hτ'_pos : (0 : ℝ) < (τ' : ℝ) := NNReal.coe_pos.2 hτ'
  have hτ₂_pos : (0 : ℝ) < (τ₂ : ℝ) := NNReal.coe_pos.2 (hτ'.trans (hle_hi.trans_lt hhi_lt))
  have hφu_bot : φ u ≠ ⊥ := hφ.ne_bot u
  have hopt_z₀ := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ' hu z₀
  have hφu_top : φ u ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe, top_le_iff] at hopt_z₀
    rcases EReal.add_eq_top_iff.1 hopt_z₀ with ⟨htopz, _⟩ | ⟨_, hcoetop⟩
    · exact hz₀ htopz
    · exact absurd hcoetop (EReal.coe_ne_top _)
  rw [← EReal.coe_toReal hφu_top hφu_bot, ← EReal.coe_add,
    ← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt_z₀
  have hlow_my : ((A - D ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ))) : ℝ) : EReal) ≤
      TauCeti.moreauYosida φ τ₂ x := by
    have hed : edist x x₀ ≤ ENNReal.ofReal D := by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hxD
    simpa [NNReal.coe_sub h₂₁.le] using TauCeti.coe_sub_div_le_moreauYosida h₂₁ hA hD hed
  have hmy_le : TauCeti.moreauYosida φ τ₂ x ≤
      (( (φ u).toReal + dist x u ^ 2 / (2 * (τ₂ : ℝ)) : ℝ) : EReal) := by
    have h1 := TauCeti.moreauYosida_le φ τ₂ (x := x) (y := u) (edist_ne_top x u)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (hτ'.trans (hle_hi.trans_lt hhi_lt)) x u,
      ← EReal.coe_toReal hφu_top hφu_bot, ← EReal.coe_add] at h1
    exact h1
  have hlow_real : A - D ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ))) ≤
      (φ u).toReal + dist x u ^ 2 / (2 * (τ₂ : ℝ)) :=
    EReal.coe_le_coe_iff.1 (hlow_my.trans hmy_le)
  have hxz₀_le : dist x z₀ ≤ D + dist x₀ z₀ :=
    (dist_triangle x x₀ z₀).trans (add_le_add_left hxD _)
  have hpen_z₀ : dist x z₀ ^ 2 / (2 * (τ' : ℝ)) ≤ (D + dist x₀ z₀) ^ 2 / (2 * (τ_lo : ℝ)) := by
    have hsq : dist x z₀ ^ 2 ≤ (D + dist x₀ z₀) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg hD dist_nonneg)]
        exact hxz₀_le)
    have hden : (2 : ℝ) * (τ_lo : ℝ) ≤ 2 * (τ' : ℝ) := by
      have : (τ_lo : ℝ) ≤ (τ' : ℝ) := NNReal.coe_le_coe.2 hlo_le
      linarith
    have hden_lo : (0 : ℝ) < 2 * (τ_lo : ℝ) := by
      have := NNReal.coe_pos.2 hlo
      positivity
    exact div_le_div₀ (by positivity) hsq hden_lo hden
  have hdiff_le : dist x u ^ 2 * (1 / (2 * (τ' : ℝ)) - 1 / (2 * (τ₂ : ℝ))) ≤
      ((φ z₀).toReal + (D + dist x₀ z₀) ^ 2 / (2 * (τ_lo : ℝ))) -
        (A - D ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ)))) := by
    have h1 : dist x u ^ 2 / (2 * (τ' : ℝ)) - dist x u ^ 2 / (2 * (τ₂ : ℝ)) =
        dist x u ^ 2 * (1 / (2 * (τ' : ℝ)) - 1 / (2 * (τ₂ : ℝ))) := by ring
    linarith
  have hcoeff : 1 / (2 * (τ_hi : ℝ)) - 1 / (2 * (τ₂ : ℝ)) ≤
      1 / (2 * (τ' : ℝ)) - 1 / (2 * (τ₂ : ℝ)) := by
    have hle' : (τ' : ℝ) ≤ (τ_hi : ℝ) := NNReal.coe_le_coe.2 hle_hi
    have h1 : 1 / (2 * (τ_hi : ℝ)) ≤ 1 / (2 * (τ' : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)).trans hdiff_le

/-- **Finiteness below the threshold** (Rockafellar–Wets, Theorem 1.25): for any `τ` below
`proxBoundedThreshold φ`, `TauCeti.moreauYosida φ τ x ≠ ⊥`. -/
theorem moreauYosida_ne_bot_of_lt_proxBoundedThreshold {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {τ : ℝ≥0} (hτ_lt : (τ : ℝ≥0∞) < proxBoundedThreshold φ) (x : X) :
    TauCeti.moreauYosida φ τ x ≠ ⊥ := by
  obtain ⟨τ₀, hττ₀, x₀, hx₀⟩ := exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold hτ_lt
  exact TauCeti.moreauYosida_ne_bot_of_lt hττ₀ (edist_ne_top x x₀) hx₀

/-- **Upper finiteness** (Rockafellar–Wets, Theorem 1.25): for a proper potential `φ` and `τ > 0`,
`TauCeti.moreauYosida φ τ x ≠ ⊤`. -/
theorem moreauYosida_ne_top_of_isProperPotential {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : X) :
    TauCeti.moreauYosida φ τ x ≠ ⊤ :=
  VariationalAnalysis.moreauYosida_ne_top hφ hτ x

/-- **Nonemptiness of the proximal mapping** (Rockafellar–Wets, Theorem 1.25): for a lower
semicontinuous function `φ : X → EReal` on a proper metric space and `τ < proxBoundedThreshold φ`,
`TauCeti.moreauYosidaResolvent φ τ x` is nonempty for every `x : X`. -/
theorem moreauYosidaResolvent_nonempty_of_isProxBounded {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0}
    (hτ_lt : (τ : ℝ≥0∞) < proxBoundedThreshold φ) (x : X) :
    (TauCeti.moreauYosidaResolvent φ τ x).Nonempty := by
  obtain ⟨τ₀, hττ₀, x₀, hx₀⟩ := exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold hτ_lt
  exact TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous hlsc hττ₀ hx₀

private lemma lt_midpoint_nnreal {a b : ℝ≥0} (hab : a < b) : a < (a + b) / 2 := by
  rw [← NNReal.coe_lt_coe]
  have : (a : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 hab
  change (a : ℝ) < ((a : ℝ) + (b : ℝ)) / 2
  linarith

private lemma midpoint_nnreal_lt {a b : ℝ≥0} (hab : a < b) : (a + b) / 2 < b := by
  rw [← NNReal.coe_lt_coe]
  have : (a : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.2 hab
  change ((a : ℝ) + (b : ℝ)) / 2 < (b : ℝ)
  linarith

private lemma ereal_exists_between {a b : EReal} (hab : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe s => exact ⟨s - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (sub_one_lt s)⟩
    | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  | coe a₀ =>
    induction b using EReal.rec with
    | bot => exact absurd hab not_lt_bot
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hab
      obtain ⟨r, hr1, hr2⟩ := exists_between hab
      exact ⟨r, EReal.coe_lt_coe_iff.2 hr1, EReal.coe_lt_coe_iff.2 hr2⟩
    | top => exact ⟨a₀ + 1, EReal.coe_lt_coe_iff.2 (lt_add_one a₀), EReal.coe_lt_top _⟩
  | top => exact absurd hab not_top_lt

private lemma le_liminf_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {xs : ℕ → X} {x : X} (hxs : Tendsto xs atTop (𝓝 x)) :
    φ x ≤ liminf (fun n ↦ φ (xs n)) atTop := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, har, hrx⟩ := ereal_exists_between ha
  have hev : ∀ᶠ n in atTop, (r : EReal) ≤ φ (xs n) :=
    ((hlsc.lowerSemicontinuousAt x) (r : EReal) hrx).filter_mono hxs |>.mono fun _ h ↦ h.le
  exact har.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)

/-- **Compactness of the proximal mapping values** (Rockafellar–Wets, Theorem 1.25): for a proper,
lower semicontinuous function `φ : X → EReal` on a proper metric space and
`0 < τ < proxBoundedThreshold φ`, `TauCeti.moreauYosidaResolvent φ τ x` is compact for every
`x : X`. -/
theorem isCompact_moreauYosidaResolvent_of_isProxBounded {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ)
    (hτ_lt : (τ : ℝ≥0∞) < proxBoundedThreshold φ) (x : X) :
    IsCompact (TauCeti.moreauYosidaResolvent φ τ x) := by
  have hclosed : IsClosed (TauCeti.moreauYosidaResolvent φ τ x) := by
    refine IsSeqClosed.isClosed fun ys y hmem hys ↦ ?_
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida]
    refine ⟨edist_ne_top x y, le_antisymm ?_ (TauCeti.moreauYosida_le φ τ (edist_ne_top x y))⟩
    have hd : edist x y ≤ liminf (fun n ↦ edist x (ys n)) atTop := by
      have htend : Tendsto (fun n ↦ edist x (ys n)) atTop (𝓝 (edist x y)) :=
        continuous_const.edist continuous_id |>.continuousAt.tendsto.comp hys
      exact le_of_eq htend.liminf_eq.symm
    have hφ_lim : φ y ≤ liminf (fun n ↦ φ (ys n)) atTop :=
      le_liminf_of_lowerSemicontinuous hlsc hys
    have hlim := TauCeti.le_liminf_apply_add_edist_sq_div (τ := τ) hd hφ_lim
    have hconst : (fun n ↦ φ (ys n) + (edist x (ys n) ^ 2 / (2 * τ) : ℝ≥0∞)) =
        fun _ ↦ TauCeti.moreauYosida φ τ x := by
      ext n
      exact (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 (hmem n)).2
    rw [hconst, liminf_const] at hlim
    exact hlim
  obtain ⟨τ₀, hττ₀, x₀, hx₀⟩ := exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold hτ_lt
  let τ₁ : ℝ≥0 := (τ + τ₀) / 2
  have hττ₁ : τ < τ₁ := lt_midpoint_nnreal hττ₀
  have hτ₁τ₀ : τ₁ < τ₀ := midpoint_nnreal_lt hττ₀
  let τ₂ : ℝ≥0 := (τ + τ₁) / 2
  have hττ₂ : τ < τ₂ := lt_midpoint_nnreal hττ₁
  have hτ₂τ₁ : τ₂ < τ₁ := midpoint_nnreal_lt hττ₁
  have hA_bot : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊥ :=
    TauCeti.moreauYosida_ne_bot_of_lt hτ₁τ₀ (edist_ne_top x₀ x₀) hx₀
  have hA_top : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊤ :=
    VariationalAnalysis.moreauYosida_ne_top hφ (hτ.trans hττ₁) x₀
  let A : ℝ := (TauCeti.moreauYosida φ τ₁ x₀).toReal
  have hA : TauCeti.moreauYosida φ τ₁ x₀ = (A : EReal) := (EReal.coe_toReal hA_top hA_bot).symm
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  let c : ℝ := 1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₂ : ℝ))
  have hc_pos : 0 < c := by
    have h1 : (τ : ℝ) < (τ₂ : ℝ) := NNReal.coe_lt_coe.2 hττ₂
    have h2 : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
    have h3 : 1 / (2 * (τ₂ : ℝ)) < 1 / (2 * (τ : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    dsimp [c]
    linarith
  let B : ℝ := ((φ z₀).toReal + (dist x x₀ + dist x₀ z₀) ^ 2 / (2 * (τ : ℝ))) -
    (A - dist x x₀ ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ))))
  let R : ℝ := Real.sqrt (max 0 B / c)
  have hsub : TauCeti.moreauYosidaResolvent φ τ x ⊆ Metric.closedBall x R := by
    intro u hu
    have hbd := sq_dist_mul_le_of_mem_moreauYosidaResolvent hφ hτ le_rfl le_rfl hττ₂ hτ₂τ₁
      hA hz₀ dist_nonneg le_rfl hu
    have hsq : dist x u ^ 2 ≤ max 0 B / c := (le_div_iff₀ hc_pos).2 (hbd.trans (le_max_right _ _))
    rw [Metric.mem_closedBall, dist_comm]
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq
  exact (isCompact_closedBall x R).of_isClosed_subset hclosed hsub

private lemma subseq_tendsto_of_dist_lt {α : Type*} [PseudoMetricSpace α] {f : ℕ → α} {a : α}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hf : ∀ k : ℕ, dist (f k) a < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k ↦ f (ψ k)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk ↦ (hf (ψ k)).trans_le (le_trans ?_ hN.le)⟩
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (hk.trans (hψ.id_le k)) 1)

/-- **Joint continuity of the Moreau envelope** (Rockafellar–Wets, Theorem 1.25): for a proper,
lower semicontinuous function `φ : X → EReal` on a proper metric space, `(τ, x) ↦ (e_τ φ x).toReal`
is continuous on `{p : ℝ≥0 × X | 0 < p.1 ∧ (p.1 : ℝ≥0∞) < proxBoundedThreshold φ}`. -/
theorem continuousOn_toReal_moreauYosida {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) :
    ContinuousOn (fun p : ℝ≥0 × X ↦ (TauCeti.moreauYosida φ p.1 p.2).toReal)
      {p : ℝ≥0 × X | 0 < p.1 ∧ (p.1 : ℝ≥0∞) < proxBoundedThreshold φ} := by
  have hopen : IsOpen {p : ℝ≥0 × X | 0 < p.1 ∧ (p.1 : ℝ≥0∞) < proxBoundedThreshold φ} :=
    (isOpen_Ioi.preimage continuous_fst).inter
      ((isOpen_Iio.preimage ENNReal.continuous_coe).preimage continuous_fst)
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hp_pos : 0 < p.1 := hp.1
  have hp_lt : (p.1 : ℝ≥0∞) < proxBoundedThreshold φ := hp.2
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨τ₀, hττ₀, x₀, hx₀⟩ := exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold hp_lt
  let τ₁ : ℝ≥0 := (p.1 + τ₀) / 2
  have hττ₁ : p.1 < τ₁ := lt_midpoint_nnreal hττ₀
  have hτ₁τ₀ : τ₁ < τ₀ := midpoint_nnreal_lt hττ₀
  let τ₂ : ℝ≥0 := (p.1 + τ₁) / 2
  have hττ₂ : p.1 < τ₂ := lt_midpoint_nnreal hττ₁
  have hτ₂τ₁ : τ₂ < τ₁ := midpoint_nnreal_lt hττ₁
  have hupper : ∀ᶠ q : ℝ≥0 × X in 𝓝 p,
      (TauCeti.moreauYosida φ q.1 q.2).toReal < (TauCeti.moreauYosida φ p.1 p.2).toReal + ε := by
    obtain ⟨y, hy⟩ := moreauYosidaResolvent_nonempty_of_isProxBounded hlsc hp_lt p.2
    have hmy_top : TauCeti.moreauYosida φ p.1 p.2 ≠ ⊤ :=
      moreauYosida_ne_top_of_isProperPotential hφ hp_pos p.2
    have hy_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hy).2
    have hφy_bot : φ y ≠ ⊥ := hφ.ne_bot y
    have hφy_top : φ y ≠ ⊤ := by
      intro htop
      simp [htop] at hy_eq
      exact hmy_top hy_eq.symm
    have hval : (TauCeti.moreauYosida φ p.1 p.2).toReal =
        (φ y).toReal + dist p.2 y ^ 2 / (2 * (p.1 : ℝ)) := by
      conv_lhs =>
        rw [← hy_eq, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hp_pos p.2 y,
          ← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add, EReal.toReal_coe]
    have hcont : ContinuousAt
        (fun q : ℝ≥0 × X ↦ (φ y).toReal + dist q.2 y ^ 2 / (2 * (q.1 : ℝ))) p := by
      refine continuousAt_const.add
        (((continuous_snd.dist continuous_const).pow 2).continuousAt.div
          (continuousAt_const.mul (NNReal.continuous_coe.comp continuous_fst).continuousAt) ?_)
      have : (0 : ℝ) < (p.1 : ℝ) := NNReal.coe_pos.2 hp_pos
      positivity
    have hev_lt : ∀ᶠ q : ℝ≥0 × X in 𝓝 p,
        (φ y).toReal + dist q.2 y ^ 2 / (2 * (q.1 : ℝ)) <
          (TauCeti.moreauYosida φ p.1 p.2).toReal + ε := by
      rw [hval]
      exact hcont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    have hev_dom : ∀ᶠ q : ℝ≥0 × X in 𝓝 p,
        0 < q.1 ∧ (q.1 : ℝ≥0∞) < proxBoundedThreshold φ := hopen.mem_nhds hp
    filter_upwards [hev_lt, hev_dom] with q hq_lt ⟨hq_pos, hq_thresh⟩
    have hmy_bot : TauCeti.moreauYosida φ q.1 q.2 ≠ ⊥ :=
      moreauYosida_ne_bot_of_lt_proxBoundedThreshold hq_thresh q.2
    have hmy_top_q : TauCeti.moreauYosida φ q.1 q.2 ≠ ⊤ :=
      moreauYosida_ne_top_of_isProperPotential hφ hq_pos q.2
    have hle_q : TauCeti.moreauYosida φ q.1 q.2 ≤
        (((φ y).toReal + dist q.2 y ^ 2 / (2 * (q.1 : ℝ)) : ℝ) : EReal) := by
      have h1 := TauCeti.moreauYosida_le φ q.1 (x := q.2) (y := y) (edist_ne_top q.2 y)
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hq_pos q.2 y,
        ← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add] at h1
      exact h1
    rw [← EReal.coe_toReal hmy_top_q hmy_bot, EReal.coe_le_coe_iff] at hle_q
    exact hle_q.trans_lt hq_lt
  have hlower : ∀ᶠ q : ℝ≥0 × X in 𝓝 p,
      (TauCeti.moreauYosida φ p.1 p.2).toReal - ε <
        (TauCeti.moreauYosida φ q.1 q.2).toReal := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ q : ℝ≥0 × X in 𝓝 p,
        (TauCeti.moreauYosida φ q.1 q.2).toReal ≤
          (TauCeti.moreauYosida φ p.1 p.2).toReal - ε :=
      hnot.mono fun _ h ↦ not_lt.1 h
    let τ_lo : ℝ≥0 := p.1 / 2
    let τ_hi : ℝ≥0 := (p.1 + τ₂) / 2
    have hτ_lo_pos : 0 < τ_lo := half_pos hp_pos
    have hτ_lo_lt : τ_lo < p.1 := NNReal.half_lt_self hp_pos.ne'
    have hτ_lt_hi : p.1 < τ_hi := lt_midpoint_nnreal hττ₂
    have hτ_hi_lt : τ_hi < τ₂ := midpoint_nnreal_lt hττ₂
    have hq_nhds : ∀ k : ℕ, ∃ q : ℝ≥0 × X,
        dist q.1 p.1 < 1 / ((k : ℝ) + 1) ∧ dist q.2 p.2 < 1 / ((k : ℝ) + 1) ∧
          τ_lo ≤ q.1 ∧ q.1 ≤ τ_hi ∧ dist q.2 p.2 ≤ 1 ∧
          (TauCeti.moreauYosida φ q.1 q.2).toReal ≤
            (TauCeti.moreauYosida φ p.1 p.2).toReal - ε := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hev_ball : ∀ᶠ q : ℝ≥0 × X in 𝓝 p,
          dist q.1 p.1 < 1 / ((k : ℝ) + 1) ∧ dist q.2 p.2 < 1 / ((k : ℝ) + 1) ∧
            τ_lo ≤ q.1 ∧ q.1 ≤ τ_hi ∧ dist q.2 p.2 ≤ 1 := by
        have h1 : ∀ᶠ q : ℝ≥0 × X in 𝓝 p, dist q.1 p.1 < 1 / ((k : ℝ) + 1) :=
          continuous_fst.continuousAt.tendsto.eventually (Metric.ball_mem_nhds p.1 hk_pos)
        have h2 : ∀ᶠ q : ℝ≥0 × X in 𝓝 p, dist q.2 p.2 < 1 / ((k : ℝ) + 1) :=
          continuous_snd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds p.2 hk_pos)
        have h3 : ∀ᶠ q : ℝ≥0 × X in 𝓝 p, τ_lo ≤ q.1 :=
          continuous_fst.continuousAt.tendsto.eventually (Ici_mem_nhds hτ_lo_lt)
        have h4 : ∀ᶠ q : ℝ≥0 × X in 𝓝 p, q.1 ≤ τ_hi :=
          continuous_fst.continuousAt.tendsto.eventually (Iic_mem_nhds hτ_lt_hi)
        have h5 : ∀ᶠ q : ℝ≥0 × X in 𝓝 p, dist q.2 p.2 ≤ 1 :=
          continuous_snd.continuousAt.tendsto.eventually
            (Metric.closedBall_mem_nhds p.2 zero_lt_one)
        exact h1.and (h2.and (h3.and (h4.and h5)))
      obtain ⟨q, hq_le, hq1, hq2, hq3, hq4, hq5⟩ := (hfreq.and_eventually hev_ball).exists
      exact ⟨q, hq1, hq2, hq3, hq4, hq5, hq_le⟩
    choose q hq1 hq2 hq_lo hq_hi hq_d1 hq_le using hq_nhds
    have hA_bot : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊥ :=
      TauCeti.moreauYosida_ne_bot_of_lt hτ₁τ₀ (edist_ne_top x₀ x₀) hx₀
    have hA_top : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊤ :=
      VariationalAnalysis.moreauYosida_ne_top hφ (hp_pos.trans hττ₁) x₀
    let A : ℝ := (TauCeti.moreauYosida φ τ₁ x₀).toReal
    have hA : TauCeti.moreauYosida φ τ₁ x₀ = (A : EReal) := (EReal.coe_toReal hA_top hA_bot).symm
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    let D : ℝ := 1 + dist p.2 x₀
    have hD : 0 ≤ D := by positivity
    have hy_ne : ∀ k : ℕ, (TauCeti.moreauYosidaResolvent φ (q k).1 (q k).2).Nonempty := fun k ↦
      TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous hlsc
        ((hq_hi k).trans_lt (hτ_hi_lt.trans (hτ₂τ₁.trans hτ₁τ₀))) hx₀
    choose y hy using hy_ne
    let c : ℝ := 1 / (2 * (τ_hi : ℝ)) - 1 / (2 * (τ₂ : ℝ))
    have hc_pos : 0 < c := by
      have h1 : (τ_hi : ℝ) < (τ₂ : ℝ) := NNReal.coe_lt_coe.2 hτ_hi_lt
      have h2 : (0 : ℝ) < (τ_hi : ℝ) :=
        NNReal.coe_pos.2 (hτ_lo_pos.trans (hτ_lo_lt.trans hτ_lt_hi))
      have h3 : 1 / (2 * (τ₂ : ℝ)) < 1 / (2 * (τ_hi : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      dsimp [c]
      linarith
    let B : ℝ := ((φ z₀).toReal + (D + dist x₀ z₀) ^ 2 / (2 * (τ_lo : ℝ))) -
      (A - D ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ))))
    let R : ℝ := Real.sqrt (max 0 B / c) + 1
    have hy_mem_ball : ∀ k : ℕ, y k ∈ Metric.closedBall p.2 R := fun k ↦ by
      have hqk_dist : dist (q k).2 x₀ ≤ D :=
        (dist_triangle (q k).2 p.2 x₀).trans (by linarith [hq_d1 k])
      have hbd := sq_dist_mul_le_of_mem_moreauYosidaResolvent hφ hτ_lo_pos (hq_lo k) (hq_hi k)
        hτ_hi_lt hτ₂τ₁ hA hz₀ hD hqk_dist (hy k)
      have hsq : dist (q k).2 (y k) ^ 2 ≤ max 0 B / c :=
        (le_div_iff₀ hc_pos).2 (hbd.trans (le_max_right _ _))
      have hdist_qy : dist (q k).2 (y k) ≤ Real.sqrt (max 0 B / c) := by
        rw [← Real.sqrt_sq dist_nonneg]
        exact Real.sqrt_le_sqrt hsq
      rw [Metric.mem_closedBall, dist_comm]
      exact (dist_triangle p.2 (q k).2 (y k)).trans
        (by rw [dist_comm p.2 (q k).2]; linarith [hq_d1 k])
    obtain ⟨yBar, _, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_closedBall p.2 R).tendsto_subseq hy_mem_ball
    have hq1_tend : Tendsto (fun k ↦ (q (ψ k)).1) atTop (𝓝 p.1) :=
      subseq_tendsto_of_dist_lt hψ_mono hq1
    have hq2_tend : Tendsto (fun k ↦ (q (ψ k)).2) atTop (𝓝 p.2) :=
      subseq_tendsto_of_dist_lt hψ_mono hq2
    let M : ℝ := (TauCeti.moreauYosida φ p.1 p.2).toReal - ε
    let L : ℕ → ℝ := fun k ↦
      M - dist (q (ψ k)).2 (y (ψ k)) ^ 2 / (2 * ((q (ψ k)).1 : ℝ))
    have hL_tend : Tendsto L atTop (𝓝 (M - dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)))) := by
      refine tendsto_const_nhds.sub (((hq2_tend.dist hψ_tend).pow 2).div
        (tendsto_const_nhds.mul (NNReal.continuous_coe.continuousAt.tendsto.comp hq1_tend)) ?_)
      have : (0 : ℝ) < (p.1 : ℝ) := NNReal.coe_pos.2 hp_pos
      positivity
    have hφ_le_L : ∀ k : ℕ, φ (y (ψ k)) ≤ (L k : EReal) := fun k ↦ by
      have hqk_pos : 0 < (q (ψ k)).1 := hτ_lo_pos.trans_le (hq_lo (ψ k))
      have hqk_lt : ((q (ψ k)).1 : ℝ≥0∞) < proxBoundedThreshold φ :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2
          ((hq_hi (ψ k)).trans_lt (hτ_hi_lt.trans (hτ₂τ₁.trans hτ₁τ₀))))
          (le_sSup ⟨τ₀, rfl, hp_pos.trans (hττ₁.trans hτ₁τ₀), x₀, hx₀⟩)
      have hmy_bot : TauCeti.moreauYosida φ (q (ψ k)).1 (q (ψ k)).2 ≠ ⊥ :=
        moreauYosida_ne_bot_of_lt_proxBoundedThreshold hqk_lt (q (ψ k)).2
      have hmy_top : TauCeti.moreauYosida φ (q (ψ k)).1 (q (ψ k)).2 ≠ ⊤ :=
        moreauYosida_ne_top_of_isProperPotential hφ hqk_pos (q (ψ k)).2
      have hy_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 (hy (ψ k))).2
      have hmy_le : TauCeti.moreauYosida φ (q (ψ k)).1 (q (ψ k)).2 ≤ (M : EReal) := by
        rw [← EReal.coe_toReal hmy_top hmy_bot, EReal.coe_le_coe_iff]
        exact hq_le (ψ k)
      have hpen : φ (y (ψ k)) +
          ((dist (q (ψ k)).2 (y (ψ k)) ^ 2 / (2 * ((q (ψ k)).1 : ℝ)) : ℝ) : EReal) ≤
          (M : EReal) := by
        rw [← TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hqk_pos (q (ψ k)).2 (y (ψ k)), hy_eq]
        exact hmy_le
      have hφy_bot : φ (y (ψ k)) ≠ ⊥ := hφ.ne_bot _
      have hφy_top : φ (y (ψ k)) ≠ ⊤ := by
        intro htop
        rw [htop, EReal.top_add_coe, top_le_iff] at hpen
        exact EReal.coe_ne_top M hpen
      rw [← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpen
      rw [← EReal.coe_toReal hφy_top hφy_bot, EReal.coe_le_coe_iff]
      dsimp [L]
      linarith
    have hφy_lim : φ yBar ≤
        ((M - dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)) : ℝ) : EReal) := by
      have h1 : φ yBar ≤ liminf (fun k ↦ φ (y (ψ k))) atTop :=
        le_liminf_of_lowerSemicontinuous hlsc hψ_tend
      have h2 : liminf (fun k ↦ φ (y (ψ k))) atTop ≤
          liminf (fun k ↦ (L k : EReal)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hφ_le_L)
      have h3 : Tendsto (fun k ↦ (L k : EReal)) atTop
          (𝓝 ((M - dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)) : ℝ) : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp hL_tend
      rw [h3.liminf_eq] at h2
      exact h1.trans h2
    have hmy_p_le : TauCeti.moreauYosida φ p.1 p.2 ≤ (M : EReal) := by
      have h1 := TauCeti.moreauYosida_le φ p.1 (x := p.2) (y := yBar) (edist_ne_top p.2 yBar)
      have h2 : φ yBar + ((dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)) : ℝ) : EReal) ≤
          ((M - dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)) : ℝ) : EReal) +
            ((dist p.2 yBar ^ 2 / (2 * (p.1 : ℝ)) : ℝ) : EReal) :=
        add_le_add hφy_lim le_rfl
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hp_pos p.2 yBar] at h1
      rw [← EReal.coe_add, sub_add_cancel] at h2
      exact h1.trans h2
    have hmy_p_bot : TauCeti.moreauYosida φ p.1 p.2 ≠ ⊥ :=
      moreauYosida_ne_bot_of_lt_proxBoundedThreshold hp_lt p.2
    have hmy_p_top : TauCeti.moreauYosida φ p.1 p.2 ≠ ⊤ :=
      moreauYosida_ne_top_of_isProperPotential hφ hp_pos p.2
    rw [← EReal.coe_toReal hmy_p_top hmy_p_bot, EReal.coe_le_coe_iff] at hmy_p_le
    dsimp [M] at hmy_p_le
    linarith
  filter_upwards [hupper, hlower] with q hqu hql
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Convergence of the Moreau envelope as `τ ↓ 0`** (Rockafellar–Wets, Theorem 1.25): for a
proper, lower semicontinuous, prox-bounded function `φ : X → EReal` on a metric space,
`TauCeti.moreauYosida φ τ x` converges monotonically up to `φ x` as `τ → 0⁺`. -/
theorem tendsto_moreauYosida_nhdsGT_zero {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) (hpb : IsProxBounded φ) (x : X) :
    Tendsto (fun τ : ℝ≥0 ↦ TauCeti.moreauYosida φ τ x) (𝓝[>] (0 : ℝ≥0)) (𝓝 (φ x)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun τ ↦
    (TauCeti.moreauYosida_le_self φ τ x).trans_lt hb⟩
  obtain ⟨r, hbr, hrφ⟩ := ereal_exists_between hb
  have hlsc_ev : ∀ᶠ y in 𝓝 x, (r : EReal) < φ y :=
    (hlsc.lowerSemicontinuousAt x) (r : EReal) hrφ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hlsc_ev
  obtain ⟨τ₀, hτ₀, x₀, hx₀⟩ := hpb
  let τ₁ : ℝ≥0 := τ₀ / 2
  have hτ₁_pos : 0 < τ₁ := half_pos hτ₀
  have hτ₁_lt : τ₁ < τ₀ := NNReal.half_lt_self hτ₀.ne'
  have hmy_bot : TauCeti.moreauYosida φ τ₁ x ≠ ⊥ :=
    TauCeti.moreauYosida_ne_bot_of_lt hτ₁_lt (edist_ne_top x x₀) hx₀
  have hmy_top : TauCeti.moreauYosida φ τ₁ x ≠ ⊤ :=
    VariationalAnalysis.moreauYosida_ne_top hφ hτ₁_pos x
  let m : ℝ := (TauCeti.moreauYosida φ τ₁ x).toReal
  have hm : TauCeti.moreauYosida φ τ₁ x = (m : EReal) := (EReal.coe_toReal hmy_top hmy_bot).symm
  let C : ℝ := max 0 (r - m) + 1
  have hC_pos : 0 < C := by positivity
  let τ_cut_real : ℝ := min ((τ₁ : ℝ) / 2) (δ ^ 2 / (2 * C + δ ^ 2 / (τ₁ : ℝ)))
  have hτ_cut_pos : 0 < τ_cut_real := by positivity
  let τ_cut : ℝ≥0 := ⟨τ_cut_real, hτ_cut_pos.le⟩
  have hev_Ioo : ∀ᶠ τ : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), τ ∈ Set.Ioo (0 : ℝ≥0) τ_cut :=
    Ioo_mem_nhdsGT (NNReal.coe_pos.1 hτ_cut_pos)
  filter_upwards [hev_Ioo] with τ ⟨hτ_pos, hτ_lt_cut⟩
  have hτ_lt_τ₁ : τ < τ₁ := by
    have h1 : (τ : ℝ) < τ_cut_real := NNReal.coe_lt_coe.2 hτ_lt_cut
    have h2 : τ_cut_real ≤ (τ₁ : ℝ) / 2 := min_le_left _ _
    have h3 : (τ₁ : ℝ) / 2 < (τ₁ : ℝ) := half_lt_self (NNReal.coe_pos.2 hτ₁_pos)
    exact NNReal.coe_lt_coe.1 (by linarith)
  have hτ_le_inv : (r : EReal) <
      ((m + δ ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    have h1 : (τ : ℝ) < δ ^ 2 / (2 * C + δ ^ 2 / (τ₁ : ℝ)) :=
      (NNReal.coe_lt_coe.2 hτ_lt_cut).trans_le (min_le_right _ _)
    have h2 : (τ : ℝ) * (2 * C + δ ^ 2 / (τ₁ : ℝ)) < δ ^ 2 :=
      (lt_div_iff₀ (by positivity)).1 h1
    have hτ_real : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ_pos
    have hτ₁_real : (0 : ℝ) < (τ₁ : ℝ) := NNReal.coe_pos.2 hτ₁_pos
    have hdiv : C < δ ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) := by
      have hmul : 2 * (τ : ℝ) * C < δ ^ 2 * (1 - (τ : ℝ) / (τ₁ : ℝ)) := by
        have : (τ : ℝ) * (δ ^ 2 / (τ₁ : ℝ)) = δ ^ 2 * ((τ : ℝ) / (τ₁ : ℝ)) := by ring
        linarith
      have heq : δ ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) =
          (δ ^ 2 * (1 - (τ : ℝ) / (τ₁ : ℝ))) / (2 * (τ : ℝ)) := by
        field_simp [hτ_real.ne', hτ₁_real.ne']
      rw [heq, lt_div_iff₀ (by positivity)]
      linarith
    have hCr : r - m < C := by
      dsimp [C]
      linarith [le_max_right (0 : ℝ) (r - m)]
    linarith
  have h_le_all : ∀ y : X, (r : EReal) <
      φ y + ((dist x y ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x δ
    · exact (hball hy).trans_le (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
    · have hδ_le : δ ≤ dist x y := by
        rw [Metric.mem_ball, dist_comm] at hy
        exact not_lt.1 hy
      have hmy_y : (m : EReal) ≤ φ y + ((dist x y ^ 2 / (2 * (τ₁ : ℝ)) : ℝ) : EReal) := by
        have h1 := TauCeti.moreauYosida_le φ τ₁ (x := x) (y := y) (edist_ne_top x y)
        rw [hm, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ₁_pos x y] at h1
        exact h1
      have hφy_bot : φ y ≠ ⊥ := hφ.ne_bot y
      by_cases hφy_top : φ y = ⊤
      · rw [hφy_top, EReal.top_add_coe]
        exact EReal.coe_lt_top r
      · rw [← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmy_y
        have hdiff_nonneg : 0 ≤ 1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ)) := by
          have h1 : (τ : ℝ) < (τ₁ : ℝ) := NNReal.coe_lt_coe.2 hτ_lt_τ₁
          have h2 : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ_pos
          have h3 : 1 / (2 * (τ₁ : ℝ)) ≤ 1 / (2 * (τ : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        have hδ_sq : δ ^ 2 ≤ dist x y ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_nonneg hδ.le, abs_of_nonneg dist_nonneg]; exact hδ_le)
        have hmul_le : δ ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) ≤
            dist x y ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hδ_sq hdiff_nonneg
        have hsum_real : m + δ ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) ≤
            (φ y).toReal + dist x y ^ 2 / (2 * (τ : ℝ)) := by
          have hring : dist x y ^ 2 / (2 * (τ : ℝ)) - dist x y ^ 2 / (2 * (τ₁ : ℝ)) =
              dist x y ^ 2 * (1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₁ : ℝ))) := by ring
          linarith
        rw [← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add]
        exact hτ_le_inv.trans_le (EReal.coe_le_coe_iff.2 hsum_real)
  have h_le_all_le : ∀ y : X, (r : EReal) ≤
      φ y + ((dist x y ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
    fun y ↦ (h_le_all y).le
  simp_rw [← TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos] at h_le_all_le
  have hle_my : (r : EReal) ≤ TauCeti.moreauYosida φ τ x := by
    rw [TauCeti.moreauYosida_eq_iInf]
    exact le_iInf h_le_all_le
  exact hbr.trans_le hle_my

/-- **Outer semicontinuity of the proximal mapping** (Rockafellar–Wets, Example 5.23): for any
lower semicontinuous function `φ : X → EReal` on a pseudometric space and `τ > 0`,
`TauCeti.moreauYosidaResolvent φ τ` is outer semicontinuous at every `xBar : X`. -/
theorem isOuterSemicontinuousAt_moreauYosidaResolvent_of_lowerSemicontinuous {X : Type*}
    [PseudoMetricSpace X] {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0}
    (hτ : 0 < τ) (xBar : X) :
    Dynamics.IsOuterSemicontinuousAt (TauCeti.moreauYosidaResolvent φ τ) xBar := by
  intro xs ys y hxs hmem hys
  rw [TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top xBar y, fun z _ ↦ ?_⟩
  by_cases hφz : φ z = ⊤
  · simp [hφz]
  · let c : ℝ := dist xBar y ^ 2 / (2 * (τ : ℝ))
    have hdist_tend : Tendsto (fun n ↦ dist (xs n) (ys n) ^ 2 / (2 * (τ : ℝ))) atTop (𝓝 c) :=
      ((hxs.dist hys).pow 2).div_const _
    have hlim_lhs : φ y + (edist xBar y ^ 2 / (2 * τ) : ℝ≥0∞) ≤
        liminf (fun n ↦ φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞)) atTop := by
      refine le_of_forall_lt fun a ha ↦ ?_
      induction a using EReal.rec with
      | bot =>
        have h_exists_r : ∃ r : ℝ, (r : EReal) < φ y := by
          induction hφy : φ y using EReal.rec with
          | bot =>
            rw [hφy, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, EReal.bot_add] at ha
            exact absurd ha not_lt_bot
          | coe y₀ => exact ⟨y₀ - 1, EReal.coe_lt_coe_iff.2 (sub_one_lt y₀)⟩
          | top => exact ⟨0, EReal.coe_lt_top 0⟩
        obtain ⟨r, hr_lt⟩ := h_exists_r
        have hev_φ : ∀ᶠ n in atTop, (r : EReal) < φ (ys n) :=
          (hlsc.lowerSemicontinuousAt y _ hr_lt).filter_mono hys
        have hev_sum : ∀ᶠ n in atTop,
            (r : EReal) ≤ φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞) := by
          filter_upwards [hev_φ] with n hn_φ
          have h0 : (0 : EReal) ≤ (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞) :=
            EReal.coe_ennreal_nonneg _
          exact hn_φ.le.trans (le_add_of_nonneg_right h0)
        exact (EReal.bot_lt_coe r).trans_le
          (Filter.le_liminf_of_le (by isBoundedDefault) hev_sum)
      | top => exact absurd ha not_top_lt
      | coe r =>
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ] at ha
        have h_exists : ∃ δ > (0 : ℝ), ((r - c + 2 * δ : ℝ) : EReal) < φ y := by
          induction hφy : φ y using EReal.rec with
          | bot => simp [hφy] at ha
          | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
          | coe y₀ =>
            rw [hφy, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
            refine ⟨(y₀ + c - r) / 3, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
        obtain ⟨δ, hδ, hφ_gt⟩ := h_exists
        have hev_φ : ∀ᶠ n in atTop, ((r - c + 2 * δ : ℝ) : EReal) < φ (ys n) :=
          (hlsc.lowerSemicontinuousAt y _ hφ_gt).filter_mono hys
        have hev_d : ∀ᶠ n in atTop, c - δ ≤ dist (xs n) (ys n) ^ 2 / (2 * (τ : ℝ)) :=
          hdist_tend.eventually (Ici_mem_nhds (by linarith))
        have hev_sum : ∀ᶠ n in atTop,
            ((r + δ : ℝ) : EReal) ≤ φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞) := by
          filter_upwards [hev_φ, hev_d] with n hn_φ hn_d
          rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
          have h1 : ((r - c + 2 * δ : ℝ) : EReal) + ((c - δ : ℝ) : EReal) ≤
              φ (ys n) + ((dist (xs n) (ys n) ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
            add_le_add hn_φ.le (EReal.coe_le_coe_iff.2 hn_d)
          rw [← EReal.coe_add] at h1
          rwa [show r - c + 2 * δ + (c - δ) = r + δ by ring] at h1
        exact (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hδ)).trans_le
          (Filter.le_liminf_of_le (by isBoundedDefault) hev_sum)
    have hseq : ∀ n, φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞) ≤
        φ z + (edist (xs n) z ^ 2 / (2 * τ) : ℝ≥0∞) :=
      fun n ↦ (TauCeti.mem_moreauYosidaResolvent_iff.1 (hmem n)).2 z (edist_ne_top (xs n) z)
    have hrhs_tend : Tendsto (fun n ↦ φ z + ((dist (xs n) z ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))
        atTop (𝓝 (φ z + ((dist xBar z ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))) := by
      have hd : Tendsto (fun n ↦ dist (xs n) z ^ 2 / (2 * (τ : ℝ))) atTop
          (𝓝 (dist xBar z ^ 2 / (2 * (τ : ℝ)))) :=
        ((hxs.dist tendsto_const_nhds).pow 2).div_const _
      induction hφz_rec : φ z using EReal.rec with
      | bot => simpa only [EReal.bot_add] using tendsto_const_nhds
      | top => exact absurd hφz_rec hφz
      | coe r₀ =>
        simp_rw [← EReal.coe_add]
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.add hd)
    have hlim_le : liminf (fun n ↦ φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞)) atTop ≤
        φ z + (edist xBar z ^ 2 / (2 * τ) : ℝ≥0∞) := by
      have h1 : liminf (fun n ↦ φ (ys n) + (edist (xs n) (ys n) ^ 2 / (2 * τ) : ℝ≥0∞)) atTop ≤
          liminf (fun n ↦ φ z + (edist (xs n) z ^ 2 / (2 * τ) : ℝ≥0∞)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hseq)
      have h2 : (fun n ↦ φ z + (edist (xs n) z ^ 2 / (2 * τ) : ℝ≥0∞)) =
          fun n ↦ φ z + ((dist (xs n) z ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
        ext n; rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
      rw [h2, hrhs_tend.liminf_eq, ← TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ] at h1
      exact h1
    exact hlim_lhs.trans hlim_le

/-- **Local boundedness of the proximal mapping** (Rockafellar–Wets, Example 5.23): for a proper
potential `φ : X → EReal` on a pseudometric space and `0 < τ < proxBoundedThreshold φ`,
`TauCeti.moreauYosidaResolvent φ τ` is locally bounded on `X`. -/
theorem isLocallyBoundedSetValued_moreauYosidaResolvent_of_isProxBounded {X : Type*}
    [PseudoMetricSpace X] {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ_lt : (τ : ℝ≥0∞) < proxBoundedThreshold φ) :
    IsLocallyBoundedSetValued (TauCeti.moreauYosidaResolvent φ τ) := by
  intro x u hx hu
  obtain ⟨τ₀, hττ₀, x₀, hx₀⟩ := exists_gt_moreauYosida_ne_bot_of_lt_proxBoundedThreshold hτ_lt
  let τ₁ : ℝ≥0 := (τ + τ₀) / 2
  have hττ₁ : τ < τ₁ := lt_midpoint_nnreal hττ₀
  have hτ₁τ₀ : τ₁ < τ₀ := midpoint_nnreal_lt hττ₀
  let τ₂ : ℝ≥0 := (τ + τ₁) / 2
  have hττ₂ : τ < τ₂ := lt_midpoint_nnreal hττ₁
  have hτ₂τ₁ : τ₂ < τ₁ := midpoint_nnreal_lt hττ₁
  have hA_bot : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊥ :=
    TauCeti.moreauYosida_ne_bot_of_lt hτ₁τ₀ (edist_ne_top x₀ x₀) hx₀
  have hA_top : TauCeti.moreauYosida φ τ₁ x₀ ≠ ⊤ :=
    VariationalAnalysis.moreauYosida_ne_top hφ (hτ.trans hττ₁) x₀
  let A : ℝ := (TauCeti.moreauYosida φ τ₁ x₀).toReal
  have hA : TauCeti.moreauYosida φ τ₁ x₀ = (A : EReal) := (EReal.coe_toReal hA_top hA_bot).symm
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball x₀ |>.1 hx
  have hR_nonneg : 0 ≤ R := by
    have : dist (x 0) x₀ < R := hR (mem_range_self 0)
    exact dist_nonneg.trans_lt this |>.le
  let c : ℝ := 1 / (2 * (τ : ℝ)) - 1 / (2 * (τ₂ : ℝ))
  have hc_pos : 0 < c := by
    have h1 : (τ : ℝ) < (τ₂ : ℝ) := NNReal.coe_lt_coe.2 hττ₂
    have h2 : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
    have h3 : 1 / (2 * (τ₂ : ℝ)) < 1 / (2 * (τ : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    dsimp [c]
    linarith
  let B : ℝ := ((φ z₀).toReal + (R + dist x₀ z₀) ^ 2 / (2 * (τ : ℝ))) -
    (A - R ^ 2 / (2 * ((τ₁ : ℝ) - (τ₂ : ℝ))))
  rw [Metric.isBounded_iff_subset_ball x₀]
  refine ⟨R + Real.sqrt (max 0 B / c) + 1, ?_⟩
  rintro _ ⟨ν, rfl⟩
  have hxν : dist (x ν) x₀ ≤ R := (Metric.mem_ball.1 (hR (mem_range_self ν))).le
  have hbd := sq_dist_mul_le_of_mem_moreauYosidaResolvent hφ hτ le_rfl le_rfl hττ₂ hτ₂τ₁
    hA hz₀ hR_nonneg hxν (hu ν)
  have hsq : dist (x ν) (u ν) ^ 2 ≤ max 0 B / c :=
    (le_div_iff₀ hc_pos).2 (hbd.trans (le_max_right _ _))
  have hdist_xu : dist (x ν) (u ν) ≤ Real.sqrt (max 0 B / c) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq
  rw [Metric.mem_ball]
  calc dist (u ν) x₀ ≤ dist (u ν) (x ν) + dist (x ν) x₀ := dist_triangle _ _ _
    _ = dist (x ν) (u ν) + dist (x ν) x₀ := by rw [dist_comm]
    _ < R + Real.sqrt (max 0 B / c) + 1 := by linarith

/-- **Monotonicity of the proximal mapping** (Rockafellar–Wets, Proposition 12.19): for any
proper extended-real function `φ : H → EReal` (`VariationalAnalysis.IsProperPotential φ`) on a
real inner product space and any step size `τ > 0`, `TauCeti.moreauYosidaResolvent φ τ` is
monotone. -/
theorem isMonotoneSetValued_moreauYosidaResolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsMonotoneSetValued (TauCeti.moreauYosidaResolvent φ τ) := by
  intro x₀ x₁ y₀ y₁ hy₀ hy₁
  have hτ_pos : (0 : ℝ) < 2 * τ := by have := NNReal.coe_pos.2 hτ; positivity
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have htop : ∀ {x y : H}, y ∈ TauCeti.moreauYosidaResolvent φ τ x → φ y ≠ ⊤ := by
    intro x y hy h
    have h0 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy z₀
    rw [h, EReal.top_add_coe, top_le_iff] at h0
    rcases EReal.add_eq_top_iff.1 h0 with ⟨htopz, _⟩ | ⟨_, hcoetop⟩
    · exact hz₀ htopz
    · exact absurd hcoetop (EReal.coe_ne_top _)
  have htop₀ : φ y₀ ≠ ⊤ := htop hy₀
  have htop₁ : φ y₁ ≠ ⊤ := htop hy₁
  have h1 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy₀ y₁
  have h2 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy₁ y₀
  conv_lhs at h1 => rw [← EReal.coe_toReal htop₀ (hφ.ne_bot y₀), ← EReal.coe_add]
  conv_rhs at h1 => rw [← EReal.coe_toReal htop₁ (hφ.ne_bot y₁), ← EReal.coe_add]
  conv_lhs at h2 => rw [← EReal.coe_toReal htop₁ (hφ.ne_bot y₁), ← EReal.coe_add]
  conv_rhs at h2 => rw [← EReal.coe_toReal htop₀ (hφ.ne_bot y₀), ← EReal.coe_add]
  rw [EReal.coe_le_coe_iff] at h1 h2
  have hsum : dist x₀ y₀ ^ 2 / (2 * (τ : ℝ)) + dist x₁ y₁ ^ 2 / (2 * (τ : ℝ)) ≤
      dist x₀ y₁ ^ 2 / (2 * (τ : ℝ)) + dist x₁ y₀ ^ 2 / (2 * (τ : ℝ)) := by linarith
  have hnorm : ‖x₀ - y₀‖ ^ 2 + ‖x₁ - y₁‖ ^ 2 ≤ ‖x₀ - y₁‖ ^ 2 + ‖x₁ - y₀‖ ^ 2 := by
    rw [← div_le_div_iff_of_pos_right hτ_pos]
    simpa only [dist_eq_norm, add_div] using hsum
  have hinner :
      ‖x₀ - y₁‖ ^ 2 + ‖x₁ - y₀‖ ^ 2 - (‖x₀ - y₀‖ ^ 2 + ‖x₁ - y₁‖ ^ 2) =
        2 * ⟪y₁ - y₀, x₁ - x₀⟫_ℝ := by
    rw [norm_sub_sq_real x₀ y₁, norm_sub_sq_real x₁ y₀,
      norm_sub_sq_real x₀ y₀, norm_sub_sq_real x₁ y₁]
    have hsym₁ : ⟪x₀, y₁⟫_ℝ = ⟪y₁, x₀⟫_ℝ := real_inner_comm y₁ x₀
    have hsym₂ : ⟪x₁, y₀⟫_ℝ = ⟪y₀, x₁⟫_ℝ := real_inner_comm y₀ x₁
    have hsym₃ : ⟪x₀, y₀⟫_ℝ = ⟪y₀, x₀⟫_ℝ := real_inner_comm y₀ x₀
    have hsym₄ : ⟪x₁, y₁⟫_ℝ = ⟪y₁, x₁⟫_ℝ := real_inner_comm y₁ x₁
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hsym₁, hsym₂, hsym₃, hsym₄]
    ring
  linarith

/-- Characterization of `TauCeti.moreauYosidaResolvent` for a real-valued function `f : ℝ → ℝ`
and positive step `τ : ℝ≥0`. -/
theorem mem_moreauYosidaResolvent_coe_real_iff {f : ℝ → ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {x y : ℝ} :
    y ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x ↔
      ∀ z : ℝ, f y + (x - y) ^ 2 / (2 * (τ : ℝ)) ≤ f z + (x - z) ^ 2 / (2 * (τ : ℝ)) := by
  refine ⟨fun hy z ↦ ?_, fun hmin ↦ ?_⟩
  · have h := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy z
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at h
    exact h
  · rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top x y, fun z _ ↦ ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs]
    exact hmin z

/-- **Nonemptiness of the proximal mapping** (Rockafellar–Wets, Theorem 1.25): for any continuous
function `f : ℝ → ℝ` bounded below on `ℝ` and any step `τ : ℝ≥0`, `TauCeti.moreauYosidaResolvent`
has full domain `ℝ`. -/
theorem moreauYosidaResolvent_nonempty_of_bddBelow {f : ℝ → ℝ} (hf : Continuous f)
    {c : ℝ} (hc : ∀ z : ℝ, c ≤ f z) (τ : ℝ≥0) (x : ℝ) :
    (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x).Nonempty := by
  have hlsc : LowerSemicontinuous (fun z : ℝ ↦ (f z : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hf.lowerSemicontinuous fun _ _ h ↦
      EReal.coe_le_coe_iff.2 h
  have hthresh : (τ : ℝ≥0∞) < proxBoundedThreshold (fun z : ℝ ↦ (f z : EReal)) := by
    rw [proxBoundedThreshold_eq_top_of_bddBelow (c := c) fun z ↦ EReal.coe_le_coe_iff.2 (hc z)]
    exact ENNReal.coe_lt_top
  exact moreauYosidaResolvent_nonempty_of_isProxBounded hlsc hthresh x

/-- **Outer semicontinuity of the proximal mapping** (Rockafellar–Wets, Example 5.23): for a
continuous function `f : ℝ → ℝ` and `τ > 0`, `TauCeti.moreauYosidaResolvent` is outer
semicontinuous at every `xBar : ℝ`. -/
theorem isOuterSemicontinuousAt_moreauYosidaResolvent {f : ℝ → ℝ} (hf : Continuous f)
    {τ : ℝ≥0} (hτ : 0 < τ) (xBar : ℝ) :
    Dynamics.IsOuterSemicontinuousAt (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ)
      xBar :=
  isOuterSemicontinuousAt_moreauYosidaResolvent_of_lowerSemicontinuous
    (continuous_coe_real_ereal.comp hf).lowerSemicontinuous hτ xBar

/-- **Local boundedness of the proximal mapping** (Rockafellar–Wets, Example 5.23): for a
function `f : ℝ → ℝ` bounded below on `ℝ` and `τ > 0`, `TauCeti.moreauYosidaResolvent`
is locally bounded on `ℝ`. -/
theorem isLocallyBoundedSetValued_moreauYosidaResolvent {f : ℝ → ℝ}
    {c : ℝ} (hc : ∀ z : ℝ, c ≤ f z) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsLocallyBoundedSetValued (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ) := by
  have hφ : VariationalAnalysis.IsProperPotential (fun z : ℝ ↦ (f z : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hthresh : (τ : ℝ≥0∞) < proxBoundedThreshold (fun z : ℝ ↦ (f z : EReal)) := by
    rw [proxBoundedThreshold_eq_top_of_bddBelow (c := c) fun z ↦ EReal.coe_le_coe_iff.2 (hc z)]
    exact ENNReal.coe_lt_top
  exact isLocallyBoundedSetValued_moreauYosidaResolvent_of_isProxBounded hφ hτ hthresh

/-! ### Differentiability and Regular Subgradients (Fact 2.3) -/

/-- **Regular subdifferential of a differentiable extended-real function** (Rockafellar–Wets,
Exercise 8.8): if `f : H → EReal` is finite near `xBar` and `(fun z ↦ (f z).toReal)` has
Fréchet derivative `innerSL ℝ g` at `xBar`, then `VariationalAnalysis.innerFrechetSubdiff f xBar`
equals the singleton `{g}`. -/
theorem innerFrechetSubdiff_eq_singleton_of_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {xBar g : H}
    (hfin : ∀ᶠ z in 𝓝 xBar, f z ≠ ⊥ ∧ f z ≠ ⊤)
    (hf : HasFDerivAt (fun z ↦ (f z).toReal) (innerSL ℝ g) xBar) :
    VariationalAnalysis.innerFrechetSubdiff f xBar = {g} := by
  have hxBar_fin := hfin.self_of_nhds
  ext v
  rw [Set.mem_singleton_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨fun ⟨_, _, hv⟩ ↦ ?_, fun hvg ↦ ?_⟩
  · by_contra hne
    have hnorm_pos : 0 < ‖v - g‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    let ε : ℝ := ‖v - g‖ / 2
    have hε : 0 < ε := half_pos hnorm_pos
    obtain ⟨δ₁, hδ₁, hsub⟩ := hv (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hfin_ball⟩ := Metric.mem_nhds_iff.1 hfin
    have hf_ev : ∀ᶠ z in 𝓝 xBar,
        ‖(f z).toReal - (f xBar).toReal - ⟪g, z - xBar⟫_ℝ‖ ≤ (ε / 2) * ‖z - xBar‖ :=
      hf.isLittleO.bound (half_pos hε)
    obtain ⟨δ₃, hδ₃, hder⟩ := Metric.mem_nhds_iff.1 hf_ev
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    let t : ℝ := δ / (2 * ‖v - g‖)
    have ht_pos : 0 < t := by positivity
    let y : H := xBar + t • (v - g)
    have hy_diff : y - xBar = t • (v - g) := add_sub_cancel_left xBar _
    have hy_norm : ‖y - xBar‖ = δ / 2 := by
      rw [hy_diff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      field_simp [hnorm_pos.ne']
    have hy_dist : dist y xBar < δ := by
      rw [dist_eq_norm, hy_norm]
      exact half_lt_self hδ
    have hy_sub := hsub y ((dist_eq_norm y xBar ▸ hy_dist).trans_le (min_le_left _ _))
    have hy_fin : f y ≠ ⊥ ∧ f y ≠ ⊤ :=
      hfin_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy_dist)
    rw [← EReal.coe_toReal hy_fin.2 hy_fin.1, EReal.coe_le_coe_iff] at hy_sub
    have hy_der : ‖(f y).toReal - (f xBar).toReal - ⟪g, y - xBar⟫_ℝ‖ ≤ (ε / 2) * ‖y - xBar‖ :=
      hder (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy_dist)
    have hy_der_upper : (f y).toReal ≤
        (f xBar).toReal + ⟪g, y - xBar⟫_ℝ + (ε / 2) * ‖y - xBar‖ := by
      rw [Real.norm_eq_abs, abs_le] at hy_der
      linarith [hy_der.2]
    have hinner_le : ⟪v - g, y - xBar⟫_ℝ ≤ ε * ‖y - xBar‖ := by
      rw [inner_sub_left]
      linarith
    rw [hy_diff, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hinner_le
    have hsq : t * ‖v - g‖ ^ 2 ≤ ε * (t * ‖v - g‖) := hinner_le
    have hnorm_le : ‖v - g‖ ≤ ε := by
      have h1 : (t * ‖v - g‖) * ‖v - g‖ ≤ (t * ‖v - g‖) * ε := by linarith
      exact le_of_mul_le_mul_left h1 (mul_pos ht_pos hnorm_pos)
    dsimp [ε] at hnorm_le
    linarith
  · subst hvg
    refine ⟨hxBar_fin.1, hxBar_fin.2, fun ε hε ↦ ?_⟩
    have hf_ev : ∀ᶠ z in 𝓝 xBar,
        ‖(f z).toReal - (f xBar).toReal - ⟪v, z - xBar⟫_ℝ‖ ≤ ε * ‖z - xBar‖ :=
      hf.isLittleO.bound hε
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhds_iff.1 (hfin.and hf_ev)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hy_mem := hmem (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hy_fin : f y ≠ ⊥ ∧ f y ≠ ⊤ := hy_mem.1
    have hy_abs : |(f y).toReal - (f xBar).toReal - ⟪v, y - xBar⟫_ℝ| ≤ ε * ‖y - xBar‖ := by
      simpa [Real.norm_eq_abs] using hy_mem.2
    rw [← EReal.coe_toReal hy_fin.2 hy_fin.1, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 hy_abs).1]

/-- **Regular subdifferential of a differentiable real function** (Rockafellar–Wets, Exercise 8.8):
if `f : ℝ → ℝ` has derivative `d` at `x`, then `VariationalAnalysis.innerFrechetSubdiff` of
`z ↦ (f z : EReal)` at `x` is the singleton `{d}`. -/
theorem hasDerivAt_innerFrechetSubdiff_coe_eq_singleton {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x = {d} := by
  refine innerFrechetSubdiff_eq_singleton_of_hasFDerivAt
    (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) ?_
  have hfd : HasFDerivAt f (innerSL ℝ d) x :=
    hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by
      change ContinuousLinearMap.toSpanSingleton ℝ d y = ⟪d, y⟫_ℝ
      simp [mul_comm])
  simpa [EReal.toReal_coe] using hfd

/-! ### Single-Valuedness of Monotone Lipschitz Set-Valued Mappings (Lemma 2.14, Corollary 2.15) -/

/-- **Single-valuedness of monotone Lipschitz set-valued mappings** (Lemma 2.14): if
`S : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))` is monotone and Lipschitz
continuous on `Metric.ball xBar ε` with `ε > 0`, then `S x` is a singleton for every
`x ∈ Metric.ball xBar ε`. -/
theorem exists_unique_mem_of_isMonotone_of_isLipschitzOn {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {xBar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hmono : IsMonotoneSetValued S)
    (hlip : IsLipschitzSetValuedOn S (Metric.ball xBar ε))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball xBar ε) :
    ∃! y, y ∈ S x := by
  rcases hlip with ⟨hne, κ, hκ, hlip_bd⟩
  have hsub : ∀ z ∈ Metric.ball xBar ε, (S z).Subsingleton := by
    let U : Fin n → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i m ↦
      {z ∈ Metric.ball xBar ε | ∃ a b : ℝ, b - a < 1 / (m + 1 : ℝ) ∧
        ∀ y ∈ S z, ⟪y, EuclideanSpace.single i 1⟫_ℝ ∈ Set.Ioo a b}
    have hU_open : ∀ i m, IsOpen (U i m) := fun i m ↦ by
      rw [Metric.isOpen_iff]
      rintro z₀ ⟨hz₀_ball, a, b, hba, hab⟩
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hz₀_ball)
      have hgap : 0 < 1 / (m + 1 : ℝ) - (b - a) := sub_pos.2 hba
      let η : ℝ := min r₁ ((1 / (m + 1 : ℝ) - (b - a)) / (4 * κ))
      have hη : 0 < η := lt_min hr₁ (by positivity)
      refine ⟨η, hη, fun z hz ↦ ⟨hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz),
        a - κ * η, b + κ * η, ?_, fun y hy ↦ ?_⟩⟩
      · have h2 : κ * η ≤ (1 / (m + 1 : ℝ) - (b - a)) / 4 := by
          calc κ * η ≤ κ * ((1 / (m + 1 : ℝ) - (b - a)) / (4 * κ)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
            _ = (1 / (m + 1 : ℝ) - (b - a)) / 4 := by field_simp [hκ.ne']
        linarith
      · have hz_ball : z ∈ Metric.ball xBar ε :=
          hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
        have hmem_add := hlip_bd z₀ hz₀_ball z hz_ball hy
        rcases Set.mem_add.1 hmem_add with ⟨y₀, hy₀, w, hw, rfl⟩
        have hw_norm : ‖w‖ ≤ κ * η := by
          rcases Set.mem_smul_set.1 hw with ⟨u, hu, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hκ.le (norm_nonneg _))]
          have hu1 : ‖u‖ ≤ 1 := by
            rw [Metric.mem_ball, dist_zero_right] at hu
            exact hu.le
          have hdist : ‖z - z₀‖ ≤ η := by
            simpa [dist_eq_norm] using (Metric.mem_ball.1 hz).le
          calc κ * ‖z - z₀‖ * ‖u‖ ≤ κ * ‖z - z₀‖ * 1 :=
                mul_le_mul_of_nonneg_left hu1 (mul_nonneg hκ.le (norm_nonneg _))
            _ = κ * ‖z - z₀‖ := mul_one _
            _ ≤ κ * η := mul_le_mul_of_nonneg_left hdist hκ.le
        have hcoord : |⟪w, EuclideanSpace.single i 1⟫_ℝ| ≤ κ * η := by
          calc |⟪w, EuclideanSpace.single i 1⟫_ℝ|
              ≤ ‖w‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖w‖ * 1 := by simp
            _ ≤ κ * η := by linarith
        have hy₀_coord := hab y₀ hy₀
        rw [inner_add_left]
        exact ⟨by linarith [(abs_le.1 hcoord).1, hy₀_coord.1],
          by linarith [(abs_le.1 hcoord).2, hy₀_coord.2]⟩
    have hU_dense : ∀ i m, Dense (Subtype.val ⁻¹' U i m : Set (Metric.ball xBar ε)) := by
      intro i m
      rw [Metric.dense_iff]
      rintro ⟨z₀, hz₀⟩ r hr
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hz₀)
      let δ : ℝ := min (r / 2) (r₁ / 2)
      have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hr₁)
      have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hδ_lt_r₁ : δ < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
      have hline_mem : ∀ t ∈ Set.Ioo (-δ) δ,
          z₀ + t • EuclideanSpace.single i 1 ∈ Metric.ball xBar ε := by
        intro t ht
        refine hball₁ (Metric.mem_ball.2 ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        rw [h1, mul_one]
        exact (abs_lt.2 ht).trans hδ_lt_r₁
      by_contra hno
      push Not at hno
      have hspread : ∀ t ∈ Set.Ioo (-δ) δ,
          ∃ y₁ ∈ S (z₀ + t • EuclideanSpace.single i 1),
          ∃ y₂ ∈ S (z₀ + t • EuclideanSpace.single i 1),
            1 / (m + 2 : ℝ) ≤
              ⟪y₂, EuclideanSpace.single i 1⟫_ℝ - ⟪y₁, EuclideanSpace.single i 1⟫_ℝ := by
        intro t ht
        have hzt := hline_mem t ht
        obtain ⟨y₁, hy₁⟩ := (hne _ hzt).1
        have hnotU : z₀ + t • EuclideanSpace.single i 1 ∉ U i m := by
          intro hmemU
          have hball_t : (⟨z₀ + t • EuclideanSpace.single i 1, hzt⟩ : Metric.ball xBar ε) ∈
              Metric.ball ⟨z₀, hz₀⟩ r := by
            rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul]
            have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
            rw [h1, mul_one]
            exact (abs_lt.2 ht).trans hδ_lt_r
          exact Set.eq_empty_iff_forall_notMem.1 hno ⟨z₀ + t • EuclideanSpace.single i 1, hzt⟩
            ⟨hball_t, hmemU⟩
        by_contra hall
        push Not at hall
        have hvals_ne :
            ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
              S (z₀ + t • EuclideanSpace.single i 1)).Nonempty :=
          ⟨⟪y₁, EuclideanSpace.single i 1⟫_ℝ, y₁, hy₁, rfl⟩
        have hvals_bdd_above :
            BddAbove ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
              S (z₀ + t • EuclideanSpace.single i 1)) := by
          refine ⟨⟪y₁, EuclideanSpace.single i 1⟫_ℝ + 1 / (m + 2 : ℝ), ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          dsimp only
          linarith [hall y₁ hy₁ y hy]
        have hvals_bdd_below :
            BddBelow ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
              S (z₀ + t • EuclideanSpace.single i 1)) := by
          refine ⟨⟪y₁, EuclideanSpace.single i 1⟫_ℝ - 1 / (m + 2 : ℝ), ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          dsimp only
          linarith [hall y hy y₁ hy₁]
        have hdiff_le :
            sSup ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
              S (z₀ + t • EuclideanSpace.single i 1)) -
            sInf ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
              S (z₀ + t • EuclideanSpace.single i 1)) ≤ 1 / (m + 2 : ℝ) := by
          have hle_inf :
              sSup ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
                S (z₀ + t • EuclideanSpace.single i 1)) - 1 / (m + 2 : ℝ) ≤
              sInf ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
                S (z₀ + t • EuclideanSpace.single i 1)) := by
            refine le_csInf hvals_ne ?_
            rintro _ ⟨y₁', hy₁', rfl⟩
            have hsup_le :
                sSup ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
                  S (z₀ + t • EuclideanSpace.single i 1)) ≤
                ⟪y₁', EuclideanSpace.single i 1⟫_ℝ + 1 / (m + 2 : ℝ) := by
              refine csSup_le hvals_ne ?_
              rintro _ ⟨y₂', hy₂', rfl⟩
              have hlt' := hall y₁' hy₁' y₂' hy₂'
              linarith
            linarith
          linarith
        have hgap_m : 1 / (m + 2 : ℝ) < 1 / (m + 1 : ℝ) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hη : 0 < (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) / 4 := by linarith
        refine hnotU ⟨hzt,
          sInf ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
            S (z₀ + t • EuclideanSpace.single i 1)) -
            (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) / 4,
          sSup ((fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
            S (z₀ + t • EuclideanSpace.single i 1)) +
            (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) / 4,
          by linarith, fun y hy ↦ ?_⟩
        have hmem_vals :
            ⟪y, EuclideanSpace.single i 1⟫_ℝ ∈
              (fun y ↦ ⟪y, EuclideanSpace.single i 1⟫_ℝ) ''
                S (z₀ + t • EuclideanSpace.single i 1) := ⟨y, hy, rfl⟩
        exact ⟨by linarith [csInf_le hvals_bdd_below hmem_vals],
          by linarith [le_csSup hvals_bdd_above hmem_vals]⟩
      choose y₁ hy₁ y₂ hy₂ hgap_t using fun t : Set.Ioo (-δ) δ ↦ hspread t.1 t.2
      have hrat : ∀ t : Set.Ioo (-δ) δ,
          ∃ q : ℚ, ⟪y₁ t, EuclideanSpace.single i 1⟫_ℝ < q ∧
            (q : ℝ) < ⟪y₂ t, EuclideanSpace.single i 1⟫_ℝ := fun t ↦
        exists_rat_btwn (by
          have hg := hgap_t t
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          linarith)
      choose q hq1 hq2 using hrat
      have hq_inj : Function.Injective q := by
        intro t₁ t₂ hqt
        by_contra hne_t
        have hord : ∀ a b : Set.Ioo (-δ) δ, a.1 < b.1 →
            ⟪y₂ a, EuclideanSpace.single i 1⟫_ℝ ≤ ⟪y₁ b, EuclideanSpace.single i 1⟫_ℝ := by
          intro a b hab
          have hm := hmono (hy₂ a) (hy₁ b)
          have hdiff_vec : (z₀ + b.1 • EuclideanSpace.single i 1) -
              (z₀ + a.1 • EuclideanSpace.single i 1) =
              (b.1 - a.1) • EuclideanSpace.single i 1 := by
            rw [add_sub_add_left_eq_sub, ← sub_smul]
          rw [hdiff_vec, inner_smul_right, inner_sub_left] at hm
          have hpos : 0 < b.1 - a.1 := sub_pos.2 hab
          have hnonneg : 0 ≤ ⟪y₁ b, EuclideanSpace.single i 1⟫_ℝ -
              ⟪y₂ a, EuclideanSpace.single i 1⟫_ℝ :=
            nonneg_of_mul_nonneg_right hm hpos
          linarith
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne_t) with hlt | hgt
        · have := hord t₁ t₂ hlt
          have := hq2 t₁
          have := hq1 t₂
          rw [hqt] at *
          linarith
        · have := hord t₂ t₁ hgt
          have := hq2 t₂
          have := hq1 t₁
          rw [hqt] at *
          linarith
      have hcount : Countable (Set.Ioo (-δ) δ) := hq_inj.countable
      have hle_aleph0 := Cardinal.mk_le_aleph0_iff.2 hcount
      rw [Cardinal.mk_Ioo_real (neg_lt_self hδ)] at hle_aleph0
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle_aleph0
    have : BaireSpace (Metric.ball xBar ε) := Metric.isOpen_ball.baireSpace
    have h_inter_dense : Dense (⋂ p : Fin n × ℕ, (Subtype.val ⁻¹' U p.1 p.2 :
        Set (Metric.ball xBar ε))) :=
      dense_iInter_of_isOpen (fun p ↦ (hU_open p.1 p.2).preimage continuous_subtype_val)
        (fun p ↦ hU_dense p.1 p.2)
    have hsub_on_inter : ∀ z ∈ ⋂ p : Fin n × ℕ, (Subtype.val ⁻¹' U p.1 p.2 :
        Set (Metric.ball xBar ε)), (S z.1).Subsingleton := by
      intro z hz y₁ hy₁ y₂ hy₂
      ext i
      have h1_eq : y₁ i = ⟪y₁, EuclideanSpace.single i 1⟫_ℝ := by
        simpa using (EuclideanSpace.inner_single_right i (1 : ℝ) y₁).symm
      have h2_eq : y₂ i = ⟪y₂, EuclideanSpace.single i 1⟫_ℝ := by
        simpa using (EuclideanSpace.inner_single_right i (1 : ℝ) y₂).symm
      rw [h1_eq, h2_eq]
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
        obtain ⟨_, a, b, hba, hab⟩ := Set.mem_iInter.1 hz (i, m)
        have h1 := hab y₁ hy₁
        have h2 := hab y₂ hy₂
        linarith [h1.2, h2.1]
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
        obtain ⟨_, a, b, hba, hab⟩ := Set.mem_iInter.1 hz (i, m)
        have h1 := hab y₁ hy₁
        have h2 := hab y₂ hy₂
        linarith [h1.1, h2.2]
    intro z hz y₁ hy₁ y₂ hy₂
    refine eq_of_forall_dist_le fun η hη ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hη (by positivity : (0 : ℝ) < 2 * κ))
    obtain ⟨w, hw_dist, hw_inter⟩ := Metric.dense_iff.1 h_inter_dense ⟨z, hz⟩
      (1 / (m + 1 : ℝ)) (by positivity)
    have hmem_add₁ := hlip_bd w.1 w.2 z hz hy₁
    have hmem_add₂ := hlip_bd w.1 w.2 z hz hy₂
    rcases Set.mem_add.1 hmem_add₁ with ⟨u₁, hu₁, d₁, hd₁, rfl⟩
    rcases Set.mem_add.1 hmem_add₂ with ⟨u₂, hu₂, d₂, hd₂, rfl⟩
    have hu_eq : u₁ = u₂ := hsub_on_inter w hw_inter hu₁ hu₂
    subst hu_eq
    have hd_bound : ∀ d ∈ (κ * ‖z - w.1‖) • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖d‖ ≤ κ * (1 / (m + 1 : ℝ)) := by
      rintro d ⟨v, hv, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hκ.le (norm_nonneg _))]
      have hv1 : ‖v‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hv
        exact hv.le
      have hzw : ‖z - w.1‖ ≤ 1 / (m + 1 : ℝ) := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hw_dist
        exact hw_dist.le
      calc κ * ‖z - w.1‖ * ‖v‖ ≤ κ * ‖z - w.1‖ * 1 :=
            mul_le_mul_of_nonneg_left hv1 (mul_nonneg hκ.le (norm_nonneg _))
        _ = κ * ‖z - w.1‖ := mul_one _
        _ ≤ κ * (1 / (m + 1 : ℝ)) := mul_le_mul_of_nonneg_left hzw hκ.le
    have hd₁_bd := hd_bound d₁ hd₁
    have hd₂_bd := hd_bound d₂ hd₂
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    have htri : ‖d₁ - d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := norm_sub_le d₁ d₂
    have hlt : 2 * κ * (1 / (m + 1 : ℝ)) < η := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).1 hm
      linarith
    linarith
  obtain ⟨y₀, hy₀⟩ := (hne x hx).1
  exact ⟨y₀, hy₀, fun y hy ↦ hsub x hx hy hy₀⟩

/-- **Single-valuedness and Lipschitz continuity of Lipschitz proximal mappings**
(Corollary 2.15): for a proper function on `ℝⁿ`, if `TauCeti.moreauYosidaResolvent` is Lipschitz
continuous on an open set `U` in the sense of `IsLipschitzSetValuedOn`, then it is single-valued on
`U`, and its selector `VariationalAnalysis.proximalOp φ τ` is Lipschitz continuous on `U` in the
usual single-valued sense. -/
theorem exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hlip : IsLipschitzSetValuedOn (TauCeti.moreauYosidaResolvent φ τ) U) :
    (∀ x ∈ U, ∃! y, y ∈ TauCeti.moreauYosidaResolvent φ τ x) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (VariationalAnalysis.proximalOp φ τ) U := by
  have huniq : ∀ x ∈ U, ∃! y, y ∈ TauCeti.moreauYosidaResolvent φ τ x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    exact exists_unique_mem_of_isMonotone_of_isLipschitzOn
      (isMonotoneSetValued_moreauYosidaResolvent hφ hτ) (hlip.mono hball)
      (Metric.mem_ball_self hε)
  refine ⟨huniq, ?_⟩
  rcases hlip with ⟨hne, κ, hκ, hlip_bd⟩
  refine ⟨⟨κ, hκ.le⟩, lipschitzOnWith_iff_dist_le_mul.2 fun x hx x' hx' ↦ ?_⟩
  have hpx : VariationalAnalysis.proximalOp φ τ x ∈ TauCeti.moreauYosidaResolvent φ τ x :=
    VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty (hne x hx).1
  have hpx' : VariationalAnalysis.proximalOp φ τ x' ∈ TauCeti.moreauYosidaResolvent φ τ x' :=
    VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty (hne x' hx').1
  have hmem_add := hlip_bd x hx x' hx' hpx'
  rcases Set.mem_add.1 hmem_add with ⟨y, hy, w, hw, heq⟩
  have hy_eq : y = VariationalAnalysis.proximalOp φ τ x :=
    (huniq x hx).unique hy hpx
  rcases Set.mem_smul_set.1 hw with ⟨u, hu, rfl⟩
  have hu_le : ‖u‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact hu.le
  have hdist_eq : dist (VariationalAnalysis.proximalOp φ τ x)
      (VariationalAnalysis.proximalOp φ τ x') =
      ‖(κ * ‖x' - x‖) • u‖ := by
    rw [dist_comm, dist_eq_norm, ← heq, hy_eq, add_sub_cancel_left]
  rw [hdist_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hκ.le (norm_nonneg _))]
  calc κ * ‖x' - x‖ * ‖u‖ ≤ κ * ‖x' - x‖ * 1 :=
        mul_le_mul_of_nonneg_left hu_le (mul_nonneg hκ.le (norm_nonneg _))
    _ = (⟨κ, hκ.le⟩ : ℝ≥0) * dist x x' := by rw [mul_one, dist_comm, dist_eq_norm]

end ProximalProperties

end Papers.arxiv_2609_23279
