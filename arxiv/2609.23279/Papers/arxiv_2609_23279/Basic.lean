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
  `Papers.arxiv_2609_23279.IsLipschitzSetValuedOn`.
- `Papers.arxiv_2609_23279.isMonotoneSetValued_moreauYosidaResolvent`,
  `Papers.arxiv_2609_23279.moreauYosidaResolvent_nonempty_of_bddBelow`,
  `Papers.arxiv_2609_23279.isOuterSemicontinuousAt_moreauYosidaResolvent`,
  `Papers.arxiv_2609_23279.isLocallyBoundedSetValued_moreauYosidaResolvent`.
- `Papers.arxiv_2609_23279.hasDerivAt_innerFrechetSubdiff_coe_eq_singleton`,
  `Papers.arxiv_2609_23279.exists_unique_mem_of_isMonotone_of_isLipschitzOn`,
  `Papers.arxiv_2609_23279.exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn`.

## Source correspondence

Anchored to Section 2 of `main.tex`
(`arXiv:2609.23279`):

- Definition 2.7: `IsMonotoneSetValued`.
- Fact 2.8: `isMonotoneSetValued_moreauYosidaResolvent`.
- Definition 2.9: `IsLocallyBoundedSetValued`.
- Definition 2.10: `setValuedLimsup`, `setValuedLiminf`, `IsInnerSemicontinuousAt`,
  `IsContinuousSetValuedAt`.
- Fact 2.6, Fact 2.12:
  `moreauYosidaResolvent_nonempty_of_bddBelow`, `isOuterSemicontinuousAt_moreauYosidaResolvent`,
  `isLocallyBoundedSetValued_moreauYosidaResolvent`.
- Fact 2.3: `hasDerivAt_innerFrechetSubdiff_coe_eq_singleton`.
- Definition 2.13, Lemma 2.14, Corollary 2.15:
  `IsLipschitzSetValuedOn`, `exists_unique_mem_of_isMonotone_of_isLipschitzOn`,
  `exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2609_23279

/-! ### Set-Valued Mappings: Monotonicity, Local Boundedness, Semicontinuity, and Lipschitzness -/

section SetValuedDefs

/-- A set-valued mapping `S : H → Set H` on a real inner product space is *monotone* if
`⟪y₁ - y₀, x₁ - x₀⟫_ℝ ≥ 0` whenever `y₀ ∈ S x₀` and `y₁ ∈ S x₁`. -/
def IsMonotoneSetValued {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
def IsLocallyBoundedSetValued {E F : Type*} [Bornology E] [Bornology F] (S : E → Set F) : Prop :=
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
def setValuedLimsup {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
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
def setValuedLiminf {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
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
def IsInnerSemicontinuousAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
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
def IsContinuousSetValuedAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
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
def IsLipschitzSetValuedOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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

end SetValuedDefs

/-! ### Properties of the Proximal Mapping (`TauCeti.moreauYosidaResolvent`) -/

section ProximalProperties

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
  have htop₀ : φ y₀ ≠ ⊤ := by
    rintro h
    have h0 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy₀ z₀
    rw [h, EReal.top_add_coe, top_le_iff] at h0
    rcases EReal.add_eq_top_iff.1 h0 with ⟨htopz, _⟩ | ⟨_, hcoetop⟩
    · exact hz₀ htopz
    · exact absurd hcoetop (EReal.coe_ne_top _)
  have htop₁ : φ y₁ ≠ ⊤ := by
    rintro h
    have h1 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy₁ z₀
    rw [h, EReal.top_add_coe, top_le_iff] at h1
    rcases EReal.add_eq_top_iff.1 h1 with ⟨htopz, _⟩ | ⟨_, hcoetop⟩
    · exact hz₀ htopz
    · exact absurd hcoetop (EReal.coe_ne_top _)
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
  have hcoer : TauCeti.moreauYosida (fun z ↦ (f z : EReal)) (τ + 1) 0 ≠ ⊥ := by
    have hle : (c : EReal) ≤ TauCeti.moreauYosida (fun z ↦ (f z : EReal)) (τ + 1) 0 :=
      TauCeti.le_moreauYosida_iff.2 fun y _ ↦
        (EReal.coe_le_coe_iff.2 (hc y)).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    intro hbot
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot c hle
  exact TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous (x := x) hlsc
    (lt_add_one τ) hcoer

/-- **Outer semicontinuity of the proximal mapping** (Rockafellar–Wets, Example 5.23): for a
continuous function `f : ℝ → ℝ` and `τ > 0`, `TauCeti.moreauYosidaResolvent` is outer
semicontinuous at every `xBar : ℝ`. -/
theorem isOuterSemicontinuousAt_moreauYosidaResolvent {f : ℝ → ℝ} (hf : Continuous f)
    {τ : ℝ≥0} (hτ : 0 < τ) (xBar : ℝ) :
    Dynamics.IsOuterSemicontinuousAt (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ)
      xBar := by
  intro xs ys y hxs hmem hys
  rw [mem_moreauYosidaResolvent_coe_real_iff hτ]
  intro z
  have hseq : ∀ n, f (ys n) + (xs n - ys n) ^ 2 / (2 * (τ : ℝ)) ≤
      f z + (xs n - z) ^ 2 / (2 * (τ : ℝ)) :=
    fun n ↦ (mem_moreauYosidaResolvent_coe_real_iff hτ).1 (hmem n) z
  have hlhs : Tendsto (fun n ↦ f (ys n) + (xs n - ys n) ^ 2 / (2 * (τ : ℝ))) atTop
      (𝓝 (f y + (xBar - y) ^ 2 / (2 * (τ : ℝ)))) :=
    (hf.continuousAt.tendsto.comp hys).add (((hxs.sub hys).pow 2).div_const _)
  have hrhs : Tendsto (fun n ↦ f z + (xs n - z) ^ 2 / (2 * (τ : ℝ))) atTop
      (𝓝 (f z + (xBar - z) ^ 2 / (2 * (τ : ℝ)))) :=
    tendsto_const_nhds.add (((hxs.sub_const z).pow 2).div_const _)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)

/-- **Local boundedness of the proximal mapping** (Rockafellar–Wets, Example 5.23): for a
continuous function `f : ℝ → ℝ` bounded below on `ℝ` and `τ > 0`, `TauCeti.moreauYosidaResolvent`
is locally bounded on `ℝ`. -/
theorem isLocallyBoundedSetValued_moreauYosidaResolvent {f : ℝ → ℝ}
    {c : ℝ} (hc : ∀ z : ℝ, c ≤ f z) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsLocallyBoundedSetValued (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ) := by
  intro x u hx hu
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℝ) |>.1 hx
  have hR_nonneg : 0 ≤ R := by
    have : |x 0| < R := by simpa [Real.dist_eq] using hR (mem_range_self 0)
    linarith [abs_nonneg (x 0)]
  have hτ_pos : (0 : ℝ) < 2 * (τ : ℝ) := by have := NNReal.coe_pos.2 hτ; positivity
  let M : ℝ := 2 * (τ : ℝ) * (max 0 (f 0 - c) + R ^ 2 / (2 * (τ : ℝ)))
  have hM : 0 ≤ M := by positivity
  rw [Metric.isBounded_iff_subset_ball (0 : ℝ)]
  refine ⟨R + Real.sqrt M + 1, ?_⟩
  rintro _ ⟨ν, rfl⟩
  have hxν : |x ν| < R := by simpa [Real.dist_eq] using hR (mem_range_self ν)
  have hopt := (mem_moreauYosidaResolvent_coe_real_iff hτ).1 (hu ν) 0
  have hxν_sq : (x ν - 0) ^ 2 / (2 * (τ : ℝ)) ≤ R ^ 2 / (2 * (τ : ℝ)) := by
    rw [sub_zero]
    have hsq_le : x ν ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (x ν)]
      exact sq_le_sq.2 (by rw [abs_of_nonneg hR_nonneg, abs_abs]; exact hxν.le)
    exact div_le_div_of_nonneg_right hsq_le hτ_pos.le
  have hsq : (x ν - u ν) ^ 2 ≤ M := by
    have h1 : (x ν - u ν) ^ 2 / (2 * (τ : ℝ)) ≤ max 0 (f 0 - c) + R ^ 2 / (2 * (τ : ℝ)) := by
      have hc_u := hc (u ν)
      have hmax := le_max_right (0 : ℝ) (f 0 - c)
      linarith
    calc (x ν - u ν) ^ 2 = 2 * (τ : ℝ) * ((x ν - u ν) ^ 2 / (2 * (τ : ℝ))) := by
          field_simp [hτ_pos.ne']
      _ ≤ 2 * (τ : ℝ) * (max 0 (f 0 - c) + R ^ 2 / (2 * (τ : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hτ_pos.le
  have habs_diff : |x ν - u ν| ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have htri : |u ν| ≤ |x ν| + |x ν - u ν| := by
    calc |u ν| = |x ν - (x ν - u ν)| := by ring_nf
      _ ≤ |x ν| + |x ν - u ν| := abs_sub _ _
  linarith

/-! ### Differentiability and Regular Subgradients (Fact 2.3) -/

/-- **Regular subdifferential of a differentiable real function** (Rockafellar–Wets, Exercise 8.8):
if `f : ℝ → ℝ` has derivative `d` at `x`, then `VariationalAnalysis.innerFrechetSubdiff` of
`z ↦ (f z : EReal)` at `x` is the singleton `{d}`. -/
theorem hasDerivAt_innerFrechetSubdiff_coe_eq_singleton {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x = {d} := by
  ext g
  rw [Set.mem_singleton_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  refine ⟨fun h ↦ ?_, fun hgd ε hε ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁, hsub⟩ := h (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hder⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf.tendsto_slope_zero
        (ε / 2) (half_pos hε)
      let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
      have ht : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
      have ht₁ : |(x + t) - x| < δ₁ := by
        rw [add_sub_cancel_left, abs_of_pos ht]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      have ht₂ : dist t 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
      have h1 := hsub (x + t) ht₁
      rw [add_sub_cancel_left, abs_of_pos ht] at h1
      have h2 := hder ht.ne' ht₂
      rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, abs_lt] at h2
      have h2a : (f (x + t) - f x) / t < d + ε / 2 := by linarith [h2.2]
      have h2' : f (x + t) - f x < (d + ε / 2) * t := (div_lt_iff₀ ht).1 h2a
      have h3 : (g - ε / 2) * t < (d + ε / 2) * t := by linarith
      have h4 : g - ε / 2 < d + ε / 2 := (mul_lt_mul_iff_left₀ ht).1 h3
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁, hsub⟩ := h (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hder⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf.tendsto_slope_zero
        (ε / 2) (half_pos hε)
      let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
      have ht : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
      have ht₁ : |(x - t) - x| < δ₁ := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      have ht₂ : dist (-t) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
      have h1 := hsub (x - t) ht₁
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht] at h1
      have h2 := hder (neg_ne_zero.2 ht.ne') ht₂
      rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, ← sub_eq_add_neg, abs_lt] at h2
      have h2a : d - ε / 2 < (f (x - t) - f x) / -t := by linarith [h2.1]
      have h2' : f (x - t) - f x < -(d - ε / 2) * t := by
        have hneg : -t < 0 := neg_lt_zero.2 ht
        have := (lt_div_iff_of_neg hneg).1 h2a
        linarith
      have h3 : g * (-t) - (ε / 2) * t < -(d - ε / 2) * t := by linarith
      have h4 : (-g - ε / 2) * t < (-d + ε / 2) * t := by linarith
      have h5 : -g - ε / 2 < -d + ε / 2 := (mul_lt_mul_iff_left₀ ht).1 h4
      linarith
  · subst hgd
    obtain ⟨δ, hδ, hder⟩ := Metric.tendsto_nhdsWithin_nhds.1 hf.tendsto_slope_zero ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · have hy0 : dist (y - x) 0 < δ := by simpa [Real.dist_eq] using hy
      have h1 := hder (sub_ne_zero.2 hyx) hy0
      rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, add_sub_cancel, abs_lt] at h1
      have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
      have hbound : -ε ≤ (f y - f x - g * (y - x)) / |y - x| := by
        rcases lt_trichotomy (y - x) 0 with hlt | heq | hgt
        · rw [abs_of_neg hlt, div_neg, neg_le_iff_add_nonneg]
          have hdiv : (f y - f x) / (y - x) - g ≤ ε := h1.2.le
          have hmul : g * (y - x) + ε * (y - x) ≤ f y - f x := by
            have := (div_le_iff_of_neg hlt).1 (by linarith : (f y - f x) / (y - x) ≤ g + ε)
            linarith
          have hdiv2 : (f y - f x - g * (y - x)) / (y - x) ≤ ε :=
            (div_le_iff_of_neg hlt).2 (by linarith)
          linarith
        · exact absurd heq (sub_ne_zero.2 hyx)
        · rw [abs_of_pos hgt]
          have hdiv : -ε ≤ (f y - f x) / (y - x) - g := h1.1.le
          have hmul : (g - ε) * (y - x) ≤ f y - f x :=
            (le_div_iff₀ hgt).1 (by linarith : g - ε ≤ (f y - f x) / (y - x))
          refine (le_div_iff₀ hgt).2 ?_
          linarith
      have hmul := (le_div_iff₀ hpos).1 hbound
      linarith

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

/-- **Single-valuedness of Lipschitz proximal mappings** (Corollary 2.15): for a proper
function on `ℝⁿ`, if `TauCeti.moreauYosidaResolvent` is Lipschitz continuous on an open ball
`Metric.ball xBar ε`, then it is single-valued on `Metric.ball xBar ε`. -/
theorem exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {xBar : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hlip : IsLipschitzSetValuedOn (TauCeti.moreauYosidaResolvent φ τ) (Metric.ball xBar ε))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball xBar ε) :
    ∃! y, y ∈ TauCeti.moreauYosidaResolvent φ τ x :=
  exists_unique_mem_of_isMonotone_of_isLipschitzOn
    (isMonotoneSetValued_moreauYosidaResolvent hφ hτ) hlip hx

end ProximalProperties

end Papers.arxiv_2609_23279
