module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2602_09505.PseudoinverseRegularization
public import Papers.arxiv_2602_09505.SelfAdjointMultiplication
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Singular Value Expansion Existence, Spectral Regularization, and Compact Specialization

This file establishes under standard Lean axioms the existence of the singular value expansion
`T = W [σ] V*` for injective bounded linear operators on separable Hilbert spaces, the general
spectral regularization theorem for bounded multiplication filters `R_α = V [σ⁻¹ q(α, σ)] W*`,
a compiling counterexample on an infinite-dimensional separable real Hilbert space demonstrating
the boundary discrepancy at `σ = 0` between filter hypotheses `(A2)` and `(A3)`, and the
discrete singular value expansion and spectral regularization corollary for injective compact
operators together with its counting-measure realization.

## Main declarations

* `Papers.arxiv_2602_09505.singularValueExpansionOfInjective`,
  `Papers.arxiv_2602_09505.nonempty_singularValueExpansion`,
  `Papers.arxiv_2602_09505.exists_singularValueExpansion`,
  `Papers.arxiv_2602_09505.exists_singularValueExpansion_real`: existence of a singular value
  expansion `T = W [σ] V*` over a Polish Borel measure space with finite (hence `σ`-finite)
  measure for any injective bounded linear operator `T : F →L[𝕜] G` with separable domain `F`.
* `Papers.arxiv_2602_09505.not_exists_filter_bound_and_limit_at_zero`,
  `Papers.arxiv_2602_09505.tikhonov_filter_counterexample_at_zero`: impossibility of
  simultaneously satisfying `(A2)` and `(A3)` at `s = 0`, together with an explicit ill-posed
  injective operator on `Lp ℝ 2 (Measure.restrict volume (Set.Ioo 0 1))` witnessing this for the
  Tikhonov filter `s² / (α + s²)`.
* `Papers.arxiv_2602_09505.spectralFilterSymbol`,
  `Papers.arxiv_2602_09505.spectralRegOp`,
  `Papers.arxiv_2602_09505.norm_spectralRegOp_le`,
  `Papers.arxiv_2602_09505.tendsto_spectralRegOp_unboundedMoorePenrose`,
  `Papers.arxiv_2602_09505.isRegularization_spectralRegOp`: spectral regularization operators
  `R_α = V [σ⁻¹ q(α, σ)] W*`, operator-norm bound `‖R_α‖ ≤ c_α`, pointwise convergence to `T†`
  on `D(T†)`, and regularization of `T†`.
* `Papers.arxiv_2602_09505.CompactSingularExpansion`,
  `Papers.arxiv_2602_09505.exists_compactSingularExpansion`,
  `Papers.arxiv_2602_09505.exists_nat_compactSingularExpansion`: discrete singular value
  expansion for injective compact operators on Hilbert spaces.
* `Papers.arxiv_2602_09505.compactSpectralRegOp`,
  `Papers.arxiv_2602_09505.hasSum_compactSpectralRegOp`,
  `Papers.arxiv_2602_09505.norm_compactSpectralRegOp_le`,
  `Papers.arxiv_2602_09505.tendsto_compactSpectralRegOp_unboundedMoorePenrose`,
  `Papers.arxiv_2602_09505.isRegularization_compactSpectralRegOp`,
  `Papers.arxiv_2602_09505.CompactSingularExpansion.toSingularValueExpansion`: compact spectral
  regularization series, norm bound, pointwise convergence, regularization property, and
  counting-measure `SingularValueExpansion` realization.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 334–540):
* Section 2.1 (`\label{sve}`, lines 334–351): `singularValueExpansionOfInjective`,
  `nonempty_singularValueExpansion`, `exists_singularValueExpansion`,
  `exists_singularValueExpansion_real`.
* Section 2.1 (`\label{spectral-reg}`, lines 408–493): `spectralFilterSymbol`, `spectralRegOp`,
  `norm_spectralRegOp_le`, `tendsto_spectralRegOp_unboundedMoorePenrose`,
  `isRegularization_spectralRegOp`.
* Section 2.1 (`\label{spectral-reg-compact}` and preceding counting-measure discussion,
  lines 495–540): `CompactSingularExpansion`, `exists_compactSingularExpansion`,
  `exists_nat_compactSingularExpansion`, `CompactSingularExpansion.toSingularValueExpansion`,
  `compactSpectralRegOp`, `hasSum_compactSpectralRegOp`, `norm_compactSpectralRegOp_le`,
  `tendsto_compactSpectralRegOp_unboundedMoorePenrose`, `isRegularization_compactSpectralRegOp`.

## Formalization Notes

In `arXiv:2602.09505v1`, Section 2.1, Theorem 2 (`\label{spectral-reg}`, lines 419–430),
Assumption `(A2)` (`|q(α, σ)| ≤ c_α σ`) and Assumption `(A3)` (`\lim_{α ↓ 0} q(α, σ) = 1`) are
both quantified over `σ ∈ ℝ_+ = [0, ∞)` rather than `σ ∈ ℝ_+^* = (0, ∞)`. Evaluating `(A2)` at
`σ = 0` forces `q(α, 0) = 0` for all `α > 0`, whose right-hand limit at `0` is `0 ≠ 1`,
contradicting `(A3)` at `σ = 0` (`not_exists_filter_bound_and_limit_at_zero` and
`tikhonov_filter_counterexample_at_zero`). Because `σ > 0` `μ`-almost everywhere in every
singular value expansion, restricting `(A2)` and `(A3)` (and `(A1)`) to `s > 0` makes the
statement consistent and suffices for the dominated-convergence proof
(`tendsto_spectralRegOp_unboundedMoorePenrose`, `isRegularization_spectralRegOp`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Topology TopologicalSpace
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2602_09505

/-! ### Part 1: Existence of the singular value expansion -/

section SVEExistence

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Polar factor of an injective bounded operator `T : F →L[𝕜] G` bundled as a linear isometry
`F →ₗᵢ[𝕜] G`. -/
def polarIsometryOfInjective (T : F →L[𝕜] G) (hT : Function.Injective T) : F →ₗᵢ[𝕜] G :=
  { T.polarFactor.toLinearMap with
    norm_map' := T.norm_polarFactor_apply_of_injective hT }

@[simp]
theorem polarIsometryOfInjective_apply (T : F →L[𝕜] G) (hT : Function.Injective T)
    (x : F) :
    polarIsometryOfInjective T hT x = T.polarFactor x :=
  rfl

/-- Canonical singular value expansion `T = W [σ] V*` over the Polish Borel space `ℕ × ℝ` for an
injective bounded linear operator `T : F →L[𝕜] G` whose source Hilbert space `F` is separable. -/
def singularValueExpansionOfInjective [SeparableSpace F] (T : F →L[𝕜] G)
    (hT : Function.Injective T) : SingularValueExpansion T :=
  let hex := exists_positive_injective_l2MultEquiv T.modulus T.isPositive_modulus
    (LinearMap.ker_eq_bot.mp (T.ker_modulus.trans (LinearMap.ker_eq_bot.mpr hT)))
  let μ : Measure (ℕ × ℝ) := hex.choose
  let _ : SigmaFinite μ := hex.choose_spec.choose_spec.choose
  let V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F := hex.choose_spec.choose_spec.choose_spec.choose
  let σ : ℕ × ℝ → ℝ := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Upol : F →ₗᵢ[𝕜] G := polarIsometryOfInjective T hT
  { M := ℕ × ℝ
    μ := μ
    V := V
    W := Upol.comp V.toLinearIsometry
    σ := σ
    measurable_σ := by exact hspec.1
    memLp_σ := by exact hspec.2.1
    ae_pos_σ := by exact Eventually.of_forall hspec.2.2.2.1
    factorization := by
      have hintertwine : (V.symm : F →L[𝕜] Lp 𝕜 2 μ) ∘L T.modulus ∘L (V : Lp 𝕜 2 μ →L[𝕜] F) =
          l2BoundedMult μ (fun p ↦ (σ p : 𝕜)) (memLp_ofReal hspec.2.1) := by
        rw [eq_l2BoundedMult_iff]
        intro h
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hspec.2.2.2.2.2 h
      ext x
      have hmul : l2BoundedMult μ (fun p ↦ (σ p : 𝕜)) (memLp_ofReal hspec.2.1) (V.symm x) =
          V.symm (T.modulus x) := by
        have hx := DFunLike.congr_fun hintertwine.symm (V.symm x)
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, V.apply_symm_apply] using hx
      change T x =
        Upol (V (l2BoundedMult μ (fun p ↦ (σ p : 𝕜)) (memLp_ofReal hspec.2.1) (V.symm x)))
      rw [hmul, V.apply_symm_apply, polarIsometryOfInjective_apply, T.polarFactor_modulus_apply]
    range_W := by
      have hrng : (Upol.comp V.toLinearIsometry).range = T.polarFactor.range := by
        ext y
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨V u, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨V.symm x, by simp [Upol]⟩
      exact hrng.trans T.range_polarFactor }

/-- Every injective bounded linear operator `T : F →L[𝕜] G` from a separable Hilbert space `F` to
a Hilbert space `G` admits a singular value expansion. -/
theorem nonempty_singularValueExpansion [SeparableSpace F] (T : F →L[𝕜] G)
    (hT : Function.Injective T) : Nonempty (SingularValueExpansion T) :=
  ⟨singularValueExpansionOfInjective T hT⟩

/-- Existence of the singular value expansion `T = W [σ] V*` over a Polish second-countable Borel
space `(M, μ)` with a finite (hence `σ`-finite) measure, unitary `V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F`,
isometry `W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G` with `\mathrm{ran}\,W = \overline{\mathrm{ran}\,T}`, and
essentially bounded measurable `μ`-a.e. strictly positive multiplier `σ : M → ℝ`. -/
theorem exists_singularValueExpansion [SeparableSpace F] (T : F →L[𝕜] G)
    (hT : Function.Injective T) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : PolishSpace M) (_ : SecondCountableTopology M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (μ : Measure M) (_ : IsFiniteMeasure μ)
      (_ : SigmaFinite μ) (V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F) (W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G) (σ : M → ℝ)
      (hσ : MemLp σ ∞ μ),
      Measurable σ ∧ (∀ᵐ x ∂μ, 0 < σ x) ∧
      T = W.toContinuousLinearMap ∘L
        l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) (memLp_ofReal hσ) ∘L
        (V.symm : F →L[𝕜] Lp 𝕜 2 μ) ∧
      W.range = T.range.topologicalClosure := by
  obtain ⟨μ, hfin, hsig, V, σ, hmeas, hmem, _, hpos, _, hintertwine⟩ :=
    exists_positive_injective_l2MultEquiv T.modulus T.isPositive_modulus
      (LinearMap.ker_eq_bot.mp (T.ker_modulus.trans (LinearMap.ker_eq_bot.mpr hT)))
  let Upol : F →ₗᵢ[𝕜] G := polarIsometryOfInjective T hT
  let W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G := Upol.comp V.toLinearIsometry
  refine ⟨ℕ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, hfin, hsig, V, W, σ, hmem, hmeas, Eventually.of_forall hpos, ?_, ?_⟩
  · have hmult : (V.symm : F →L[𝕜] Lp 𝕜 2 μ) ∘L T.modulus ∘L (V : Lp 𝕜 2 μ →L[𝕜] F) =
        l2BoundedMult μ (fun p ↦ (σ p : 𝕜)) (memLp_ofReal hmem) := by
      rw [eq_l2BoundedMult_iff]
      intro h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hintertwine h
    ext x
    have hx := DFunLike.congr_fun hmult.symm (V.symm x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, V.apply_symm_apply] at hx
    change T x = Upol (V (l2BoundedMult μ (fun p ↦ (σ p : 𝕜)) (memLp_ofReal hmem) (V.symm x)))
    rw [hx, V.apply_symm_apply, polarIsometryOfInjective_apply, T.polarFactor_modulus_apply]
  · have hrng : W.range = T.polarFactor.range := by
      ext y
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨V u, hu⟩, fun ⟨x, hx⟩ ↦ ⟨V.symm x, by simpa [W, Upol] using hx⟩⟩
    exact hrng.trans T.range_polarFactor

/-- Real-Hilbert-space specialization of the singular value expansion existence theorem: for every
injective bounded linear operator `T : F₁ →L[ℝ] G₁` from a separable real Hilbert space `F₁` to a
real Hilbert space `G₁`, there exist a Polish Borel space `(M, μ)`, a unitary operator
`V : Lp ℝ 2 μ ≃ₗᵢ[ℝ] F₁`, an isometry `W : Lp ℝ 2 μ →ₗᵢ[ℝ] G₁` with
`\mathrm{ran}\,W = \overline{\mathrm{ran}\,T}`, and an essentially bounded measurable `μ`-a.e.
strictly positive function `σ : M → ℝ` such that `T = W [σ] V*`. -/
theorem exists_singularValueExpansion_real {F₁ G₁ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁] [SeparableSpace F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (T : F₁ →L[ℝ] G₁) (hT : Function.Injective T) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : PolishSpace M) (_ : SecondCountableTopology M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (μ : Measure M) (_ : IsFiniteMeasure μ)
      (_ : SigmaFinite μ) (V : Lp ℝ 2 μ ≃ₗᵢ[ℝ] F₁) (W : Lp ℝ 2 μ →ₗᵢ[ℝ] G₁) (σ : M → ℝ)
      (hσ : MemLp σ ∞ μ),
      Measurable σ ∧ (∀ᵐ x ∂μ, 0 < σ x) ∧
      T = W.toContinuousLinearMap ∘L l2BoundedMult μ σ hσ ∘L (V.symm : F₁ →L[ℝ] Lp ℝ 2 μ) ∧
      W.range = T.range.topologicalClosure := by
  simpa using exists_singularValueExpansion (𝕜 := ℝ) T hT

end SVEExistence

/-! ### Part 2: Spectral regularization and boundary counterexample at `σ = 0` -/

section BoundaryCounterexample

/-- No scalar filter `q : ℝ → ℝ → 𝕜` can simultaneously satisfy the linear bound
`‖q α s‖ ≤ c_α * s` for all `s ≥ 0` and the right-hand limit `q α s → 1` as `α → 0⁺` for all
`s ≥ 0`: evaluating the linear bound at `s = 0` forces `q α 0 = 0` for every `α > 0`. -/
theorem not_exists_filter_bound_and_limit_at_zero (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ q : ℝ → ℝ → 𝕜,
      (∀ α > 0, ∃ c > 0, ∀ s ≥ 0, ‖q α s‖ ≤ c * s) ∧
      (∀ s ≥ 0, Tendsto (fun α : ℝ ↦ q α s) (𝓝[>] 0) (𝓝 1)) := by
  rintro ⟨q, hA2, hA3⟩
  have hev0 : (fun α : ℝ ↦ q α 0) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : 𝕜) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    obtain ⟨c, _, hc⟩ := hA2 α hα
    have hle : ‖q α 0‖ ≤ 0 := by simpa using hc 0 le_rfl
    exact norm_le_zero_iff.mp hle
  have ht0 : Tendsto (fun α : ℝ ↦ q α 0) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' hev0.symm
  have ht1 : Tendsto (fun α : ℝ ↦ q α 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := hA3 0 le_rfl
  exact zero_ne_one (tendsto_nhds_unique ht0 ht1)

private lemma separableSpace_lp_restrict_Ioo :
    SeparableSpace (Lp ℝ 2 (Measure.restrict volume (Set.Ioo (0 : ℝ) 1))) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  let ν : Measure S := volume.comap ((↑) : S → ℝ)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply ((↑) : S → ℝ) Subtype.val_injective
      (fun _ ht ↦ measurableSet_Icc.subtype_image ht) _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, S,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.one_lt_top]
  have hd : DenseRange (ContinuousMap.toLp 2 ν ℝ : C(S, ℝ) →L[ℝ] Lp ℝ 2 ν) :=
    ContinuousMap.toLp_denseRange (α := S) (E := ℝ) (p := 2) ν ℝ (by norm_num)
  have hsep_ν : SeparableSpace (Lp ℝ 2 ν) :=
    hd.separableSpace (ContinuousMap.toLp 2 ν ℝ).continuous
  let e₁ : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.restrict volume S) :=
    (Lp.comapSubtypeEquivₗᵢ ℝ volume measurableSet_Icc).symm
  have hsep_Icc : SeparableSpace (Lp ℝ 2 (Measure.restrict volume S)) :=
    e₁.surjective.denseRange.separableSpace e₁.continuous
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- The identity function `id : ℝ → ℝ` is essentially bounded (`MemLp id ∞`) on `(0, 1)`. -/
theorem memLp_id_restrict_Ioo :
    MemLp (id : ℝ → ℝ) ∞ (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)) := by
  refine memLp_top_of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

/-- Intended-domain witness on the infinite-dimensional separable real Hilbert space
`Lp ℝ 2 (Measure.restrict volume (Set.Ioo 0 1))`: the coordinate multiplication operator `T` is
bounded, injective, and ill-posed with non-closed range and singular-value multiplier `σ(x) = x`
not essentially bounded away from zero, while the Tikhonov filter `q(α, s) = s² / (α + s²)`
satisfies uniform boundedness and `|q(α, s)| ≤ c_α s` for all `s ≥ 0` and converges to `1` as
`α → 0⁺` for every `s > 0`, yet fails to converge to `1` for all `s ≥ 0`. -/
theorem tikhonov_filter_counterexample_at_zero :
    let μ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
    let H := Lp ℝ 2 μ
    let T : H →L[ℝ] H := l2BoundedMult μ (id : ℝ → ℝ) memLp_id_restrict_Ioo
    let q : ℝ → ℝ → ℝ := fun α s ↦ s ^ 2 / (α + s ^ 2)
    SeparableSpace H ∧
    ¬ FiniteDimensional ℝ H ∧
    Function.Injective T ∧
    ¬ IsClosed (T.range : Set H) ∧
    (∃ E : SingularValueExpansion T, ¬ ∃ ε > 0, ∀ᵐ x ∂E.μ, ε ≤ E.σ x) ∧
    (∃ M > 0, ∀ α > 0, ∀ s ≥ 0, ‖q α s‖ ≤ M) ∧
    (∀ α > 0, ∃ c > 0, ∀ s ≥ 0, ‖q α s‖ ≤ c * s) ∧
    (∀ s > 0, Tendsto (fun α : ℝ ↦ q α s) (𝓝[>] 0) (𝓝 1)) ∧
    ¬ (∀ s ≥ 0, Tendsto (fun α : ℝ ↦ q α s) (𝓝[>] 0) (𝓝 1)) := by
  dsimp only
  set μ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  set T := l2BoundedMult μ (id : ℝ → ℝ) memLp_id_restrict_Ioo
  set q : ℝ → ℝ → ℝ := fun α s ↦ s ^ 2 / (α + s ^ 2)
  have hpos : ∀ᵐ x ∂μ, 0 < (id : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hx.1
  let E : SingularValueExpansion T :=
    SingularValueExpansion.ofBoundedMult μ measurable_id memLp_id_restrict_Ioo hpos
      memLp_id_restrict_Ioo
  have hnot_bdd : ¬ ∃ ε > 0, ∀ᵐ x ∂E.μ, ε ≤ E.σ x := by
    rintro ⟨ε, hε, hae⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hsub_Ioo : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨hx.1, hx.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
    have hsub_bad : Set.Ioo (0 : ℝ) δ ⊆ {x : ℝ | ¬ ε ≤ x} := fun x hx hle ↦ by
      have hx_lt : x < ε / 2 := hx.2.trans_le (min_le_left _ _)
      linarith
    have hzero : μ {x : ℝ | ¬ ε ≤ x} = 0 := ae_iff.mp hae
    have hμδ_zero : μ (Set.Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub_bad hzero
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Ioo,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hμδ_zero
    linarith
  have hnot_closed : ¬ IsClosed (T.range : Set (Lp ℝ 2 μ)) :=
    E.not_isClosed_range_iff_not_ae_bddBelow.mpr hnot_bdd
  have hA2 : ∀ α > 0, ∃ c > 0, ∀ s ≥ 0, ‖q α s‖ ≤ c * s := fun α hα ↦ by
    refine ⟨(2 * Real.sqrt α)⁻¹, inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hα)),
      fun s hs ↦ ?_⟩
    have hden : 0 < α + s ^ 2 := by positivity
    have hq_nonneg : 0 ≤ q α s := div_nonneg (sq_nonneg s) hden.le
    rw [Real.norm_eq_abs, abs_of_nonneg hq_nonneg, div_le_iff₀ hden]
    have hsqrt_pos : 0 < 2 * Real.sqrt α := mul_pos two_pos (Real.sqrt_pos.mpr hα)
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
    have hsq : 2 * Real.sqrt α * s ≤ α + s ^ 2 := by
      nlinarith [sq_nonneg (s - Real.sqrt α), Real.sq_sqrt hα.le]
    nlinarith [hs, hsq]
  refine ⟨separableSpace_lp_restrict_Ioo,
    L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo ⟨1 / 2, by norm_num⟩,
    E.injective_T, hnot_closed, ⟨E, hnot_bdd⟩, ?_, hA2, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun α hα s _ ↦ ?_⟩
    have hden : 0 < α + s ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg s) hden.le), div_le_one hden]
    linarith
  · intro s hs
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    have hcont : Tendsto (fun α : ℝ ↦ s ^ 2 / (α + s ^ 2)) (𝓝 0) (𝓝 (s ^ 2 / (0 + s ^ 2))) :=
      tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) (by simpa using hs2)
    rw [zero_add, div_self hs2] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · intro hA3
    exact not_exists_filter_bound_and_limit_at_zero ℝ ⟨q, hA2, hA3⟩

end BoundaryCounterexample

section SpectralRegularization

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Spectral filter multiplier symbol `x ↦ (σ(x) : 𝕜)⁻¹ * q(α, σ(x))` associated with a filter
family `q : ℝ → ℝ → 𝕜` and singular-value function `σ : M → ℝ`. -/
def spectralFilterSymbol {M : Type*} (q : ℝ → ℝ → 𝕜) (σ : M → ℝ) (α : ℝ) (x : M) : 𝕜 :=
  (σ x : 𝕜)⁻¹ * q α (σ x)

/-- Definitional formula for `spectralFilterSymbol`. -/
theorem spectralFilterSymbol_def {M : Type*} (q : ℝ → ℝ → 𝕜) (σ : M → ℝ) (α : ℝ) :
    spectralFilterSymbol q σ α = fun x ↦ (σ x : 𝕜)⁻¹ * q α (σ x) :=
  rfl

@[simp, grind =]
theorem spectralFilterSymbol_apply {M : Type*} (q : ℝ → ℝ → 𝕜) (σ : M → ℝ) (α : ℝ) (x : M) :
    spectralFilterSymbol q σ α x = (σ x : 𝕜)⁻¹ * q α (σ x) :=
  rfl

/-- Measurability of `spectralFilterSymbol q E.σ α` when `q α` is Borel measurable. -/
theorem measurable_spectralFilterSymbol {T : F →L[𝕜] G} (E : SingularValueExpansion T)
    {q : ℝ → ℝ → 𝕜} {α : ℝ} (hq : Measurable (q α)) :
    Measurable (spectralFilterSymbol q E.σ α) :=
  ((RCLike.continuous_ofReal.measurable.comp E.measurable_σ).inv).mul (hq.comp E.measurable_σ)

/-- Under the linear filter bound `‖q α s‖ ≤ c * s` for `s > 0`, the symbol
`spectralFilterSymbol q E.σ α` is `E.μ`-almost everywhere bounded in norm by `c`. -/
theorem ae_norm_spectralFilterSymbol_le {T : F →L[𝕜] G} (E : SingularValueExpansion T)
    {q : ℝ → ℝ → 𝕜} {α c : ℝ} (hc : ∀ s > 0, ‖q α s‖ ≤ c * s) :
    ∀ᵐ x ∂E.μ, ‖spectralFilterSymbol q E.σ α x‖ ≤ c := by
  filter_upwards [E.ae_pos_σ] with x hpos
  rw [spectralFilterSymbol_apply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
  calc (E.σ x)⁻¹ * ‖q α (E.σ x)‖
      ≤ (E.σ x)⁻¹ * (c * E.σ x) :=
        mul_le_mul_of_nonneg_left (hc (E.σ x) hpos) (inv_nonneg.mpr hpos.le)
    _ = c := by rw [← mul_assoc, mul_comm (E.σ x)⁻¹ c, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Essential boundedness `spectralFilterSymbol q E.σ α ∈ L^∞(E.μ)` under measurability of `q α`
and a linear bound `‖q α s‖ ≤ c * s` on `(0, ∞)`. -/
theorem memLp_spectralFilterSymbol {T : F →L[𝕜] G} (E : SingularValueExpansion T)
    {q : ℝ → ℝ → 𝕜} {α c : ℝ} (hq : Measurable (q α)) (hc : ∀ s > 0, ‖q α s‖ ≤ c * s) :
    MemLp (spectralFilterSymbol q E.σ α) ∞ E.μ :=
  memLp_top_of_bound (measurable_spectralFilterSymbol E hq).aestronglyMeasurable c
    (ae_norm_spectralFilterSymbol_le E hc)

section CompleteCodomain

variable [CompleteSpace G]

/-- Spectral regularization operator family `R_α := V [σ⁻¹ q(α, σ)] W* : G →L[𝕜] F` for `α > 0`
(extended by `0` for `α ≤ 0`) associated with a singular value expansion `E` of `T` and a
measurable filter family `q : ℝ → ℝ → 𝕜` satisfying `‖q α s‖ ≤ c_α * s` on `(0, ∞)`. -/
def spectralRegOp {T : F →L[𝕜] G} (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s) (α : ℝ) : G →L[𝕜] F :=
  if hα : 0 < α then
    (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
      l2BoundedMult E.μ (spectralFilterSymbol q E.σ α)
        (memLp_spectralFilterSymbol E (hq_meas α hα) (hA2 α hα).choose_spec.2) ∘L
      E.W.toContinuousLinearMap.adjoint
  else 0

/-- Definitional formula for `spectralRegOp`. -/
theorem spectralRegOp_def {T : F →L[𝕜] G} (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s) (α : ℝ) :
    spectralRegOp E q hq_meas hA2 α =
      if hα : 0 < α then
        (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
          l2BoundedMult E.μ (spectralFilterSymbol q E.σ α)
            (memLp_spectralFilterSymbol E (hq_meas α hα) (hA2 α hα).choose_spec.2) ∘L
          E.W.toContinuousLinearMap.adjoint
      else 0 :=
  rfl

/-- Explicit factorization `R_α = V ∘L [σ⁻¹ q(α, σ)] ∘L W*` of `spectralRegOp` for `0 < α`. -/
theorem spectralRegOp_of_pos {T : F →L[𝕜] G} (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s) {α : ℝ} (hα : 0 < α)
    (hmem : MemLp (spectralFilterSymbol q E.σ α) ∞ E.μ :=
      memLp_spectralFilterSymbol E (hq_meas α hα) (hA2 α hα).choose_spec.2) :
    spectralRegOp E q hq_meas hA2 α =
      (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
        l2BoundedMult E.μ (spectralFilterSymbol q E.σ α) hmem ∘L
        E.W.toContinuousLinearMap.adjoint := by
  rw [spectralRegOp_def, dite_eq_left hα]

/-- For nonpositive parameters `α ≤ 0`, `spectralRegOp` is identically zero. -/
theorem spectralRegOp_of_le_zero {T : F →L[𝕜] G} (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s) {α : ℝ} (hα : α ≤ 0) :
    spectralRegOp E q hq_meas hA2 α = 0 := by
  rw [spectralRegOp_def, dite_eq_right_iff]
  intro hpos
  exact absurd hpos (not_lt.mpr hα)

/-- Operator-norm bound for spectral regularization: for `0 < α`, if `0 ≤ c` and
`‖q α s‖ ≤ c * s` for all `s > 0`, then `‖spectralRegOp E q hq_meas hA2 α‖ ≤ c`. -/
theorem norm_spectralRegOp_le {T : F →L[𝕜] G} (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s) {α c : ℝ} (hα : 0 < α)
    (hc0 : 0 ≤ c) (hc : ∀ s > 0, ‖q α s‖ ≤ c * s) :
    ‖spectralRegOp E q hq_meas hA2 α‖ ≤ c := by
  have hmem : MemLp (spectralFilterSymbol q E.σ α) ∞ E.μ :=
    memLp_spectralFilterSymbol E (hq_meas α hα) hc
  rw [spectralRegOp_of_pos E q hq_meas hA2 hα hmem]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun g ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, E.V.norm_map]
  calc ‖l2BoundedMult E.μ (spectralFilterSymbol q E.σ α) hmem
        (E.W.toContinuousLinearMap.adjoint g)‖
      ≤ c * ‖E.W.toContinuousLinearMap.adjoint g‖ :=
        norm_l2BoundedMult_apply_le_of_ae_bound E.μ hmem
          (ae_norm_spectralFilterSymbol_le E hc) _
    _ ≤ c * ‖g‖ := mul_le_mul_of_nonneg_left (E.norm_W_adjoint_le g) hc0

end CompleteCodomain

section CompleteBoth

variable [CompleteSpace F] [CompleteSpace G]

/-- Pointwise convergence of spectral regularization to the unbounded Moore–Penrose pseudoinverse:
under uniform filter boundedness `‖q α s‖ ≤ M` and pointwise filter convergence `q α s → 1` as
`α → 0⁺` for `s > 0`, `spectralRegOp E q hq_meas hA2 α g` converges to
`unboundedMoorePenrose T ⟨g, hg⟩` as `α → 0⁺` for every `g ∈ unboundedMoorePenroseDomain T`. -/
theorem tendsto_spectralRegOp_unboundedMoorePenrose {T : F →L[𝕜] G}
    (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA1 : ∃ M > 0, ∀ α > 0, ∀ s > 0, ‖q α s‖ ≤ M)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s)
    (hA3 : ∀ s > 0, Tendsto (fun α : ℝ ↦ q α s) (𝓝[>] 0) (𝓝 1))
    {g : G} (hg : g ∈ unboundedMoorePenroseDomain T) :
    Tendsto (fun α : ℝ ↦ spectralRegOp E q hq_meas hA2 α g) (𝓝[>] (0 : ℝ))
      (𝓝 (unboundedMoorePenrose T ⟨g, hg⟩)) := by
  obtain ⟨M, hM_pos, hM⟩ := hA1
  let f_dag : F := unboundedMoorePenrose T ⟨g, hg⟩
  let u : Lp 𝕜 2 E.μ := E.V.symm f_dag
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ 2) E.μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  let F_int : ℝ → E.M → ℝ := fun α x ↦ ‖(1 : 𝕜) - q α (E.σ x)‖ ^ 2 * ‖u x‖ ^ 2
  let bound : E.M → ℝ := fun x ↦ (1 + M) ^ 2 * ‖u x‖ ^ 2
  have hnorm_sq_eq : ∀ {α : ℝ}, 0 < α →
      ‖spectralRegOp E q hq_meas hA2 α g - f_dag‖ ^ 2 = ∫ x, F_int α x ∂E.μ := by
    intro α hα
    let hmem := memLp_spectralFilterSymbol E (hq_meas α hα) (hA2 α hα).choose_spec.2
    let m_g : Lp 𝕜 2 E.μ :=
      l2BoundedMult E.μ (spectralFilterSymbol q E.σ α) hmem (E.W.toContinuousLinearMap.adjoint g)
    have hdiff : E.V.symm (f_dag - spectralRegOp E q hq_meas hA2 α g) = u - m_g := by
      rw [spectralRegOp_of_pos E q hq_meas hA2 hα hmem, map_sub]
      simp [u, m_g]
    rw [norm_sub_rev, ← E.V.symm.norm_map, hdiff, norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
    have hint_inner :
        ∫ x, ⟪(u - m_g) x, (u - m_g) x⟫_𝕜 ∂E.μ =
          (((∫ x, F_int α x ∂E.μ : ℝ)) : 𝕜) := by
      have hae : (fun x ↦ ⟪(u - m_g) x, (u - m_g) x⟫_𝕜) =ᵐ[E.μ]
          fun x ↦ ((F_int α x : ℝ) : 𝕜) := by
        filter_upwards [Lp.coeFn_sub u m_g, E.symm_V_unboundedMoorePenrose_ae hg,
          l2BoundedMult_apply_ae E.μ (spectralFilterSymbol q E.σ α) hmem
            (E.W.toContinuousLinearMap.adjoint g)] with x hsub hu hm
        have hux : u x = (E.σ x : 𝕜)⁻¹ * (E.W.toContinuousLinearMap.adjoint g) x := hu
        have hmx : m_g x = q α (E.σ x) * u x := by
          rw [hm, spectralFilterSymbol_apply, hux]
          ring
        have hpt : (u - m_g) x = ((1 : 𝕜) - q α (E.σ x)) * u x := by
          rw [hsub, Pi.sub_apply, hmx, sub_mul, one_mul]
        dsimp only [F_int]
        rw [inner_self_eq_norm_sq_to_K, hpt, norm_mul, ← RCLike.ofReal_pow, mul_pow]
      rw [integral_congr_ae hae, integral_ofReal]
    rw [hint_inner, RCLike.ofReal_re]
  have hF_meas : ∀ᶠ α in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F_int α) E.μ := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hm1 : Measurable fun x ↦ ‖(1 : 𝕜) - q α (E.σ x)‖ ^ 2 :=
      ((continuous_const.measurable.sub ((hq_meas α hα).comp E.measurable_σ)).norm).pow_const 2
    exact hm1.aestronglyMeasurable.mul hint_u.aestronglyMeasurable
  have h_bound : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂E.μ, ‖F_int α x‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    filter_upwards [E.ae_pos_σ] with x hpos
    dsimp only [F_int, bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖(1 : 𝕜) - q α (E.σ x)‖ ≤ 1 + M :=
      (norm_sub_le 1 (q α (E.σ x))).trans (by rw [norm_one]; linarith [hM α hα (E.σ x) hpos])
    have h2 : ‖(1 : 𝕜) - q α (E.σ x)‖ ^ 2 ≤ (1 + M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h_lim : ∀ᵐ x ∂E.μ, Tendsto (fun α : ℝ ↦ F_int α x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [E.ae_pos_σ] with x hpos
    dsimp only [F_int]
    have hq_lim : Tendsto (fun α : ℝ ↦ (1 : 𝕜) - q α (E.σ x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub : Tendsto (fun α : ℝ ↦ (1 : 𝕜) - q α (E.σ x)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : 𝕜) - 1)) :=
        tendsto_const_nhds.sub (hA3 (E.σ x) hpos)
      rwa [sub_self] at hsub
    have hsq_lim : Tendsto (fun α : ℝ ↦ ‖(1 : 𝕜) - q α (E.σ x)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [norm_zero, zero_pow two_ne_zero] using hq_lim.norm.pow 2
    have hmul :
        Tendsto (fun α : ℝ ↦ ‖(1 : 𝕜) - q α (E.σ x)‖ ^ 2 * ‖u x‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖u x‖ ^ 2)) :=
      hsq_lim.mul_const (‖u x‖ ^ 2)
    rwa [zero_mul] at hmul
  have hint_tendsto : Tendsto (fun α : ℝ ↦ ∫ x, F_int α x ∂E.μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
        (hint_u.const_mul ((1 + M) ^ 2)) h_lim
  have hsq_tendsto :
      Tendsto (fun α : ℝ ↦ ‖spectralRegOp E q hq_meas hA2 α g - f_dag‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hint_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (hnorm_sq_eq hα).symm
  have hnorm_tendsto :
      Tendsto (fun α : ℝ ↦ ‖spectralRegOp E q hq_meas hA2 α g - f_dag‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun α ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

/-- Spectral regularization theorem: under `(A1)`, `(A2)`, and `(A3)` on `(0, ∞)`, the spectral
operator family `spectralRegOp E q hq_meas hA2` is a regularization of `unboundedMoorePenrose T`. -/
theorem isRegularization_spectralRegOp {T : F →L[𝕜] G}
    (E : SingularValueExpansion T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA1 : ∃ M > 0, ∀ α > 0, ∀ s > 0, ‖q α s‖ ≤ M)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s)
    (hA3 : ∀ s > 0, Tendsto (fun α : ℝ ↦ q α s) (𝓝[>] 0) (𝓝 1)) :
    IsRegularization T (spectralRegOp E q hq_meas hA2) :=
  isRegularization_of_tendsto_unboundedMoorePenrose T _ fun _ hg ↦
    tendsto_spectralRegOp_unboundedMoorePenrose E q hq_meas hA1 hA2 hA3 hg

end CompleteBoth

end SpectralRegularization

/-! ### Part 3: Compact operators, discrete singular expansions, and counting-measure SVE -/

section CompactSpectralRegularization

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Discrete singular value expansion `T x = ∑ᵢ (σᵢ ⟪fᵢ, x⟫) gᵢ` of an injective operator
`T : F →L[𝕜] G`, consisting of a Hilbert basis `f` of `F`, an orthonormal family `g` in `G` whose
closed linear span equals `\overline{\mathrm{ran}\,T}`, and a bounded strictly positive singular
value family `σ : ι → ℝ`. -/
structure CompactSingularExpansion {ι : Type*} (T : F →L[𝕜] G) where
  /-- Right singular Hilbert basis of the source space `F`. -/
  f : HilbertBasis ι 𝕜 F
  /-- Left singular orthonormal family in the target space `G`. -/
  g : ι → G
  /-- Orthonormality of `g`. -/
  orthonormal_g : Orthonormal 𝕜 g
  /-- Identification of the closed span of `g` with `\overline{\mathrm{ran}\,T}`. -/
  span_g : (Submodule.span 𝕜 (Set.range g)).topologicalClosure = T.range.topologicalClosure
  /-- Strictly positive singular values `σ : ι → ℝ`. -/
  σ : ι → ℝ
  /-- Strict positivity of each singular value `σ i`. -/
  pos_σ : ∀ i, 0 < σ i
  /-- Uniform upper bound on the singular values `σ i`. -/
  bdd_σ : ∃ B ≥ 0, ∀ i, σ i ≤ B
  /-- Pointwise unconditional singular-value series `T x = ∑ᵢ (σᵢ ⟪fᵢ, x⟫) gᵢ`. -/
  hasSum_apply : ∀ x : F, HasSum (fun i ↦ ((σ i : 𝕜) * ⟪f i, x⟫_𝕜) • g i) (T x)

namespace CompactSingularExpansion

variable {ι : Type*} {T : F →L[𝕜] G}

/-- Action of `T` on right singular basis vectors: `T (f i) = σ i • g i`. -/
theorem apply_f (C : CompactSingularExpansion (ι := ι) T) (i : ι) :
    T (C.f i) = (C.σ i : 𝕜) • C.g i := by
  classical
  refine (C.hasSum_apply (C.f i)).unique ?_
  convert hasSum_ite_eq i ((C.σ i : 𝕜) • C.g i) with j
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K,
      C.f.orthonormal.1 j]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), C.f.orthonormal.2 hji, mul_zero, zero_smul]

/-- Inner product with a left singular vector: `⟪g i, T x⟫ = σ i * ⟪f i, x⟫`. -/
theorem inner_g_apply (C : CompactSingularExpansion (ι := ι) T) (i : ι) (x : F) :
    ⟪C.g i, T x⟫_𝕜 = (C.σ i : 𝕜) * ⟪C.f i, x⟫_𝕜 := by
  classical
  have hsum := (innerSL 𝕜 (C.g i)).hasSum (C.hasSum_apply x)
  refine hsum.unique ?_
  convert hasSum_ite_eq i ((C.σ i : 𝕜) * ⟪C.f i, x⟫_𝕜) with j
  simp only [innerSL_apply_apply, inner_smul_right]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K,
      C.orthonormal_g.1 j]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), C.orthonormal_g.2 (Ne.symm hji), mul_zero]

/-- Any operator admitting a `CompactSingularExpansion` is injective. -/
theorem injective_T (C : CompactSingularExpansion (ι := ι) T) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply C.f.repr.injective
  rw [map_zero]
  ext i
  rw [lp.coeFn_zero, Pi.zero_apply, C.f.repr_apply_apply]
  have h0 : (C.σ i : 𝕜) * ⟪C.f i, x⟫_𝕜 = 0 := by
    rw [← C.inner_g_apply i x, hx, inner_zero_right]
  have hne : (C.σ i : 𝕜) ≠ 0 := by exact_mod_cast (C.pos_σ i).ne'
  exact (mul_eq_zero.mp h0).resolve_left hne

/-- When `T` is compact, its singular values `C.σ` converge to `0` along `cofinite` and the
rank-one Schmidt series `∑ᵢ σᵢ (gᵢ ⊗ fᵢ)` converges to `T` in operator norm. -/
theorem tendsto_σ_and_hasSum_rankOne (C : CompactSingularExpansion (ι := ι) T)
    (hTc : IsCompactOperator T) :
    Tendsto C.σ cofinite (𝓝 0) ∧
      HasSum (fun i : ι ↦ (C.σ i : 𝕜) • rankOne 𝕜 (C.g i) (C.f i)) T := by
  have hnorm_eq : (fun i : ι ↦ ‖T (C.f i)‖) = C.σ := by
    ext i
    rw [C.apply_f i, norm_smul, RCLike.norm_ofReal, abs_of_pos (C.pos_σ i), C.orthonormal_g.1 i,
      mul_one]
  have horth : Pairwise fun i j : ι ↦ ⟪T (C.f i), T (C.f j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [C.apply_f i, C.apply_f j, inner_smul_left, inner_smul_right, C.orthonormal_g.2 hij,
      mul_zero, mul_zero]
  refine ⟨hnorm_eq ▸ C.f.orthonormal.tendsto_norm_apply_cofinite hTc, ?_⟩
  have hterm : (fun i : ι ↦ (C.σ i : 𝕜) • rankOne 𝕜 (C.g i) (C.f i)) =
      fun i : ι ↦ rankOne 𝕜 (T (C.f i)) (C.f i) := by
    ext i x
    rw [smul_apply, rankOne_apply, rankOne_apply, C.apply_f i, smul_comm]
  rw [hterm]
  exact C.f.hasSum_rankOne hTc horth

/-- Reindexing a `CompactSingularExpansion` along an equivalence `e : κ ≃ ι`. -/
def reindex [CompleteSpace F] {κ : Type*} (C : CompactSingularExpansion (ι := ι) T) (e : κ ≃ ι) :
    CompactSingularExpansion (ι := κ) T :=
  let horth_f : Orthonormal 𝕜 (C.f ∘ e) := C.f.orthonormal.comp e e.injective
  let hspan_f : ⊤ ≤ (Submodule.span 𝕜 (Set.range (C.f ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, C.f.dense_span]
  { f := HilbertBasis.mk horth_f hspan_f
    g := C.g ∘ e
    orthonormal_g := C.orthonormal_g.comp e e.injective
    span_g := by rw [e.surjective.range_comp, C.span_g]
    σ := C.σ ∘ e
    pos_σ := by intro k; exact C.pos_σ (e k)
    bdd_σ := by
      obtain ⟨B, hB0, hB⟩ := C.bdd_σ
      exact ⟨B, hB0, fun k ↦ hB (e k)⟩
    hasSum_apply := by
      intro x
      have hcoe : ⇑(HilbertBasis.mk horth_f hspan_f) = C.f ∘ e :=
        HilbertBasis.coe_mk horth_f hspan_f
      rw [hcoe]
      exact e.hasSum_iff.mpr (C.hasSum_apply x) }

/-- Coordinate formula for `unboundedMoorePenrose T` in the right singular basis `C.f`:
for every `y ∈ unboundedMoorePenroseDomain T` and `i : ι`,
`⟪C.f i, unboundedMoorePenrose T ⟨y, hy⟩⟫ = (C.σ i : 𝕜)⁻¹ * ⟪C.g i, y⟫`. -/
theorem inner_f_unboundedMoorePenrose [CompleteSpace F] [CompleteSpace G]
    (C : CompactSingularExpansion (ι := ι) T) {y : G} (hy : y ∈ unboundedMoorePenroseDomain T)
    (i : ι) :
    ⟪C.f i, unboundedMoorePenrose T ⟨y, hy⟩⟫_𝕜 = (C.σ i : 𝕜)⁻¹ * ⟪C.g i, y⟫_𝕜 := by
  let f_dag : F := unboundedMoorePenrose T ⟨y, hy⟩
  have hTf : T f_dag = T.range.topologicalClosure.starProjection y :=
    apply_unboundedMoorePenrose T ⟨y, hy⟩
  have hgi_mem : C.g i ∈ T.range.topologicalClosure := by
    rw [← C.span_g]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth_res : y - T f_dag ∈ T.range.topologicalClosureᗮ := by
    rw [hTf]
    exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal y
  have hinner_zero : ⟪C.g i, y - T f_dag⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth_res (C.g i) hgi_mem
  have hgy : ⟪C.g i, y⟫_𝕜 = (C.σ i : 𝕜) * ⟪C.f i, f_dag⟫_𝕜 := by
    calc ⟪C.g i, y⟫_𝕜 = ⟪C.g i, T f_dag⟫_𝕜 := sub_eq_zero.mp (by rwa [← inner_sub_right])
      _ = (C.σ i : 𝕜) * ⟪C.f i, f_dag⟫_𝕜 := C.inner_g_apply i f_dag
  have hne : (C.σ i : 𝕜) ≠ 0 := by exact_mod_cast (C.pos_σ i).ne'
  rw [hgy, inv_mul_cancel_left₀ hne]

end CompactSingularExpansion

section ExistenceCompact

variable [CompleteSpace F] [CompleteSpace G]

private def rawCompactSingularExpansion {T : F →L[𝕜] G}
    {s : Set F} (b : HilbertBasis s 𝕜 F) (horth : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0)
    (hT : Function.Injective T) : CompactSingularExpansion (ι := s) T :=
  let σ : s → ℝ := fun i ↦ ‖T (b i)‖
  have hpos : ∀ i : s, 0 < σ i := fun i ↦
    norm_pos_iff.mpr fun h0 ↦
      (norm_ne_zero_iff.mp (by rw [b.orthonormal.1 i]; exact one_ne_zero))
        (hT (by rw [h0, map_zero]))
  let g : s → G := fun i ↦ ((σ i : 𝕜))⁻¹ • T (b i)
  have hsum_apply : ∀ x : F, HasSum (fun i : s ↦ ((σ i : 𝕜) * ⟪b i, x⟫_𝕜) • g i) (T x) := by
    intro x
    have hterm : (fun i : s ↦ ((σ i : 𝕜) * ⟪b i, x⟫_𝕜) • g i) =
        fun i : s ↦ ⟪b i, x⟫_𝕜 • T (b i) := by
      ext i
      have hne : (σ i : 𝕜) ≠ 0 := by exact_mod_cast (hpos i).ne'
      dsimp only [g]
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    rw [hterm]
    exact b.hasSum_inner_smul_apply T x
  { f := b
    g := g
    orthonormal_g := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · dsimp only [g, σ]
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hpos i),
          inv_mul_cancel₀ (hpos i).ne']
      · dsimp only [g]
        rw [inner_smul_left, inner_smul_right, horth hij, mul_zero, mul_zero]
    span_g := by
      refine le_antisymm ?_ ?_
      · refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨((σ i : 𝕜))⁻¹ • b i, by simp [g, map_smul]⟩
      · refine Submodule.topologicalClosure_minimal _ ?_
          (Submodule.isClosed_topologicalClosure _)
        rintro _ ⟨x, rfl⟩
        refine mem_closure_of_tendsto (hsum_apply x) (Eventually.of_forall fun u ↦ ?_)
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    σ := σ
    pos_σ := hpos
    bdd_σ := ⟨‖T‖, norm_nonneg T, fun i ↦
      (T.le_opNorm (b i)).trans_eq (by rw [b.orthonormal.1 i, mul_one])⟩
    hasSum_apply := hsum_apply }

omit [CompleteSpace F] [CompleteSpace G] in
private lemma countable_hilbertBasis_of_compact_injective {T : F →L[𝕜] G}
    {s : Set F} (b : HilbertBasis s 𝕜 F) (hTc : IsCompactOperator T)
    (hT : Function.Injective T) : Countable s := by
  have hnull := b.orthonormal.tendsto_norm_apply_cofinite hTc
  have hcnt := hnull.countable_compl_preimage_ker
  rw [ker_nhds] at hcnt
  have huniv : (Set.univ : Set s) ⊆ ((fun i : s ↦ ‖T (b i)‖) ⁻¹' {(0 : ℝ)})ᶜ := by
    intro i _ hmem
    have h0 : T (b i) = 0 := norm_eq_zero.mp hmem
    have hbi : b i = 0 := hT (by rw [h0, map_zero])
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi, norm_zero] at hn
    exact zero_ne_one hn
  exact Set.countable_univ_iff.mp (hcnt.mono huniv)

omit [CompleteSpace G] in
/-- Every injective compact operator `T : F →L[𝕜] G` between complete Hilbert spaces admits a
countable `CompactSingularExpansion` (with index type in `Type`). -/
theorem exists_compactSingularExpansion (T : F →L[𝕜] G) (hTc : IsCompactOperator T)
    (hT : Function.Injective T) :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (CompactSingularExpansion (ι := ι) T) := by
  obtain ⟨s, b, -, horth⟩ := hTc.exists_hilbertBasis_pairwise_inner_eq_zero
  let _ : Countable s := countable_hilbertBasis_of_compact_injective b hTc hT
  obtain ⟨emb, hemb⟩ := exists_injective_nat s
  let e : Set.range emb ≃ s := (Equiv.ofInjective emb hemb).symm
  exact ⟨Set.range emb, inferInstance, ⟨(rawCompactSingularExpansion b horth hT).reindex e⟩⟩

omit [CompleteSpace G] in
/-- On an infinite-dimensional complete Hilbert space `F`, every injective compact operator
`T : F →L[𝕜] G` admits a `ℕ`-indexed `CompactSingularExpansion` whose singular values converge to
`0` as `n → ∞` and whose rank-one series converges to `T` in operator norm. -/
theorem exists_nat_compactSingularExpansion (T : F →L[𝕜] G)
    (hInf : ¬ FiniteDimensional 𝕜 F) (hTc : IsCompactOperator T)
    (hT : Function.Injective T) :
    ∃ C : CompactSingularExpansion (ι := ℕ) T,
      Tendsto C.σ atTop (𝓝 0) ∧
      HasSum (fun n : ℕ ↦ (C.σ n : 𝕜) • rankOne 𝕜 (C.g n) (C.f n)) T := by
  obtain ⟨s, b, -, horth⟩ := hTc.exists_hilbertBasis_pairwise_inner_eq_zero
  let _ : Countable s := countable_hilbertBasis_of_compact_injective b hTc hT
  have hinf_s : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hfin
    let _ : Fintype s := Fintype.ofFinite s
    exact hInf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := s)
  let C : CompactSingularExpansion (ι := ℕ) T := (rawCompactSingularExpansion b horth hT).reindex e
  obtain ⟨hcof, hrank⟩ := C.tendsto_σ_and_hasSum_rankOne hTc
  rw [Nat.cofinite_eq_atTop] at hcof
  exact ⟨C, hcof, hrank⟩

end ExistenceCompact

/-! #### Bessel inequality and compact spectral regularization series -/

section CompactRegularization

variable [CompleteSpace F]

private lemma bessel_sum_norm_inner_sq_le {ι : Type*} {v : ι → G} (hv : Orthonormal 𝕜 v)
    (y : G) (s : Finset ι) :
    ∑ i ∈ s, ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  let φ : StrongDual 𝕜 G := innerSL 𝕜 y
  let A : ℝ := ∑ i ∈ s, ‖φ (v i)‖ ^ 2
  let w : G := ∑ i ∈ s, (starRingEnd 𝕜) (φ (v i)) • v i
  have hA_eq : A = ∑ i ∈ s, ‖⟪v i, y⟫_𝕜‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [innerSL_apply_apply, norm_inner_symm]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hφw : φ w = (A : 𝕜) := by
    simp only [w, A, map_sum, map_smul, smul_eq_mul, RCLike.conj_mul, RCLike.ofReal_pow]
  have hw : ‖w‖ ^ 2 = A := by
    rw [@norm_sq_eq_re_inner 𝕜, sum_inner]
    simp only [inner_smul_left, RCLike.conj_conj]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hv.inner_right_sum _ hi]]
    simp only [A, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  have hle : A ≤ ‖y‖ * ‖w‖ := by
    have h1 : ‖φ w‖ ≤ ‖y‖ * ‖w‖ := by
      simpa [φ] using norm_inner_le_norm y w
    simpa [hφw, RCLike.norm_ofReal, abs_of_nonneg hA0] using h1
  rw [← hA_eq]
  nlinarith [norm_nonneg y, norm_nonneg w, sq_nonneg (‖y‖ - ‖w‖)]

private lemma summable_norm_inner_sq {ι : Type*} {v : ι → G} (hv : Orthonormal 𝕜 v) (y : G) :
    Summable fun i : ι ↦ ‖⟪v i, y⟫_𝕜‖ ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (bessel_sum_norm_inner_sq_le hv y)

private lemma tsum_norm_inner_sq_le {ι : Type*} {v : ι → G} (hv : Orthonormal 𝕜 v) (y : G) :
    ∑' i : ι, ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 :=
  (summable_norm_inner_sq hv y).tsum_le_of_sum_le (bessel_sum_norm_inner_sq_le hv y)

omit [CompleteSpace F] in
/-- Square-summability of the filtered singular-value coefficients
`i ↦ (σᵢ : 𝕜)⁻¹ * q(α, σᵢ) * ⟪gᵢ, y⟫` under `‖q(α, σᵢ)‖ ≤ c * σᵢ`. -/
theorem memℓp_compactFilterCoeff {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) {q : ℝ → ℝ → 𝕜} {α c : ℝ}
    (hc : ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) (y : G) :
    Memℓp (fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), h2]
  simp_rw [Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((summable_norm_inner_sq C.orthonormal_g y).mul_left (|c| ^ 2))
  have hpos := C.pos_σ i
  have hsym : ‖(C.σ i : 𝕜)⁻¹ * q α (C.σ i)‖ ≤ |c| := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
    calc (C.σ i)⁻¹ * ‖q α (C.σ i)‖
        ≤ (C.σ i)⁻¹ * (c * C.σ i) :=
          mul_le_mul_of_nonneg_left (hc i) (inv_nonneg.mpr hpos.le)
      _ = c := by rw [← mul_assoc, mul_comm (C.σ i)⁻¹ c, mul_assoc, inv_mul_cancel₀ hpos.ne',
          mul_one]
      _ ≤ |c| := le_abs_self c
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsym 2) (sq_nonneg _)

omit [CompleteSpace F] in
private lemma norm_compactFilterCoeff_le {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) {q : ℝ → ℝ → 𝕜} {α c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) (y : G) :
    ‖(⟨fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜,
        memℓp_compactFilterCoeff C hc y⟩ : ℓ²(ι, 𝕜))‖ ≤ c * ‖y‖ := by
  let u : ℓ²(ι, 𝕜) := ⟨fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜,
    memℓp_compactFilterCoeff C hc y⟩
  change ‖u‖ ≤ c * ‖y‖
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hu_sq : ‖u‖ ^ 2 = ∑' i : ι, ‖u i‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
    rw [h2, Real.rpow_two] at h
    simpa [Real.rpow_two] using h
  have hterm : ∀ i : ι, ‖u i‖ ^ 2 ≤ c ^ 2 * ‖⟪C.g i, y⟫_𝕜‖ ^ 2 := fun i ↦ by
    have hpos := C.pos_σ i
    have hsym : ‖(C.σ i : 𝕜)⁻¹ * q α (C.σ i)‖ ≤ c := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
      calc (C.σ i)⁻¹ * ‖q α (C.σ i)‖
          ≤ (C.σ i)⁻¹ * (c * C.σ i) :=
            mul_le_mul_of_nonneg_left (hc i) (inv_nonneg.mpr hpos.le)
        _ = c := by rw [← mul_assoc, mul_comm (C.σ i)⁻¹ c, mul_assoc, inv_mul_cancel₀ hpos.ne',
            mul_one]
    change ‖(C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜‖ ^ 2 ≤ c ^ 2 * ‖⟪C.g i, y⟫_𝕜‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsym 2) (sq_nonneg _)
  have hu_summable : Summable fun i : ι ↦ ‖u i‖ ^ 2 := by
    have h := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    rw [h2] at h
    exact h.congr fun i ↦ Real.rpow_two ‖u i‖
  have hsq_le : ‖u‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
    calc ‖u‖ ^ 2 = ∑' i : ι, ‖u i‖ ^ 2 := hu_sq
      _ ≤ ∑' i : ι, c ^ 2 * ‖⟪C.g i, y⟫_𝕜‖ ^ 2 :=
          hu_summable.tsum_le_tsum hterm ((summable_norm_inner_sq C.orthonormal_g y).mul_left _)
      _ = c ^ 2 * ∑' i : ι, ‖⟪C.g i, y⟫_𝕜‖ ^ 2 := tsum_mul_left
      _ ≤ c ^ 2 * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (tsum_norm_inner_sq_le C.orthonormal_g y) (sq_nonneg c)
      _ = (c * ‖y‖) ^ 2 := (mul_pow c ‖y‖ 2).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg u) (mul_nonneg hc0 (norm_nonneg y))
    two_ne_zero).mp hsq_le

omit [CompleteSpace F] in
/-- Underlying linear map `y ↦ ∑ᵢ ((σᵢ⁻¹ q(α, σᵢ) ⟪gᵢ, y⟫) • fᵢ)` for `compactSpectralRegOp`. -/
def compactSpectralRegLinearMap {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    {α c : ℝ} (hc : ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) : G →ₗ[𝕜] F where
  toFun y := C.f.repr.symm
    ⟨fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜,
      memℓp_compactFilterCoeff C hc y⟩
  map_add' y₁ y₂ := by
    rw [← map_add]
    apply DFunLike.congr_arg
    apply Subtype.ext
    funext i
    change (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y₁ + y₂⟫_𝕜 =
      (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y₁⟫_𝕜 +
        (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y₂⟫_𝕜
    rw [inner_add_right, mul_add]
  map_smul' r y := by
    rw [RingHom.id_apply, ← map_smul]
    apply DFunLike.congr_arg
    apply Subtype.ext
    funext i
    change (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, r • y⟫_𝕜 =
      r * ((C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜)
    rw [inner_smul_right, mul_left_comm]

/-- Compact spectral regularization operator family
`R_α y = ∑ᵢ ((σᵢ⁻¹ q(α, σᵢ) ⟪gᵢ, y⟫) • fᵢ)` for `α > 0` (extended by `0` for `α ≤ 0`), requiring
bounds on `q α` solely at the singular values `C.σ i` (`i : ι`). -/
def compactSpectralRegOp {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) (α : ℝ) : G →L[𝕜] F :=
  if hα : 0 < α then
    LinearMap.mkContinuous
      (compactSpectralRegLinearMap C q (hA2 α hα).choose_spec.2)
      (hA2 α hα).choose
      (fun y ↦ by
        change ‖C.f.repr.symm _‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        exact norm_compactFilterCoeff_le C (hA2 α hα).choose_spec.1.le
          (hA2 α hα).choose_spec.2 y)
  else 0

omit [CompleteSpace F] in
/-- Definitional formula for `compactSpectralRegOp`. -/
theorem compactSpectralRegOp_def {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) (α : ℝ) :
    compactSpectralRegOp C q hA2 α =
      if hα : 0 < α then
        LinearMap.mkContinuous
          (compactSpectralRegLinearMap C q (hA2 α hα).choose_spec.2)
          (hA2 α hα).choose
          (fun y ↦ by
            change ‖C.f.repr.symm _‖ ≤ _
            rw [LinearIsometryEquiv.norm_map]
            exact norm_compactFilterCoeff_le C (hA2 α hα).choose_spec.1.le
              (hA2 α hα).choose_spec.2 y)
      else 0 :=
  rfl

omit [CompleteSpace F] in
/-- For `α ≤ 0`, `compactSpectralRegOp` is identically zero. -/
theorem compactSpectralRegOp_of_le_zero {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) {α : ℝ} (hα : α ≤ 0) :
    compactSpectralRegOp C q hA2 α = 0 := by
  rw [compactSpectralRegOp_def, dite_eq_right_iff]
  intro hpos
  exact absurd hpos (not_lt.mpr hα)

omit [CompleteSpace F] in
/-- Coordinate formula in the basis `C.f` for `compactSpectralRegOp` when `0 < α`. -/
theorem repr_compactSpectralRegOp_apply {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i)
    {α : ℝ} (hα : 0 < α) (y : G) (i : ι) :
    C.f.repr (compactSpectralRegOp C q hA2 α y) i =
      (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜 := by
  have hpos_eq : compactSpectralRegOp C q hA2 α y =
      C.f.repr.symm ⟨fun j : ι ↦ (C.σ j : 𝕜)⁻¹ * q α (C.σ j) * ⟪C.g j, y⟫_𝕜,
        memℓp_compactFilterCoeff C (hA2 α hα).choose_spec.2 y⟩ := by
    rw [compactSpectralRegOp_def, dite_eq_left hα]
    rfl
  rw [hpos_eq, C.f.repr.apply_symm_apply]

omit [CompleteSpace F] in
/-- Unconditional series expansion of `compactSpectralRegOp` for `0 < α`:
`compactSpectralRegOp C q hA2 α y = ∑ᵢ ((σᵢ⁻¹ q(α, σᵢ) ⟪gᵢ, y⟫) • fᵢ)`. -/
theorem hasSum_compactSpectralRegOp {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i)
    {α : ℝ} (hα : 0 < α) (y : G) :
    HasSum (fun i : ι ↦ (((C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜) • C.f i))
      (compactSpectralRegOp C q hA2 α y) := by
  have hpos_eq : compactSpectralRegOp C q hA2 α y =
      C.f.repr.symm ⟨fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜,
        memℓp_compactFilterCoeff C (hA2 α hα).choose_spec.2 y⟩ := by
    rw [compactSpectralRegOp_def, dite_eq_left hα]
    rfl
  rw [hpos_eq]
  exact C.f.hasSum_repr_symm _

omit [CompleteSpace F] in
/-- Operator-norm bound for compact spectral regularization: for `0 < α`, if `0 ≤ c` and
`‖q α (C.σ i)‖ ≤ c * C.σ i` for all `i : ι`, then `‖compactSpectralRegOp C q hA2 α‖ ≤ c`. -/
theorem norm_compactSpectralRegOp_le {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i)
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c) (hc : ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) :
    ‖compactSpectralRegOp C q hA2 α‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun y ↦ ?_
  have heq : C.f.repr (compactSpectralRegOp C q hA2 α y) =
      ⟨fun i : ι ↦ (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜,
        memℓp_compactFilterCoeff C hc y⟩ := by
    ext i
    exact repr_compactSpectralRegOp_apply C q hA2 hα y i
  rw [← C.f.repr.norm_map, heq]
  exact norm_compactFilterCoeff_le C hc0 hc y

section CompleteTarget

variable [CompleteSpace G]

/-- Pointwise convergence of `compactSpectralRegOp` to `unboundedMoorePenrose T` on `D(T†)` under
discrete filter conditions evaluated solely at the singular values `C.σ i` (`i : ι`). -/
theorem tendsto_compactSpectralRegOp_unboundedMoorePenrose {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA1 : ∃ M > 0, ∀ α > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ M)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i)
    (hA3 : ∀ i : ι, Tendsto (fun α : ℝ ↦ q α (C.σ i)) (𝓝[>] 0) (𝓝 1))
    {y : G} (hy : y ∈ unboundedMoorePenroseDomain T) :
    Tendsto (fun α : ℝ ↦ compactSpectralRegOp C q hA2 α y) (𝓝[>] (0 : ℝ))
      (𝓝 (unboundedMoorePenrose T ⟨y, hy⟩)) := by
  classical
  obtain ⟨M, hM_pos, hM⟩ := hA1
  obtain ⟨f_dag, hf_dag⟩ : ∃ f_dag : F, f_dag = unboundedMoorePenrose T ⟨y, hy⟩ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℓ²(ι, 𝕜), w = C.f.repr f_dag := ⟨_, rfl⟩
  rw [← hf_dag]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hw_sum : Summable fun i : ι ↦ ‖w i‖ ^ 2 := by
    have h := (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    rw [h2] at h
    exact h.congr fun i ↦ Real.rpow_two ‖w i‖
  have hbnd_sum : Summable fun i : ι ↦ (1 + M) ^ 2 * ‖w i‖ ^ 2 :=
    hw_sum.mul_left ((1 + M) ^ 2)
  have hsq_tendsto :
      Tendsto (fun α : ℝ ↦ ‖compactSpectralRegOp C q hA2 α y - f_dag‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hbnd_sum.hasSum (ε / 2) (half_pos hε)
    have htail_lt :
        (∑' i : ι, (1 + M) ^ 2 * ‖w i‖ ^ 2) - ∑ i ∈ s, (1 + M) ^ 2 * ‖w i‖ ^ 2 < ε / 2 := by
      have hdist := hs s le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact (abs_lt.mp hdist).2
    have hfin_lim_all : ∀ t : Finset ι,
        Tendsto (fun α : ℝ ↦ ∑ i ∈ t, ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : Tendsto (fun α : ℝ ↦ (1 : 𝕜) - q α (C.σ a)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : 𝕜) - 1)) :=
          tendsto_const_nhds.sub (hA3 a)
        rw [sub_self] at h1
        have h2' :
            Tendsto (fun α : ℝ ↦ ‖(1 : 𝕜) - q α (C.σ a)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (‖(0 : 𝕜)‖ ^ 2)) :=
          h1.norm.pow 2
        rw [norm_zero, zero_pow two_ne_zero] at h2'
        have hterm :
            Tendsto (fun α : ℝ ↦ ‖(1 : 𝕜) - q α (C.σ a)‖ ^ 2 * ‖w a‖ ^ 2)
              (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖w a‖ ^ 2)) :=
          h2'.mul_const (‖w a‖ ^ 2)
        rw [zero_mul] at hterm
        simpa only [zero_add] using hterm.add ih
    have hfin_lim := hfin_lim_all s
    filter_upwards [self_mem_nhdsWithin,
      hfin_lim.eventually (Iio_mem_nhds (half_pos hε))] with α (hα : 0 < α) hfin_α
    have hd_coord : ∀ i : ι,
        ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i‖ ^ 2 =
          ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2 := fun i ↦ by
      have hw_i : w i = (C.σ i : 𝕜)⁻¹ * ⟪C.g i, y⟫_𝕜 := by
        rw [hw, C.f.repr_apply_apply, hf_dag]
        exact C.inner_f_unboundedMoorePenrose hy i
      have hd_i :
          C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i = (q α (C.σ i) - 1) * w i := by
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_compactSpectralRegOp_apply C q hA2 hα y i,
          ← hw, hw_i]
        ring
      rw [hd_i, norm_mul, norm_sub_rev, mul_pow]
    have hd_le_bnd : ∀ i : ι,
        ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i‖ ^ 2 ≤
          (1 + M) ^ 2 * ‖w i‖ ^ 2 := fun i ↦ by
      rw [hd_coord i]
      have h1 : ‖(1 : 𝕜) - q α (C.σ i)‖ ≤ 1 + M :=
        (norm_sub_le 1 (q α (C.σ i))).trans (by rw [norm_one]; linarith [hM α hα i])
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
    have hd_sum :
        Summable fun i : ι ↦ ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hd_le_bnd hbnd_sum
    have hd_norm :
        ‖compactSpectralRegOp C q hA2 α y - f_dag‖ ^ 2 =
          ∑' i : ι, ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i‖ ^ 2 := by
      rw [← C.f.repr.norm_map]
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag))
      rw [h2, Real.rpow_two] at h
      simpa [Real.rpow_two] using h
    have hsplit_d := hd_sum.sum_add_tsum_compl (s := s)
    have hsplit_b := hbnd_sum.sum_add_tsum_compl (s := s)
    have hcompl_le :
        ∑' (x : ↑(↑s : Set ι)ᶜ),
            ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) x.1‖ ^ 2 ≤
          ∑' (x : ↑(↑s : Set ι)ᶜ), (1 + M) ^ 2 * ‖w x.1‖ ^ 2 :=
      (hd_sum.subtype (· ∈ (↑s : Set ι)ᶜ)).tsum_le_tsum (fun i ↦ hd_le_bnd i.1)
        (hbnd_sum.subtype (· ∈ (↑s : Set ι)ᶜ))
    have hfin_eq :
        ∑ i ∈ s, ‖C.f.repr (compactSpectralRegOp C q hA2 α y - f_dag) i‖ ^ 2 =
          ∑ i ∈ s, ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ hd_coord i
    have hstep1 : ‖compactSpectralRegOp C q hA2 α y - f_dag‖ ^ 2 ≤
        ∑ i ∈ s, ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2 +
          ∑' (x : ↑(↑s : Set ι)ᶜ), (1 + M) ^ 2 * ‖w x.1‖ ^ 2 := by
      rw [hd_norm, ← hsplit_d, hfin_eq]
      exact add_le_add_right hcompl_le _
    have hstep2 :
        ∑' (x : ↑(↑s : Set ι)ᶜ), (1 + M) ^ 2 * ‖w x.1‖ ^ 2 =
          (∑' i : ι, (1 + M) ^ 2 * ‖w i‖ ^ 2) - ∑ i ∈ s, (1 + M) ^ 2 * ‖w i‖ ^ 2 :=
      eq_sub_of_add_eq' hsplit_b
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    calc ‖compactSpectralRegOp C q hA2 α y - f_dag‖ ^ 2
        ≤ ∑ i ∈ s, ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2 +
            ∑' (x : ↑(↑s : Set ι)ᶜ), (1 + M) ^ 2 * ‖w x.1‖ ^ 2 := hstep1
      _ = ∑ i ∈ s, ‖(1 : 𝕜) - q α (C.σ i)‖ ^ 2 * ‖w i‖ ^ 2 +
            ((∑' i : ι, (1 + M) ^ 2 * ‖w i‖ ^ 2) - ∑ i ∈ s, (1 + M) ^ 2 * ‖w i‖ ^ 2) := by
          rw [hstep2]
      _ < ε / 2 + ε / 2 := add_lt_add hfin_α htail_lt
      _ = ε := add_halves ε
  have hnorm_tendsto :
      Tendsto (fun α : ℝ ↦ ‖compactSpectralRegOp C q hA2 α y - f_dag‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

/-- Compact spectral regularization corollary: under `(A1)`, `(A2)`, and `(A3)` evaluated at the
singular values `C.σ i` (`i : ι`), `compactSpectralRegOp C q hA2` is a regularization of
`unboundedMoorePenrose T`. -/
theorem isRegularization_compactSpectralRegOp {ι : Type*} {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hA1 : ∃ M > 0, ∀ α > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ M)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i)
    (hA3 : ∀ i : ι, Tendsto (fun α : ℝ ↦ q α (C.σ i)) (𝓝[>] 0) (𝓝 1)) :
    IsRegularization T (compactSpectralRegOp C q hA2) :=
  isRegularization_of_tendsto_unboundedMoorePenrose T _ fun _ hy ↦
    tendsto_compactSpectralRegOp_unboundedMoorePenrose C q hA1 hA2 hA3 hy

end CompleteTarget

end CompactRegularization

/-! #### Counting-measure singular value expansion realization -/

section CountingMeasureRealization

variable [CompleteSpace G]

/-- Canonical orthonormal Hilbert basis of `Lp 𝕜 2 (Measure.count : Measure ι)` given by
singleton indicator functions `1_{i}`. -/
def countHilbertBasis (ι : Type*) [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    HilbertBasis ι 𝕜 (Lp 𝕜 2 (Measure.count : Measure ι)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i : ι ↦ indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : 𝕜))
    (by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        simp
      · refine (L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := 𝕜)
          (measurableSet_singleton i) (measurableSet_singleton j) (by simp) (by simp)).trans ?_
        have hdisj : ({i} : Set ι) ∩ {j} = ∅ := by ext x; simp [hij]
        rw [hdisj, measureReal_empty, RCLike.ofReal_zero])
    (by
      rw [Submodule.eq_bot_iff]
      intro s hs
      refine Lp.eq_zero_of_inner_indicatorConstLp_singleton (𝕜 := 𝕜) s fun i v ↦ ?_
      have hv : indicatorConstLp 2 (measurableSet_singleton i)
          (by simp : (Measure.count : Measure ι) {i} ≠ ∞) v =
          v • indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : 𝕜) := by
        simpa only [smul_eq_mul, mul_one] using
          TauCeti.indicatorConstLp_smul (p := 2) (μ := (Measure.count : Measure ι))
            (measurableSet_singleton i) (by simp) v (1 : 𝕜)
      rw [hv, inner_smul_left]
      have h0 : ⟪indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : 𝕜), s⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal _ _).mp hs _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [h0, mul_zero])

/-- The `i`-th coordinate of `s : Lp 𝕜 2 (Measure.count : Measure ι)` in `countHilbertBasis`
equals `s i`. -/
theorem countHilbertBasis_repr_apply {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (s : Lp 𝕜 2 (Measure.count : Measure ι)) (i : ι) :
    (countHilbertBasis (𝕜 := 𝕜) ι).repr s i = s i := by
  rw [HilbertBasis.repr_apply_apply]
  have hi : (countHilbertBasis (𝕜 := 𝕜) ι) i =
      indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : 𝕜) := by
    unfold countHilbertBasis
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [hi, L2.inner_indicatorConstLp_one (measurableSet_singleton i) (by simp) s,
    integral_singleton]
  simp

namespace CompactSingularExpansion

/-- Realization of a `CompactSingularExpansion` over a countable discrete Borel index type `ι`
endowed with `Measure.count` as a `SingularValueExpansion T`, with `V(s) = ∑' i, s i • C.f i` and
`W(s) = ∑' i, s i • C.g i`. -/
def toSingularValueExpansion {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [Countable ι] {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) :
    SingularValueExpansion T where
  M := ι
  μ := Measure.count
  V := (countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm
  W := C.orthonormal_g.orthogonalFamily.linearIsometry.comp
    (countHilbertBasis (𝕜 := 𝕜) ι).repr.toLinearIsometry
  σ := C.σ
  measurable_σ := continuous_of_discreteTopology.measurable
  memLp_σ := by
    obtain ⟨B, _, hB⟩ := C.bdd_σ
    exact memLp_top_of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable B
      (Eventually.of_forall fun i ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (C.pos_σ i)]
        exact hB i)
  ae_pos_σ := Eventually.of_forall C.pos_σ
  factorization := by
    have hmem_σ : MemLp C.σ ∞ (Measure.count : Measure ι) := by
      obtain ⟨B, _, hB⟩ := C.bdd_σ
      exact memLp_top_of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable B
        (Eventually.of_forall fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (C.pos_σ i)]
          exact hB i)
    ext x
    have hs_coord : ∀ i : ι,
        (((countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm).symm x) i = ⟪C.f i, x⟫_𝕜 :=
      fun i ↦ by
        rw [← countHilbertBasis_repr_apply _ i]
        change (countHilbertBasis (𝕜 := 𝕜) ι).repr
          ((C.f.repr.trans (countHilbertBasis (𝕜 := 𝕜) ι).repr.symm) x) i = _
        rw [LinearIsometryEquiv.trans_apply, (countHilbertBasis (𝕜 := 𝕜) ι).repr.apply_symm_apply,
          C.f.repr_apply_apply]
    have ht_coord : ∀ i : ι,
        (l2BoundedMult Measure.count (fun i ↦ (C.σ i : 𝕜)) (memLp_ofReal hmem_σ)
          (((countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm).symm x)) i =
          (C.σ i : 𝕜) * ⟪C.f i, x⟫_𝕜 := by
      have hae := l2BoundedMult_apply_ae (Measure.count : Measure ι) (fun i ↦ (C.σ i : 𝕜))
        (memLp_ofReal hmem_σ)
        (((countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm).symm x)
      rw [Measure.ae_count_iff] at hae
      intro i
      exact (hae i).trans (by rw [hs_coord i])
    have hWt : HasSum (fun i : ι ↦ ((C.σ i : 𝕜) * ⟪C.f i, x⟫_𝕜) • C.g i)
        ((C.orthonormal_g.orthogonalFamily.linearIsometry.comp
          (countHilbertBasis (𝕜 := 𝕜) ι).repr.toLinearIsometry)
          (l2BoundedMult Measure.count (fun i ↦ (C.σ i : 𝕜)) (memLp_ofReal hmem_σ)
            (((countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm).symm x))) := by
      have hW0 := C.orthonormal_g.orthogonalFamily.hasSum_linearIsometry
        ((countHilbertBasis (𝕜 := 𝕜) ι).repr
          (l2BoundedMult Measure.count (fun i ↦ (C.σ i : 𝕜)) (memLp_ofReal hmem_σ)
            (((countHilbertBasis (𝕜 := 𝕜) ι).repr.trans C.f.repr.symm).symm x)))
      refine hW0.congr_fun fun i ↦ ?_
      rw [LinearIsometry.toSpanSingleton_apply, countHilbertBasis_repr_apply, ht_coord]
    exact (C.hasSum_apply x).unique hWt
  range_W := by
    have hrng_eq :
        (C.orthonormal_g.orthogonalFamily.linearIsometry.comp
          (countHilbertBasis (𝕜 := 𝕜) ι).repr.toLinearIsometry).range =
          C.orthonormal_g.orthogonalFamily.linearIsometry.range := by
      ext y
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨(countHilbertBasis (𝕜 := 𝕜) ι).repr s, hs⟩,
        fun ⟨w, hw⟩ ↦ ⟨(countHilbertBasis (𝕜 := 𝕜) ι).repr.symm w, ?_⟩⟩
      change C.orthonormal_g.orthogonalFamily.linearIsometry
        ((countHilbertBasis (𝕜 := 𝕜) ι).repr ((countHilbertBasis (𝕜 := 𝕜) ι).repr.symm w)) = y
      rwa [(countHilbertBasis (𝕜 := 𝕜) ι).repr.apply_symm_apply]
    have hW_lp_rng :
        C.orthonormal_g.orthogonalFamily.linearIsometry.range =
          (Submodule.span 𝕜 (Set.range C.g)).topologicalClosure := by
      rw [OrthogonalFamily.range_linearIsometry]
      congr 1
      refine le_antisymm ?_ ?_
      · refine iSup_le fun i ↦ ?_
        rintro _ ⟨c, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_iSup_of_mem i ⟨1, by simp⟩
    rw [hrng_eq, hW_lp_rng, C.span_g]

/-- Explicit series formula `V(s) = ∑ᵢ sᵢ • fᵢ` for the right unitary operator `V` of
`C.toSingularValueExpansion`. -/
theorem hasSum_toSingularValueExpansion_V {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [Countable ι] {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T)
    (s : Lp 𝕜 2 (Measure.count : Measure ι)) :
    HasSum (fun i : ι ↦ s i • C.f i) (C.toSingularValueExpansion.V s) := by
  have h := C.f.hasSum_repr_symm ((countHilbertBasis (𝕜 := 𝕜) ι).repr s)
  refine h.congr_fun fun i ↦ ?_
  rw [countHilbertBasis_repr_apply]

/-- Explicit series formula `W(s) = ∑ᵢ sᵢ • gᵢ` for the left isometry `W` of
`C.toSingularValueExpansion`. -/
theorem hasSum_toSingularValueExpansion_W {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [Countable ι] {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T)
    (s : Lp 𝕜 2 (Measure.count : Measure ι)) :
    HasSum (fun i : ι ↦ s i • C.g i) (C.toSingularValueExpansion.W s) := by
  have h := C.orthonormal_g.orthogonalFamily.hasSum_linearIsometry
    ((countHilbertBasis (𝕜 := 𝕜) ι).repr s)
  refine h.congr_fun fun i ↦ ?_
  rw [LinearIsometry.toSpanSingleton_apply, countHilbertBasis_repr_apply]

/-- Counting-measure `SingularValueExpansion` realization for an arbitrary bare countable index
type `ι : Type`, endowing `ι` with the discrete topology `⊥` and its Borel `σ`-algebra. -/
def toSingularValueExpansionBot {ι : Type} [Countable ι] {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) : SingularValueExpansion T :=
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := discreteTopology_bot ι
  let _ : MeasurableSpace ι := borel ι
  let _ : BorelSpace ι := ⟨rfl⟩
  C.toSingularValueExpansion

/-- Consistency between `compactSpectralRegOp` and `spectralRegOp` under the counting-measure
singular value expansion `C.toSingularValueExpansion`. -/
theorem compactSpectralRegOp_eq_spectralRegOp
    {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [Countable ι] {T : F →L[𝕜] G}
    (C : CompactSingularExpansion (ι := ι) T) (q : ℝ → ℝ → 𝕜)
    (hq_meas : ∀ α > 0, Measurable (q α))
    (hA2_real : ∀ α > 0, ∃ c > 0, ∀ s > 0, ‖q α s‖ ≤ c * s)
    (hA2 : ∀ α > 0, ∃ c > 0, ∀ i : ι, ‖q α (C.σ i)‖ ≤ c * C.σ i) (α : ℝ) :
    compactSpectralRegOp C q hA2 α =
      spectralRegOp C.toSingularValueExpansion q hq_meas hA2_real α := by
  rcases le_or_gt α 0 with hα | hα
  · rw [compactSpectralRegOp_of_le_zero C q hA2 hα,
      spectralRegOp_of_le_zero C.toSingularValueExpansion q hq_meas hA2_real hα]
  · ext y
    have hmem := memLp_spectralFilterSymbol C.toSingularValueExpansion (hq_meas α hα)
      (hA2_real α hα).choose_spec.2
    rw [spectralRegOp_of_pos C.toSingularValueExpansion q hq_meas hA2_real hα hmem]
    obtain ⟨adj_y, hadj_y⟩ : ∃ adj_y : Lp 𝕜 2 (Measure.count : Measure ι),
        adj_y = C.toSingularValueExpansion.W.toContinuousLinearMap.adjoint y := ⟨_, rfl⟩
    have hW_adj : ∀ i : ι, adj_y i = ⟪C.g i, y⟫_𝕜 := by
      intro i
      have hi_inner :
          ⟪indicatorConstLp 2 (μ := (Measure.count : Measure ι))
              (measurableSet_singleton i) (by simp) (1 : 𝕜), adj_y⟫_𝕜 = adj_y i := by
        rw [L2.inner_indicatorConstLp_one (μ := (Measure.count : Measure ι))
          (measurableSet_singleton i) (by simp), integral_singleton]
        simp
      have hWe :
          C.toSingularValueExpansion.W
            (indicatorConstLp 2 (μ := (Measure.count : Measure ι))
              (measurableSet_singleton i) (by simp) (1 : 𝕜)) = C.g i := by
        classical
        have h1 := C.hasSum_toSingularValueExpansion_W
          (indicatorConstLp 2 (μ := (Measure.count : Measure ι))
            (measurableSet_singleton i) (by simp) (1 : 𝕜))
        have h2 : HasSum
            (fun j : ι ↦
              (indicatorConstLp 2 (μ := (Measure.count : Measure ι))
                (measurableSet_singleton i) (by simp) (1 : 𝕜)) j • C.g j)
            (C.g i) := by
          have hsingle : HasSum (fun j : ι ↦ if j = i then C.g i else 0) (C.g i) :=
            hasSum_ite_eq i (C.g i)
          refine hsingle.congr_fun fun j ↦ ?_
          by_cases hji : j = i
          · subst hji
            have hj_ae := indicatorConstLp_coeFn_mem (p := 2)
              (μ := (Measure.count : Measure ι)) (s := {j})
              (hs := measurableSet_singleton j) (hμs := by simp) (c := (1 : 𝕜))
            rw [Measure.ae_count_iff] at hj_ae
            simp [hj_ae j (Set.mem_singleton j)]
          · have hj_ae := indicatorConstLp_coeFn_notMem (p := 2)
              (μ := (Measure.count : Measure ι)) (s := {i})
              (hs := measurableSet_singleton i) (hμs := by simp) (c := (1 : 𝕜))
            rw [Measure.ae_count_iff] at hj_ae
            simp [hji, hj_ae j (Set.mem_compl_singleton_iff.mpr hji)]
        exact h1.unique h2
      rw [← hi_inner, hadj_y]
      exact (ContinuousLinearMap.adjoint_inner_right
        C.toSingularValueExpansion.W.toContinuousLinearMap
        (indicatorConstLp 2 (μ := (Measure.count : Measure ι))
          (measurableSet_singleton i) (by simp) (1 : 𝕜)) y).trans
        (congrArg (⟪·, y⟫_𝕜) hWe)
    obtain ⟨u, hu⟩ : ∃ u : Lp 𝕜 2 (Measure.count : Measure ι),
        u = l2BoundedMult C.toSingularValueExpansion.μ
          (spectralFilterSymbol q C.toSingularValueExpansion.σ α) hmem
          (C.toSingularValueExpansion.W.toContinuousLinearMap.adjoint y) :=
      ⟨_, rfl⟩
    have hu_coord : ∀ i : ι, u i = (C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜 := by
      have hae : ∀ᵐ i : ι ∂(Measure.count : Measure ι),
          u i = spectralFilterSymbol q C.σ α i * adj_y i := by
        rw [hu, hadj_y]
        exact l2BoundedMult_apply_ae C.toSingularValueExpansion.μ
          (spectralFilterSymbol q C.toSingularValueExpansion.σ α) hmem
          (C.toSingularValueExpansion.W.toContinuousLinearMap.adjoint y)
      rw [Measure.ae_count_iff] at hae
      intro i
      exact (hae i).trans (by rw [spectralFilterSymbol_apply, hW_adj i, mul_assoc])
    have hVu : HasSum (fun i : ι ↦ (((C.σ i : 𝕜)⁻¹ * q α (C.σ i) * ⟪C.g i, y⟫_𝕜) • C.f i))
        (C.toSingularValueExpansion.V u) :=
      (C.hasSum_toSingularValueExpansion_V u).congr_fun fun i ↦ by rw [hu_coord i]
    have hgoal :
        (C.toSingularValueExpansion.V.toContinuousLinearEquiv.toContinuousLinearMap ∘SL
          l2BoundedMult C.toSingularValueExpansion.μ
            (spectralFilterSymbol q C.toSingularValueExpansion.σ α) hmem ∘SL
          C.toSingularValueExpansion.W.toContinuousLinearMap.adjoint) y =
        C.toSingularValueExpansion.V u := by
      rw [hu]
      rfl
    rw [hgoal]
    exact (hasSum_compactSpectralRegOp C q hA2 hα y).unique hVu

end CompactSingularExpansion

end CountingMeasureRealization

end CompactSpectralRegularization

end Papers.arxiv_2602_09505
