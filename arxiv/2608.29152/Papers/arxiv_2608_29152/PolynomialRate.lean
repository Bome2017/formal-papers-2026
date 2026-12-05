module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_29152.EmpiricalProcess

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Parametric Convergence Rates with Polynomial Dependence on the Regularization Parameter

Uniform perturbation bounds, polynomial statistical convergence rates, contraction and local
inverse stability criteria, and Laplace-type Gibbs envelope bounds for empirical Sinkhorn
potentials on compact metric spaces under standard Lean axioms, formalized from Section 4 of
Denis Belomestny, *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with
Exponential and Polynomial Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`).

## Main declarations

- `Papers.«arxiv-2608.29152».sinkhornMapCont`, `Papers.«arxiv-2608.29152».quotSinkhornMap`,
  `Papers.«arxiv-2608.29152».quotResidualMap`,
  `Papers.«arxiv-2608.29152».quotSinkhornMap_fixed_of_isSchrodingerPair`:
  continuous Sinkhorn map, quotient Sinkhorn operator `Φ_ε`, and quotient residual operator
  `G_ε([u]) = [u - Φ_ε u]`.
- `Papers.«arxiv-2608.29152».PolyComplexityAssumption`,
  `Papers.«arxiv-2608.29152».PolyStabilityAssumption`:
  polynomial envelope/entropy complexity and residual stability assumptions on `PotentialQuotient`.
- `Papers.«arxiv-2608.29152».uniform_map_perturbation`:
  uniform quotient perturbation bound between empirical and population Sinkhorn operators.
- `Papers.«arxiv-2608.29152».polyRateConst`, `Papers.«arxiv-2608.29152».poly_rate_bound`,
  `Papers.«arxiv-2608.29152».poly_rate_summary`,
  `Papers.«arxiv-2608.29152».poly_rate_summary_exponent`:
  high-probability polynomial convergence rate for empirical Schrödinger potentials.
- `Papers.«arxiv-2608.29152».polyStabilityAssumption_of_contraction`,
  `Papers.«arxiv-2608.29152».LocalInverseAssumptions`,
  `Papers.«arxiv-2608.29152».local_inverse_stability`,
  `Papers.«arxiv-2608.29152».local_poly_rate_bound`,
  `Papers.«arxiv-2608.29152».local_poly_rate_summary`:
  quotient contraction and Fréchet local-inverse sufficient conditions for polynomial stability,
  together with the localized polynomial rate corollary.
- `Papers.«arxiv-2608.29152».laplace_gibbs_envelope_closedBall`,
  `Papers.«arxiv-2608.29152».laplace_gibbs_envelope`:
  polynomial Gibbs kernel envelope bound under lower ball-mass and local Hölder growth around a
  maximizer.

## Source correspondence

- Section 4.1 (`sec:polynomial`): `sinkhornMapCont`, `quotSinkhornMap`, `quotResidualMap`.
- Assumption 4.1 (`ass:poly-complexity`): `PolyComplexityAssumption`.
- Assumption 4.2 (`ass:poly-stability`): `PolyStabilityAssumption`.
- Lemma 4.3 (`lem:uniform-map-perturbation`): `uniform_map_perturbation`.
- Theorem 4.4 (`thm:poly-main`, equations (4.3)–(4.6)): `polyRateConst`, `poly_rate_bound`,
  `poly_rate_summary`, `poly_rate_summary_exponent`.
- Proposition 4.5 (`prop:poly-contraction`): `polyStabilityAssumption_of_contraction`.
- Proposition 4.6 (`prop:local-inverse`): `LocalInverseAssumptions`, `local_inverse_stability`.
- Corollary 4.7 (`cor:local-poly`): `local_poly_rate_bound`, `local_poly_rate_summary`.
- Lemma 4.8 (`lem:laplace-envelope`): `laplace_gibbs_envelope_closedBall`,
  `laplace_gibbs_envelope`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Bundled Continuous Sinkhorn Map and Quotient Operators -/

section QuotientOperators

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Continuous bundled Sinkhorn sweep `Φ_ε := T_ν^Y ∘ T_μ^X` on `C(X, ℝ)`. -/
def sinkhornMapCont (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (u : C(X, ℝ)) : C(X, ℝ) where
  toFun := sinkhornMap c ε μ ν u
  continuous_toFun := by
    let gu : C(Y, ℝ) := ⟨sinkhornOpX c ε μ u,
      continuous_sinkhornOpX μ hc hε u.continuous.measurable
        (B := ‖u‖) fun x ↦ Real.norm_eq_abs (u x) ▸ ContinuousMap.norm_coe_le_norm u x⟩
    have heq : sinkhornMap c ε μ ν u = sinkhornOpY c ε ν gu :=
      funext (sinkhornMap_def c ε μ ν u)
    rw [heq]
    exact continuous_sinkhornOpY ν hc hε gu.continuous.measurable
      (B := ‖gu‖) fun y ↦ Real.norm_eq_abs (gu y) ▸ ContinuousMap.norm_coe_le_norm gu y

@[simp]
theorem sinkhornMapCont_apply (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (u : C(X, ℝ)) (x : X) :
    sinkhornMapCont c hc hε μ ν u x = sinkhornMap c ε μ ν u x := by
  rfl

/-- Shifting a continuous potential by an additive constant shifts `sinkhornMapCont` by the same
constant. -/
theorem sinkhornMapCont_add_const (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (u : C(X, ℝ)) (a : ℝ) :
    sinkhornMapCont c hc hε μ ν (u + ContinuousMap.const X a) =
      sinkhornMapCont c hc hε μ ν u + ContinuousMap.const X a := by
  let gu : C(Y, ℝ) := ⟨sinkhornOpX c ε μ u,
    continuous_sinkhornOpX μ hc hε u.continuous.measurable
      (B := ‖u‖) fun z ↦ Real.norm_eq_abs (u z) ▸ ContinuousMap.norm_coe_le_norm u z⟩
  have hgu_shift : sinkhornOpX c ε μ ⇑(u + ContinuousMap.const X a) =
      fun y ↦ gu y + (-a) := by
    ext y
    have hcoe : (⇑(u + ContinuousMap.const X a) : X → ℝ) = fun z ↦ u z + a := rfl
    rw [hcoe, sinkhornOpX_add_const μ c hε y
      (integrable_exp_sub_div μ (hc.comp continuous_swap) hε u.continuous.measurable
        (fun z ↦ Real.norm_eq_abs (u z) ▸ ContinuousMap.norm_coe_le_norm u z) y) a]
    exact sub_eq_add_neg _ a
  ext x
  simp only [sinkhornMapCont_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    sinkhornMap_def]
  rw [hgu_shift, sinkhornOpY_add_const ν c hε x
    (integrable_exp_sub_div ν hc hε gu.continuous.measurable
      (fun y ↦ Real.norm_eq_abs (gu y) ▸ ContinuousMap.norm_coe_le_norm gu y) x) (-a)]
  exact sub_neg_eq_add (sinkhornOpY c ε ν gu x) a

/-- Quotient Sinkhorn operator `[u] ↦ [Φ_ε u]` on `PotentialQuotient X`. -/
def quotSinkhornMap (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν]
    (q : PotentialQuotient X) : PotentialQuotient X :=
  Quotient.liftOn' q
    (fun u ↦ Submodule.Quotient.mk (p := constSubmodule X) (sinkhornMapCont c hc hε μ ν u))
    fun u v huv ↦ by
      have heq : Submodule.Quotient.mk (p := constSubmodule X) u =
          Submodule.Quotient.mk (p := constSubmodule X) v := Quotient.sound' huv
      rw [Submodule.Quotient.eq, mem_constSubmodule_iff] at heq ⊢
      obtain ⟨a, ha⟩ := heq
      have hu : u = v + ContinuousMap.const X a := sub_eq_iff_eq_add'.mp ha
      refine ⟨a, ?_⟩
      rw [hu, sinkhornMapCont_add_const, add_sub_cancel_left]

@[simp]
theorem quotSinkhornMap_mkQ (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (u : C(X, ℝ)) :
    quotSinkhornMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) u) =
      Submodule.Quotient.mk (p := constSubmodule X) (sinkhornMapCont c hc hε μ ν u) := by
  rfl

/-- Quotient Sinkhorn residual operator `G_ε([u]) := [u] - [Φ_ε u] = [u - Φ_ε u]` on
`PotentialQuotient X`. -/
def quotResidualMap (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν]
    (q : PotentialQuotient X) : PotentialQuotient X :=
  q - quotSinkhornMap c hc hε μ ν q

/-- Definitional expansion of `quotResidualMap`. -/
theorem quotResidualMap_def (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (q : PotentialQuotient X) :
    quotResidualMap c hc hε μ ν q = q - quotSinkhornMap c hc hε μ ν q := by
  rfl

@[simp]
theorem quotResidualMap_mkQ (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (u : C(X, ℝ)) :
    quotResidualMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) u) =
      Submodule.Quotient.mk (p := constSubmodule X) (u - sinkhornMapCont c hc hε μ ν u) := by
  rw [quotResidualMap_def, quotSinkhornMap_mkQ, ← Submodule.Quotient.mk_sub]

/-- The quotient norm of `quotResidualMap` equals the quotient distance `d_∞(q, Φ_ε q)`. -/
theorem norm_quotResidualMap (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] (q : PotentialQuotient X) :
    ‖quotResidualMap c hc hε μ ν q‖ = dist q (quotSinkhornMap c hc hε μ ν q) := by
  rw [quotResidualMap_def, dist_eq_norm]

/-- For a Schrödinger potential pair `(f, g)`, `f` is a fixed point of `sinkhornMapCont`. -/
theorem sinkhornMapCont_eq_of_isSchrodingerPair (c : X × Y → ℝ) (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (hfg : IsSchrodingerPair c ε μ ν f g) :
    sinkhornMapCont c hc hε μ ν f = f := by
  rw [isSchrodingerPair_iff] at hfg
  ext x
  simp only [sinkhornMapCont_apply, sinkhornMap_def]
  have hg : (g : Y → ℝ) = sinkhornOpX c ε μ f := funext hfg.2
  rw [← hg, ← hfg.1 x]

/-- For a Schrödinger potential pair `(f, g)`, `[f]` is a fixed point of `quotSinkhornMap` and a
zero of `quotResidualMap`. -/
theorem quotSinkhornMap_fixed_of_isSchrodingerPair (c : X × Y → ℝ) (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (ν : Measure Y) [hν : IsProbabilityMeasure ν] {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (hfg : IsSchrodingerPair c ε μ ν f g) :
    quotSinkhornMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f) =
        Submodule.Quotient.mk (p := constSubmodule X) f ∧
      quotResidualMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f) = 0 := by
  have hfix : quotSinkhornMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f) =
      Submodule.Quotient.mk (p := constSubmodule X) f := by
    rw [quotSinkhornMap_mkQ, sinkhornMapCont_eq_of_isSchrodingerPair c hc hε μ ν hfg]
  exact ⟨hfix, by rw [quotResidualMap_def, hfix, sub_self]⟩

end QuotientOperators

/-! ### 2. Polynomial Complexity, Stability Assumptions, and Uniform Perturbation -/

section AssumptionsAndPerturbation

/-- Polynomial envelope and metric-entropy complexity assumption on the uniform parameterized
Gibbs section classes `paramSectionClassX` and `paramSectionClassY` over an admissible quotient set
`U ⊆ PotentialQuotient X`. -/
def PolyComplexityAssumption {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (U : Set (PotentialQuotient X)) (A₀ E₀ p a Hε : ℝ) : Prop :=
  0 ≤ A₀ ∧ 0 < E₀ ∧ 0 ≤ a ∧ a ≤ p ∧ 1 ≤ Hε ∧
    (∀ h ∈ paramSectionClassX c hc ε μ U, ∀ x : X, h x ≤ E₀ * ε ^ (-a)) ∧
    (∀ h ∈ paramSectionClassY c hc hε μ ν U, ∀ y : Y, h y ≤ E₀ * ε ^ (-a)) ∧
    (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
      Metric.coveringNumber (Real.toNNReal u) (paramSectionClassX c hc ε μ U) ≠ ⊤) ∧
    (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
      IntervalIntegrable
        (fun u ↦ √(Real.log (2 *
          ((Metric.coveringNumber (Real.toNNReal u) (paramSectionClassX c hc ε μ U)).toNat : ℝ))))
        volume t (E₀ * ε ^ (-a))) ∧
    (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
      Metric.coveringNumber (Real.toNNReal u) (paramSectionClassY c hc hε μ ν U) ≠ ⊤) ∧
    (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
      IntervalIntegrable
        (fun u ↦ √(Real.log (2 *
          ((Metric.coveringNumber (Real.toNNReal u)
            (paramSectionClassY c hc hε μ ν U)).toNat : ℝ))))
        volume t (E₀ * ε ^ (-a))) ∧
    ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a)) (paramSectionClassX c hc ε μ U) +
      ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a))
        (paramSectionClassY c hc hε μ ν U) ≤ A₀ * ε ^ (-p) * √Hε

/-- Definitional expansion of `PolyComplexityAssumption`. -/
theorem polyComplexityAssumption_def {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (U : Set (PotentialQuotient X)) (A₀ E₀ p a Hε : ℝ) :
    PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε =
      (0 ≤ A₀ ∧ 0 < E₀ ∧ 0 ≤ a ∧ a ≤ p ∧ 1 ≤ Hε ∧
        (∀ h ∈ paramSectionClassX c hc ε μ U, ∀ x : X, h x ≤ E₀ * ε ^ (-a)) ∧
        (∀ h ∈ paramSectionClassY c hc hε μ ν U, ∀ y : Y, h y ≤ E₀ * ε ^ (-a)) ∧
        (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
          Metric.coveringNumber (Real.toNNReal u) (paramSectionClassX c hc ε μ U) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
          IntervalIntegrable
            (fun u ↦ √(Real.log (2 *
              ((Metric.coveringNumber (Real.toNNReal u)
                (paramSectionClassX c hc ε μ U)).toNat : ℝ))))
            volume t (E₀ * ε ^ (-a))) ∧
        (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
          Metric.coveringNumber (Real.toNNReal u) (paramSectionClassY c hc hε μ ν U) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
          IntervalIntegrable
            (fun u ↦ √(Real.log (2 *
              ((Metric.coveringNumber (Real.toNNReal u)
                (paramSectionClassY c hc hε μ ν U)).toNat : ℝ))))
            volume t (E₀ * ε ^ (-a))) ∧
        ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a))
            (paramSectionClassX c hc ε μ U) +
          ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a))
            (paramSectionClassY c hc hε μ ν U) ≤ A₀ * ε ^ (-p) * √Hε) := by
  rfl

@[simp]
theorem polyComplexityAssumption_iff {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {U : Set (PotentialQuotient X)} {A₀ E₀ p a Hε : ℝ} :
    PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε ↔
      0 ≤ A₀ ∧ 0 < E₀ ∧ 0 ≤ a ∧ a ≤ p ∧ 1 ≤ Hε ∧
        (∀ h ∈ paramSectionClassX c hc ε μ U, ∀ x : X, h x ≤ E₀ * ε ^ (-a)) ∧
        (∀ h ∈ paramSectionClassY c hc hε μ ν U, ∀ y : Y, h y ≤ E₀ * ε ^ (-a)) ∧
        (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
          Metric.coveringNumber (Real.toNNReal u) (paramSectionClassX c hc ε μ U) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
          IntervalIntegrable
            (fun u ↦ √(Real.log (2 *
              ((Metric.coveringNumber (Real.toNNReal u)
                (paramSectionClassX c hc ε μ U)).toNat : ℝ))))
            volume t (E₀ * ε ^ (-a))) ∧
        (∀ u ∈ Set.Ioo 0 (E₀ * ε ^ (-a)),
          Metric.coveringNumber (Real.toNNReal u) (paramSectionClassY c hc hε μ ν U) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (E₀ * ε ^ (-a)),
          IntervalIntegrable
            (fun u ↦ √(Real.log (2 *
              ((Metric.coveringNumber (Real.toNNReal u)
                (paramSectionClassY c hc hε μ ν U)).toNat : ℝ))))
            volume t (E₀ * ε ^ (-a))) ∧
        ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a))
            (paramSectionClassX c hc ε μ U) +
          ProbabilityTheory.absDudleyEntropyIntegral (E₀ * ε ^ (-a))
            (paramSectionClassY c hc hε μ ν U) ≤ A₀ * ε ^ (-p) * √Hε := by
  rfl

/-- Polynomial quotient residual stability assumption bounding `d_∞([u], [f])` by
`K₀ * ε ^ (-r) * d_∞([u], [Φ_ε u])` across `U ⊆ PotentialQuotient X`. -/
def PolyStabilityAssumption {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (U : Set (PotentialQuotient X)) (f : C(X, ℝ)) (K₀ r : ℝ) : Prop :=
  0 ≤ K₀ ∧ 0 ≤ r ∧
    ∀ q ∈ U, dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
      K₀ * ε ^ (-r) * dist q (quotSinkhornMap c hc hε μ ν q)

/-- Definitional expansion of `PolyStabilityAssumption`. -/
theorem polyStabilityAssumption_def {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (U : Set (PotentialQuotient X)) (f : C(X, ℝ)) (K₀ r : ℝ) :
    PolyStabilityAssumption μ ν c hc hε U f K₀ r =
      (0 ≤ K₀ ∧ 0 ≤ r ∧
        ∀ q ∈ U, dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
          K₀ * ε ^ (-r) * dist q (quotSinkhornMap c hc hε μ ν q)) := by
  rfl

@[simp]
theorem polyStabilityAssumption_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)} {K₀ r : ℝ} :
    PolyStabilityAssumption μ ν c hc hε U f K₀ r ↔
      0 ≤ K₀ ∧ 0 ≤ r ∧
        ∀ q ∈ U, dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
          K₀ * ε ^ (-r) * dist q (quotSinkhornMap c hc hε μ ν q) := by
  rfl

private lemma abs_log_le_two_mul_abs_sub_one {t : ℝ} (ht : |t - 1| ≤ 1 / 2) :
    |Real.log t| ≤ 2 * |t - 1| := by
  have ht_half : 1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
  have ht_pos : 0 < t := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  · rw [abs_of_nonpos (Real.log_nonpos ht_pos.le h1.le),
      abs_of_neg (sub_neg.mpr h1), ← Real.log_inv]
    have hlog_inv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    have hinv_le : t⁻¹ - 1 ≤ 2 * (1 - t) := by
      have hmul : (t⁻¹ - 1) * t = 1 - t := by field_simp [ht_pos.ne']
      have hle : (t⁻¹ - 1) * (1 / 2) ≤ (t⁻¹ - 1) * t :=
        mul_le_mul_of_nonneg_left ht_half
          (sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr h1.le))
      linarith
    linarith

private lemma paramSectionClassX_nonneg {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X]
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ}
    {μ : Measure X} {U : Set (PotentialQuotient X)}
    {h : C(X, ℝ)} (hh : h ∈ paramSectionClassX c hc ε μ U) (x : X) :
    0 ≤ h x := by
  rw [mem_paramSectionClassX_iff] at hh
  rcases hh with ⟨u, y, _, rfl⟩
  simp only [paramSectionContinuousX_apply, paramSectionX_def, normSectionX_def]
  exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

private lemma paramSectionClassY_nonneg {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {U : Set (PotentialQuotient X)}
    {h : C(Y, ℝ)} (hh : h ∈ paramSectionClassY c hc hε μ ν U) (y : Y) :
    0 ≤ h y := by
  rw [mem_paramSectionClassY_iff] at hh
  rcases hh with ⟨u, x, _, rfl⟩
  simp only [paramSectionContinuousY_apply, paramSectionY_def, normSectionY_def]
  exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Under `PolyComplexityAssumption`, empirical discrepancies over `paramSectionClassX` are
bounded above for every sample `x : Fin n → X` (`0 < n`). -/
theorem bddAbove_paramSectionClassX_of_polyComplexity {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {U : Set (PotentialQuotient X)} {A₀ E₀ p a Hε : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    BddAbove ((fun s ↦ |ProbabilityTheory.empiricalExpectation x s - ∫ z, s z ∂μ|) ''
      ((⇑) '' paramSectionClassX c hc ε μ U)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases hcomp with ⟨_, _, _, _, _, henvX, _, _, _, _, _, _⟩
  refine ProbabilityTheory.bddAbove_empiricalSupDiscrepancy_of_osc μ ?_ (B := E₀ * ε ^ (-a)) ?_ x
  · rintro _ ⟨h, hh, rfl⟩
    exact Integrable.of_bound h.continuous.aestronglyMeasurable (E₀ * ε ^ (-a))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (paramSectionClassX_nonneg hh z)]
        exact henvX h hh z)
  · rintro _ ⟨h, hh, rfl⟩ z₁ z₂
    have h10 := paramSectionClassX_nonneg hh z₁
    have h1B := henvX h hh z₁
    have h20 := paramSectionClassX_nonneg hh z₂
    have h2B := henvX h hh z₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under `PolyComplexityAssumption`, empirical discrepancies over `paramSectionClassY` are
bounded above for every sample `y : Fin n → Y` (`0 < n`). -/
theorem bddAbove_paramSectionClassY_of_polyComplexity {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {U : Set (PotentialQuotient X)} {A₀ E₀ p a Hε : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    {n : ℕ} (hn : 0 < n) (y : Fin n → Y) :
    BddAbove ((fun r ↦ |ProbabilityTheory.empiricalExpectation y r - ∫ z, r z ∂ν|) ''
      ((⇑) '' paramSectionClassY c hc hε μ ν U)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases hcomp with ⟨_, _, _, _, _, _, henvY, _, _, _, _, _⟩
  refine ProbabilityTheory.bddAbove_empiricalSupDiscrepancy_of_osc ν ?_ (B := E₀ * ε ^ (-a)) ?_ y
  · rintro _ ⟨h, hh, rfl⟩
    exact Integrable.of_bound h.continuous.aestronglyMeasurable (E₀ * ε ^ (-a))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (paramSectionClassY_nonneg hh z)]
        exact henvY h hh z)
  · rintro _ ⟨h, hh, rfl⟩ z₁ z₂
    have h10 := paramSectionClassY_nonneg hh z₁
    have h1B := henvY h hh z₁
    have h20 := paramSectionClassY_nonneg hh z₂
    have h2B := henvY h hh z₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform perturbation bound for the quotient Sinkhorn operator: whenever the uniform empirical
discrepancies `Z_μ` and `Z_ν` over `paramSectionClassX` and `paramSectionClassY` are at most `1/2`,
every `q ∈ U` satisfies `d_∞(Φ̂_{ε,n} q, Φ_ε q) ≤ 2 ε (Z_μ + Z_ν)`. -/
theorem uniform_map_perturbation {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (U : Set (PotentialQuotient X)) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → Y)
    (hbddX : BddAbove ((fun s ↦ |ProbabilityTheory.empiricalExpectation x s - ∫ z, s z ∂μ|) ''
      ((⇑) '' paramSectionClassX c hc ε μ U)))
    (hbddY : BddAbove ((fun r ↦ |ProbabilityTheory.empiricalExpectation y r - ∫ z, r z ∂ν|) ''
      ((⇑) '' paramSectionClassY c hc hε μ ν U)))
    (hZ : max
      (ProbabilityTheory.empiricalSupDiscrepancy μ ((⇑) '' paramSectionClassX c hc ε μ U) x)
      (ProbabilityTheory.empiricalSupDiscrepancy ν ((⇑) '' paramSectionClassY c hc hε μ ν U) y) ≤
      1 / 2) :
    ∀ q ∈ U,
      dist
        (quotSinkhornMap c hc hε (empiricalMeasure x)
          (hμ := isProbabilityMeasure_empiricalMeasure hn x)
          (empiricalMeasure y) (hν := isProbabilityMeasure_empiricalMeasure hn y) q)
        (quotSinkhornMap c hc hε μ ν q) ≤
      2 * ε *
        (ProbabilityTheory.empiricalSupDiscrepancy μ ((⇑) '' paramSectionClassX c hc ε μ U) x +
          ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' paramSectionClassY c hc hε μ ν U) y) := by
  let hμ_emp : IsProbabilityMeasure (empiricalMeasure x) :=
    isProbabilityMeasure_empiricalMeasure hn x
  let hν_emp : IsProbabilityMeasure (empiricalMeasure y) :=
    isProbabilityMeasure_empiricalMeasure hn y
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by simp : μ univ ≠ 0)
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ν univ ≠ 0)
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  set Zμ :=
    ProbabilityTheory.empiricalSupDiscrepancy μ ((⇑) '' paramSectionClassX c hc ε μ U) x
  set Zν :=
    ProbabilityTheory.empiricalSupDiscrepancy ν ((⇑) '' paramSectionClassY c hc hε μ ν U) y
  have hZμ_nn : 0 ≤ Zμ := ProbabilityTheory.empiricalSupDiscrepancy_nonneg _ _ _
  have hZν_nn : 0 ≤ Zν := ProbabilityTheory.empiricalSupDiscrepancy_nonneg _ _ _
  have hZμ_le : Zμ ≤ 1 / 2 := (le_max_left Zμ Zν).trans hZ
  have hZν_le : Zν ≤ 1 / 2 := (le_max_right Zμ Zν).trans hZ
  intro q hq
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (constSubmodule X) q
  let gu : C(Y, ℝ) := ⟨sinkhornOpX c ε μ u,
    continuous_sinkhornOpX μ hc hε u.continuous.measurable
      (B := ‖u‖) fun z ↦ Real.norm_eq_abs (u z) ▸ ContinuousMap.norm_coe_le_norm u z⟩
  let ghat : C(Y, ℝ) := ⟨sinkhornOpX c ε (empiricalMeasure x) u,
    continuous_sinkhornOpX (empiricalMeasure x) hc hε u.continuous.measurable
      (B := ‖u‖) fun z ↦ Real.norm_eq_abs (u z) ▸ ContinuousMap.norm_coe_le_norm u z⟩
  have hshiftX : ∀ y' : Y, |ghat y' - gu y'| ≤ 2 * ε * Zμ := fun y' ↦ by
    let s : C(X, ℝ) := paramSectionContinuousX c hc ε μ u y'
    have hs_mem : (s : X → ℝ) ∈ (⇑) '' paramSectionClassX c hc ε μ U :=
      ⟨s, (mem_paramSectionClassX_iff c hc ε μ U s).mpr ⟨u, y', hq, rfl⟩, rfl⟩
    have hdev : |ProbabilityTheory.empiricalExpectation x s - ∫ z, s z ∂μ| ≤ Zμ :=
      ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbddX hs_mem
    have hint1 : ∫ z, s z ∂μ = 1 := by
      simp only [s, paramSectionContinuousX_apply, paramSectionX_def]
      exact integral_normSectionX μ hc hε u y'
    rw [hint1] at hdev
    set t := ProbabilityTheory.empiricalExpectation x s
    have ht_half : |t - 1| ≤ 1 / 2 := hdev.trans hZμ_le
    have ht_pos : 0 < t := by linarith [(abs_le.mp ht_half).1]
    have hD_pos : 0 < ∫ z, Real.exp ((u z - c (z, y')) / ε) ∂μ :=
      integral_exp_sub_div_pos μ (hc.comp continuous_swap) hε u.continuous.measurable
        (fun z ↦ Real.norm_eq_abs (u z) ▸ ContinuousMap.norm_coe_le_norm u z) y'
    have ht_eq : t = (∫ z, Real.exp ((u z - c (z, y')) / ε) ∂empiricalMeasure x) /
        ∫ z, Real.exp ((u z - c (z, y')) / ε) ∂μ := by
      dsimp [t]
      rw [← integral_empiricalMeasure]
      simp only [s, paramSectionContinuousX_apply, paramSectionX_def, normSectionX_def,
        div_eq_mul_inv, integral_mul_const]
    have hN_eq : (∫ z, Real.exp ((u z - c (z, y')) / ε) ∂empiricalMeasure x) =
        t * ∫ z, Real.exp ((u z - c (z, y')) / ε) ∂μ := by
      rw [ht_eq, div_mul_cancel₀ _ hD_pos.ne']
    have hdiff : ghat y' - gu y' = -ε * Real.log t := by
      change sinkhornOpX c ε (empiricalMeasure x) u y' - sinkhornOpX c ε μ u y' = -ε * Real.log t
      simp only [sinkhornOpX_def, hN_eq]
      rw [Real.log_mul ht_pos.ne' hD_pos.ne']
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos hε]
    calc ε * |Real.log t|
        ≤ ε * (2 * |t - 1|) := mul_le_mul_of_nonneg_left (abs_log_le_two_mul_abs_sub_one ht_half)
          hε.le
      _ ≤ ε * (2 * Zμ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev zero_le_two)
          hε.le
      _ = 2 * ε * Zμ := by ring
  let T_emp_gu : C(X, ℝ) := ⟨sinkhornOpY c ε (empiricalMeasure y) gu,
    continuous_sinkhornOpY (empiricalMeasure y) hc hε gu.continuous.measurable
      (B := ‖gu‖) fun y' ↦ Real.norm_eq_abs (gu y') ▸ ContinuousMap.norm_coe_le_norm gu y'⟩
  have hshiftY : ∀ x' : X, |T_emp_gu x' - sinkhornMapCont c hc hε μ ν u x'| ≤ 2 * ε * Zν :=
      fun x' ↦ by
    let r : C(Y, ℝ) := paramSectionContinuousY c hc hε μ ν u x'
    have hr_mem : (r : Y → ℝ) ∈ (⇑) '' paramSectionClassY c hc hε μ ν U :=
      ⟨r, (mem_paramSectionClassY_iff c hc hε μ ν U r).mpr ⟨u, x', hq, rfl⟩, rfl⟩
    have hdev : |ProbabilityTheory.empiricalExpectation y r - ∫ z, r z ∂ν| ≤ Zν :=
      ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbddY hr_mem
    have hint1 : ∫ z, r z ∂ν = 1 := by
      simp only [r, paramSectionContinuousY_apply, paramSectionY_def]
      exact integral_normSectionY ν hc hε gu x'
    rw [hint1] at hdev
    set t := ProbabilityTheory.empiricalExpectation y r
    have ht_half : |t - 1| ≤ 1 / 2 := hdev.trans hZν_le
    have ht_pos : 0 < t := by linarith [(abs_le.mp ht_half).1]
    have hD_pos : 0 < ∫ z, Real.exp ((gu z - c (x', z)) / ε) ∂ν :=
      integral_exp_sub_div_pos ν hc hε gu.continuous.measurable
        (fun z ↦ Real.norm_eq_abs (gu z) ▸ ContinuousMap.norm_coe_le_norm gu z) x'
    have ht_eq : t = (∫ z, Real.exp ((gu z - c (x', z)) / ε) ∂empiricalMeasure y) /
        ∫ z, Real.exp ((gu z - c (x', z)) / ε) ∂ν := by
      dsimp [t]
      rw [← integral_empiricalMeasure]
      simp only [r, paramSectionContinuousY_apply, paramSectionY_def, normSectionY_def,
        div_eq_mul_inv, integral_mul_const]
      rfl
    have hN_eq : (∫ z, Real.exp ((gu z - c (x', z)) / ε) ∂empiricalMeasure y) =
        t * ∫ z, Real.exp ((gu z - c (x', z)) / ε) ∂ν := by
      rw [ht_eq, div_mul_cancel₀ _ hD_pos.ne']
    have hdiff : T_emp_gu x' - sinkhornMapCont c hc hε μ ν u x' = -ε * Real.log t := by
      have h1 : T_emp_gu x' = sinkhornOpY c ε (empiricalMeasure y) gu x' := rfl
      have h2 : sinkhornMapCont c hc hε μ ν u x' = sinkhornOpY c ε ν gu x' := by
        rw [sinkhornMapCont_apply, sinkhornMap_def]
        rfl
      rw [h1, h2, sinkhornOpY_def, sinkhornOpY_def, hN_eq, Real.log_mul ht_pos.ne' hD_pos.ne']
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos hε]
    calc ε * |Real.log t|
        ≤ ε * (2 * |t - 1|) := mul_le_mul_of_nonneg_left (abs_log_le_two_mul_abs_sub_one ht_half)
          hε.le
      _ ≤ ε * (2 * Zν) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev zero_le_two)
          hε.le
      _ = 2 * ε * Zν := by ring
  rw [quotSinkhornMap_mkQ, quotSinkhornMap_mkQ]
  have hdist1 : dist
      (Submodule.Quotient.mk (p := constSubmodule X)
        (sinkhornMapCont c hc hε (empiricalMeasure x) (empiricalMeasure y) u))
      (Submodule.Quotient.mk (p := constSubmodule X) T_emp_gu) ≤ 2 * ε * Zμ := by
    rw [dist_mkQ_eq_half_osc]
    have hfn1 : (⇑(sinkhornMapCont c hc hε (empiricalMeasure x) (empiricalMeasure y) u -
        T_emp_gu) : X → ℝ) =
        fun x' ↦ sinkhornOpY c ε (empiricalMeasure y) ghat x' -
          sinkhornOpY c ε (empiricalMeasure y) gu x' := by
      ext x'
      simp only [ContinuousMap.sub_apply, sinkhornMapCont_apply, sinkhornMap_def]
      rfl
    have hfn2 : (⇑(ghat - gu) : Y → ℝ) = fun y' ↦ ghat y' - gu y' := rfl
    have hosc_le : osc (⇑(sinkhornMapCont c hc hε (empiricalMeasure x) (empiricalMeasure y) u -
        T_emp_gu)) ≤ osc (⇑(ghat - gu)) := by
      rw [hfn1, hfn2]
      exact osc_sinkhornOpY_sub_le (empiricalMeasure y) hc hε ghat.continuous.measurable
        gu.continuous.measurable
        (fun y' ↦ Real.norm_eq_abs (ghat y') ▸ ContinuousMap.norm_coe_le_norm ghat y')
        (fun y' ↦ Real.norm_eq_abs (gu y') ▸ ContinuousMap.norm_coe_le_norm gu y')
    have hnorm_g : ‖ghat - gu‖ ≤ 2 * ε * Zμ :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun y' ↦ by
        simpa [Real.norm_eq_abs] using hshiftX y'
    have hosc_g : osc (⇑(ghat - gu)) ≤ 2 * (2 * ε * Zμ) :=
      (osc_le_two_mul_norm (ghat - gu)).trans (mul_le_mul_of_nonneg_left hnorm_g zero_le_two)
    linarith
  have hdist2 : dist (Submodule.Quotient.mk (p := constSubmodule X) T_emp_gu)
      (Submodule.Quotient.mk (p := constSubmodule X) (sinkhornMapCont c hc hε μ ν u)) ≤
      2 * ε * Zν := by
    refine (dist_mkQ_le_norm T_emp_gu (sinkhornMapCont c hc hε μ ν u)).trans ?_
    exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x' ↦ by
      simpa [Real.norm_eq_abs] using hshiftY x'
  let q_emp := Submodule.Quotient.mk (p := constSubmodule X)
    (sinkhornMapCont c hc hε (empiricalMeasure x) (empiricalMeasure y) u)
  let q_mid := Submodule.Quotient.mk (p := constSubmodule X) T_emp_gu
  let q_pop := Submodule.Quotient.mk (p := constSubmodule X) (sinkhornMapCont c hc hε μ ν u)
  calc dist q_emp q_pop
      ≤ dist q_emp q_mid + dist q_mid q_pop := dist_triangle q_emp q_mid q_pop
    _ ≤ 2 * ε * Zμ + 2 * ε * Zν := add_le_add hdist1 hdist2
    _ = 2 * ε * (Zμ + Zν) := by ring

end AssumptionsAndPerturbation

/-! ### 3. Polynomial Convergence Rate Theorem -/

section PolynomialMainTheorem

/-- Universal numerical constant `C = 4 * dudleyConst = 192` governing the polynomial statistical
convergence rate. -/
def polyRateConst : ℝ :=
  4 * dudleyConst

/-- Definitional expansion of `polyRateConst`. -/
theorem polyRateConst_def : polyRateConst = 4 * dudleyConst := by
  rfl

/-- Numerical evaluation `polyRateConst = 192`. -/
theorem polyRateConst_eq_num : polyRateConst = 192 := by
  rw [polyRateConst_def, dudleyConst_def]
  norm_num

private lemma prod_prob_lower_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {A₁ : Set Ω₁} {A₂ : Set Ω₂} {B T : Set (Ω₁ × Ω₂)} {δ δ_loc : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA₁ : 1 - δ / 2 ≤ P₁.real A₁) (hA₂ : 1 - δ / 2 ≤ P₂.real A₂)
    (hB : (P₁.prod P₂).real B ≤ δ_loc)
    (hsub : (A₁ ×ˢ A₂) \ B ⊆ T) :
    1 - δ - δ_loc ≤ (P₁.prod P₂).real T := by
  have hprod_real : (P₁.prod P₂).real (A₁ ×ˢ A₂) = P₁.real A₁ * P₂.real A₂ := by
    simp only [Measure.real, Measure.prod_prod,
      ENNReal.toReal_mul]
  have hprod_ge : 1 - δ ≤ (P₁.prod P₂).real (A₁ ×ˢ A₂) := by
    have h1 : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
    have h2 : (1 - δ / 2) * (1 - δ / 2) ≤ P₁.real A₁ * P₂.real A₂ :=
      mul_le_mul hA₁ hA₂ (by linarith) (measureReal_nonneg)
    linarith
  have hcov : A₁ ×ˢ A₂ ⊆ ((A₁ ×ˢ A₂) \ B) ∪ B := fun p hp ↦ by
    by_cases hpB : p ∈ B
    · exact Or.inr hpB
    · exact Or.inl ⟨hp, hpB⟩
  have hunion_le : (P₁.prod P₂).real (A₁ ×ˢ A₂) ≤
      (P₁.prod P₂).real ((A₁ ×ˢ A₂) \ B) + (P₁.prod P₂).real B := by
    have hmeas_le : (P₁.prod P₂) (A₁ ×ˢ A₂) ≤
        (P₁.prod P₂) ((A₁ ×ˢ A₂) \ B) + (P₁.prod P₂) B :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hfin1 : (P₁.prod P₂) ((A₁ ×ˢ A₂) \ B) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : (P₁.prod P₂) B ≠ ⊤ := measure_ne_top _ _
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hmeas_le
    simpa only [Measure.real, ENNReal.toReal_add hfin1 hfin2] using htoReal
  have hdiff_le : (P₁.prod P₂).real ((A₁ ×ˢ A₂) \ B) ≤ (P₁.prod P₂).real T :=
    measureReal_mono hsub
  linarith

private lemma poly_rate_core {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)} {A₀ E₀ p a Hε K₀ r : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    (hstab : PolyStabilityAssumption μ ν c hc hε U f K₀ r)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ δ_loc : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hloc : ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∉ U} ≤ δ_loc)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ - δ_loc ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        (polyRateConst * K₀ / √(n : ℝ)) *
          (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))} := by
  have hcomp' := hcomp
  rcases hcomp' with
    ⟨hA₀, hE₀, _, _, hHε, henvX, henvY, hcovX, hintX, hcovY, hintY, hent_sum⟩
  rcases hstab with ⟨hK₀, _, hstab_ineq⟩
  set B := E₀ * ε ^ (-a)
  have hB_pos : 0 < B := mul_pos hE₀ (Real.rpow_pos_of_pos hε (-a))
  have hδ2_pos : 0 < δ / 2 := half_pos hδ
  have hδ2_lt : δ / 2 < 1 := by linarith
  have h4δ : (2 : ℝ) / (δ / 2) = 4 / δ := by ring
  let FX := paramSectionClassX c hc ε μ U
  let FY := paramSectionClassY c hc hε μ ν U
  have hprobX := empirical_process_sup_bound μ hn hB_pos
    (fun h hh z ↦ ⟨paramSectionClassX_nonneg hh z, henvX h hh z⟩) hcovX hintX hδ2_pos hδ2_lt
  have hprobY := empirical_process_sup_bound ν hn hB_pos
    (fun h hh z ↦ ⟨paramSectionClassY_nonneg hh z, henvY h hh z⟩) hcovY hintY hδ2_pos hδ2_lt
  rw [h4δ] at hprobX hprobY
  refine prod_prob_lower_bound (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)
    hδ hδ1 hprobX hprobY hloc ?_
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hmem_not⟩
  have hmemU : Submodule.Quotient.mk (p := constSubmodule X) (fhat x y) ∈ U :=
    not_not.mp hmem_not
  set Zμ := ProbabilityTheory.empiricalSupDiscrepancy μ ((⇑) '' FX) x
  set Zν := ProbabilityTheory.empiricalSupDiscrepancy ν ((⇑) '' FY) y
  have hZμ_nn : 0 ≤ Zμ := ProbabilityTheory.empiricalSupDiscrepancy_nonneg _ _ _
  have hZν_nn : 0 ≤ Zν := ProbabilityTheory.empiricalSupDiscrepancy_nonneg _ _ _
  have hΓX_nn : 0 ≤ ProbabilityTheory.absDudleyEntropyIntegral B FX :=
    ProbabilityTheory.absDudleyEntropyIntegral_nonneg B FX
  have hΓY_nn : 0 ≤ ProbabilityTheory.absDudleyEntropyIntegral B FY :=
    ProbabilityTheory.absDudleyEntropyIntegral_nonneg B FY
  have hZ_sum : Zμ + Zν ≤ (2 * dudleyConst / √(n : ℝ)) *
      (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ))) := by
    have hx' : Zμ ≤ (dudleyConst / √(n : ℝ)) *
        (ProbabilityTheory.absDudleyEntropyIntegral B FX + B * √(Real.log (4 / δ))) := hx
    have hy' : Zν ≤ (dudleyConst / √(n : ℝ)) *
        (ProbabilityTheory.absDudleyEntropyIntegral B FY + B * √(Real.log (4 / δ))) := hy
    have hsum1 : ProbabilityTheory.absDudleyEntropyIntegral B FX +
        ProbabilityTheory.absDudleyEntropyIntegral B FY + 2 * (B * √(Real.log (4 / δ))) ≤
        2 * (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ))) := by
      have hA_nn : 0 ≤ A₀ * ε ^ (-p) * √Hε := by positivity
      linarith
    have hconst_nn : 0 ≤ dudleyConst / √(n : ℝ) := by rw [dudleyConst_def]; positivity
    calc Zμ + Zν
        ≤ (dudleyConst / √(n : ℝ)) *
            (ProbabilityTheory.absDudleyEntropyIntegral B FX +
              ProbabilityTheory.absDudleyEntropyIntegral B FY +
              2 * (B * √(Real.log (4 / δ)))) := by linarith
      _ ≤ (dudleyConst / √(n : ℝ)) * (2 * (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ)))) :=
          mul_le_mul_of_nonneg_left hsum1 hconst_nn
      _ = (2 * dudleyConst / √(n : ℝ)) * (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ))) := by
          ring
  have hmax_le : max Zμ Zν ≤ 1 / 2 := by
    have hmax_sum : max Zμ Zν ≤ Zμ + Zν := max_le (by linarith) (by linarith)
    have hbrack_nn : 0 ≤ A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ)) := by
      have hlog_nn : 0 ≤ Real.log (4 / δ) :=
        Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
      positivity
    have h2le4 : (2 * dudleyConst / √(n : ℝ)) * (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ))) ≤
        polyRateConst * (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ))) * (√(n : ℝ))⁻¹ := by
      rw [polyRateConst_def, dudleyConst_def, div_eq_mul_inv]
      have hinv_nn : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
      nlinarith
    exact (hmax_sum.trans hZ_sum).trans (h2le4.trans hsmall)
  have hpert := uniform_map_perturbation μ ν c hc hε U hn x y
    (bddAbove_paramSectionClassX_of_polyComplexity hcomp hn x)
    (bddAbove_paramSectionClassY_of_polyComplexity hcomp hn y) hmax_le
    (Submodule.Quotient.mk (p := constSubmodule X) (fhat x y)) hmemU
  let hμ_emp : IsProbabilityMeasure (empiricalMeasure x) :=
    isProbabilityMeasure_empiricalMeasure hn x
  let hν_emp : IsProbabilityMeasure (empiricalMeasure y) :=
    isProbabilityMeasure_empiricalMeasure hn y
  have hfix_emp := (quotSinkhornMap_fixed_of_isSchrodingerPair c hc hε
    (empiricalMeasure x) (empiricalMeasure y) (hemp x y)).1
  set qhat := Submodule.Quotient.mk (p := constSubmodule X) (fhat x y)
  set qf := Submodule.Quotient.mk (p := constSubmodule X) f
  have hdist_fhat : dist qhat qf ≤ 2 * K₀ * ε ^ (1 - r) * (Zμ + Zν) := by
    have h1 := hstab_ineq qhat hmemU
    have hdist_eq : dist qhat (quotSinkhornMap c hc hε μ ν qhat) =
        dist (quotSinkhornMap c hc hε (empiricalMeasure x) (empiricalMeasure y) qhat)
          (quotSinkhornMap c hc hε μ ν qhat) := by
      congr 1
      exact hfix_emp.symm
    rw [hdist_eq] at h1
    have h2 : K₀ * ε ^ (-r) *
        dist (quotSinkhornMap c hc hε (empiricalMeasure x) (empiricalMeasure y) qhat)
          (quotSinkhornMap c hc hε μ ν qhat) ≤
        K₀ * ε ^ (-r) * (2 * ε * (Zμ + Zν)) :=
      mul_le_mul_of_nonneg_left hpert (mul_nonneg hK₀ (Real.rpow_pos_of_pos hε (-r)).le)
    have hpow : ε ^ (-r) * ε = ε ^ (1 - r) := by
      rw [← Real.rpow_add_one hε.ne']
      congr 1
      ring
    calc dist qhat qf
        ≤ K₀ * ε ^ (-r) * (2 * ε * (Zμ + Zν)) := h1.trans h2
      _ = 2 * K₀ * (ε ^ (-r) * ε) * (Zμ + Zν) := by ring
      _ = 2 * K₀ * ε ^ (1 - r) * (Zμ + Zν) := by rw [hpow]
  have hpow_p : ε ^ (1 - r) * ε ^ (-p) = ε ^ (1 - r - p) := by
    rw [← Real.rpow_add hε, ← sub_eq_add_neg]
  have hpow_a : ε ^ (1 - r) * ε ^ (-a) = ε ^ (1 - r - a) := by
    rw [← Real.rpow_add hε, ← sub_eq_add_neg]
  change dist qhat qf ≤
    (polyRateConst * K₀ / √(n : ℝ)) *
      (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))
  calc dist qhat qf
      ≤ 2 * K₀ * ε ^ (1 - r) * ((2 * dudleyConst / √(n : ℝ)) *
          (A₀ * ε ^ (-p) * √Hε + B * √(Real.log (4 / δ)))) :=
        hdist_fhat.trans (mul_le_mul_of_nonneg_left hZ_sum (by positivity))
    _ = (polyRateConst * K₀ / √(n : ℝ)) *
          (A₀ * (ε ^ (1 - r) * ε ^ (-p)) * √Hε + E₀ * (ε ^ (1 - r) * ε ^ (-a)) *
            √(Real.log (4 / δ))) := by
        dsimp [B]
        rw [polyRateConst_def]
        ring
    _ = (polyRateConst * K₀ / √(n : ℝ)) *
          (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ))) := by
        rw [hpow_p, hpow_a]

/-- High-probability polynomial statistical convergence rate for empirical Sinkhorn potentials
under `PolyComplexityAssumption` and `PolyStabilityAssumption`. -/
theorem poly_rate_bound {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)}
    {A₀ E₀ p a Hε K₀ r : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    (hstab : PolyStabilityAssumption μ ν c hc hε U f K₀ r)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    (hU_ae : ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)),
      Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∈ U)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        (polyRateConst * K₀ / √(n : ℝ)) *
          (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))} := by
  have hloc0 : ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∉ U} ≤ 0 := by
    have hzero : ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))
        {q : (Fin n → X) × (Fin n → Y) |
          Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∉ U} = 0 :=
      ae_iff.mp hU_ae
    simp [Measure.real, hzero]
  simpa only [sub_zero] using
    poly_rate_core μ ν hc hε hcomp hstab hn fhat ghat hemp hδ hδ1 hloc0 hsmall

private lemma poly_rate_rhs_simplify {A₀ E₀ p a Hε K₀ r ε δ : ℝ} {n : ℕ}
    (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀) (hK₀ : 0 ≤ K₀) (hap : a ≤ p) (hHε : 1 ≤ Hε)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (polyRateConst * K₀ / √(n : ℝ)) *
        (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ))) ≤
      2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) *
        √((Hε + Real.log (1 / δ)) / (n : ℝ)) := by
  have hpow_le : ε ^ (1 - r - a) ≤ ε ^ (1 - r - p) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hlog1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hlog4_le : Real.log 4 ≤ 2 := by
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hexp2
      _ = 2 := Real.log_exp 2
  have hlog4δ_le : Real.log (4 / δ) ≤ 4 * (Hε + Real.log (1 / δ)) := by
    have hsplit : Real.log (4 / δ) = Real.log 4 + Real.log (1 / δ) := by
      rw [show (4 / δ : ℝ) = 4 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (one_div_pos.mpr hδ).ne']
    linarith
  have hsqrt_log : √(Real.log (4 / δ)) ≤ 2 * √(Hε + Real.log (1 / δ)) := by
    calc √(Real.log (4 / δ))
        ≤ √(4 * (Hε + Real.log (1 / δ))) := Real.sqrt_le_sqrt hlog4δ_le
      _ = √4 * √(Hε + Real.log (1 / δ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * √(Hε + Real.log (1 / δ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_H : √Hε ≤ 2 * √(Hε + Real.log (1 / δ)) := by
    have hle : √Hε ≤ √(Hε + Real.log (1 / δ)) := Real.sqrt_le_sqrt (by linarith)
    have hnn : 0 ≤ √(Hε + Real.log (1 / δ)) := Real.sqrt_nonneg _
    linarith
  have hbrack : A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)) ≤
      2 * (A₀ + E₀) * ε ^ (1 - r - p) * √(Hε + Real.log (1 / δ)) := by
    have h1 : A₀ * ε ^ (1 - r - p) * √Hε ≤
        A₀ * ε ^ (1 - r - p) * (2 * √(Hε + Real.log (1 / δ))) :=
      mul_le_mul_of_nonneg_left hsqrt_H (mul_nonneg hA₀ (Real.rpow_pos_of_pos hε _).le)
    have h2 : E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)) ≤
        E₀ * ε ^ (1 - r - p) * (2 * √(Hε + Real.log (1 / δ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hE₀) hsqrt_log
        (Real.sqrt_nonneg _) (mul_nonneg hE₀ (Real.rpow_pos_of_pos hε _).le)
    linarith
  have hconst_nn : 0 ≤ polyRateConst * K₀ / √(n : ℝ) := by
    rw [polyRateConst_eq_num]
    positivity
  have hsqrt_div : √((Hε + Real.log (1 / δ)) / (n : ℝ)) =
      √(Hε + Real.log (1 / δ)) / √(n : ℝ) :=
    Real.sqrt_div (by linarith) (n : ℝ)
  rw [hsqrt_div]
  calc (polyRateConst * K₀ / √(n : ℝ)) *
        (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))
      ≤ (polyRateConst * K₀ / √(n : ℝ)) *
          (2 * (A₀ + E₀) * ε ^ (1 - r - p) * √(Hε + Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left hbrack hconst_nn
    _ = 2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) *
          (√(Hε + Real.log (1 / δ)) / √(n : ℝ)) := by ring

/-- Simplified polynomial rate bound when `0 < ε ≤ 1`, combining both error terms into
`ε ^ (1 - r - p) * √((Hε + log (1 / δ)) / n)`. -/
theorem poly_rate_summary {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)}
    {A₀ E₀ p a Hε K₀ r : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    (hstab : PolyStabilityAssumption μ ν c hc hε U f K₀ r)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    (hU_ae : ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)),
      Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∈ U)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) *
          √((Hε + Real.log (1 / δ)) / (n : ℝ))} := by
  have hmain := poly_rate_bound μ ν hc hε hcomp hstab hn fhat ghat hemp hU_ae hδ hδ1 hsmall
  rcases hcomp with ⟨hA₀, hE₀, _, hap, hHε, _, _, _, _, _, _, _⟩
  rcases hstab with ⟨hK₀, _, _⟩
  have hrhs := poly_rate_rhs_simplify (r := r) (n := n) hA₀ hE₀.le hK₀ hap hHε hε hε1 hδ hδ1.le
  exact hmain.trans (measureReal_mono fun q hq ↦ le_trans hq hrhs)

private lemma poly_rate_rhs_exponent {A₀ E₀ p a Hε K₀ r C_H h ε δ : ℝ} {n : ℕ}
    (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀) (hK₀ : 0 ≤ K₀) (hap : a ≤ p) (hHε : 1 ≤ Hε)
    (hh : 0 ≤ h) (hH_le : Hε ≤ C_H * ε ^ (-h))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (polyRateConst * K₀ / √(n : ℝ)) *
        (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ))) ≤
      2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p - h / 2) *
        √((C_H + Real.log (1 / δ)) / (n : ℝ)) := by
  have hbase := poly_rate_rhs_simplify (r := r) (n := n) hA₀ hE₀ hK₀ hap hHε hε hε1 hδ hδ1
  have h1_le_pow : 1 ≤ ε ^ (-h) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (neg_nonpos.mpr hh)
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hsum_le : (Hε + Real.log (1 / δ)) / (n : ℝ) ≤
      ε ^ (-h) * ((C_H + Real.log (1 / δ)) / (n : ℝ)) := by
    have hnum : Hε + Real.log (1 / δ) ≤ ε ^ (-h) * (C_H + Real.log (1 / δ)) := by
      have hlog_pow : Real.log (1 / δ) ≤ ε ^ (-h) * Real.log (1 / δ) :=
        le_mul_of_one_le_left hlog_nn h1_le_pow
      nlinarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
  have hsqrt_le : √((Hε + Real.log (1 / δ)) / (n : ℝ)) ≤
      ε ^ (-(h / 2)) * √((C_H + Real.log (1 / δ)) / (n : ℝ)) := by
    have hsqrt_pow : √(ε ^ (-h)) = ε ^ (-(h / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
      congr 1
      ring
    calc √((Hε + Real.log (1 / δ)) / (n : ℝ))
        ≤ √(ε ^ (-h) * ((C_H + Real.log (1 / δ)) / (n : ℝ))) := Real.sqrt_le_sqrt hsum_le
      _ = √(ε ^ (-h)) * √((C_H + Real.log (1 / δ)) / (n : ℝ)) :=
          Real.sqrt_mul (Real.rpow_pos_of_pos hε (-h)).le _
      _ = ε ^ (-(h / 2)) * √((C_H + Real.log (1 / δ)) / (n : ℝ)) := by rw [hsqrt_pow]
  have hpow_comb : ε ^ (1 - r - p) * ε ^ (-(h / 2)) = ε ^ (1 - r - p - h / 2) := by
    rw [← Real.rpow_add hε, ← sub_eq_add_neg]
  have hpref_nn : 0 ≤ 2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) := by
    rw [polyRateConst_eq_num]
    positivity
  calc (polyRateConst * K₀ / √(n : ℝ)) *
        (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))
      ≤ 2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) *
          √((Hε + Real.log (1 / δ)) / (n : ℝ)) := hbase
    _ ≤ 2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p) *
          (ε ^ (-(h / 2)) * √((C_H + Real.log (1 / δ)) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hpref_nn
    _ = 2 * polyRateConst * K₀ * (A₀ + E₀) * (ε ^ (1 - r - p) * ε ^ (-(h / 2))) *
          √((C_H + Real.log (1 / δ)) / (n : ℝ)) := by ring
    _ = 2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p - h / 2) *
          √((C_H + Real.log (1 / δ)) / (n : ℝ)) := by rw [hpow_comb]

/-- High-probability polynomial rate with consolidated exponent `ε ^ (1 - r - p - h / 2)` when
`0 < ε ≤ 1` and `Hε ≤ C_H * ε ^ (-h)` (`0 ≤ h`). -/
theorem poly_rate_summary_exponent {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)}
    {A₀ E₀ p a Hε K₀ r C_H h : ℝ}
    (hcomp : PolyComplexityAssumption μ ν c hc hε U A₀ E₀ p a Hε)
    (hstab : PolyStabilityAssumption μ ν c hc hε U f K₀ r)
    (hh : 0 ≤ h) (hH_le : Hε ≤ C_H * ε ^ (-h))
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    (hU_ae : ∀ᵐ q ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)),
      Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∈ U)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        2 * polyRateConst * K₀ * (A₀ + E₀) * ε ^ (1 - r - p - h / 2) *
          √((C_H + Real.log (1 / δ)) / (n : ℝ))} := by
  have hmain := poly_rate_bound μ ν hc hε hcomp hstab hn fhat ghat hemp hU_ae hδ hδ1 hsmall
  rcases hcomp with ⟨hA₀, hE₀, _, hap, hHε, _, _, _, _, _, _, _⟩
  rcases hstab with ⟨hK₀, _, _⟩
  have hrhs := poly_rate_rhs_exponent (r := r) (n := n) hA₀ hE₀.le hK₀ hap hHε hh hH_le
    hε hε1 hδ hδ1.le
  exact hmain.trans (measureReal_mono fun q hq ↦ le_trans hq hrhs)

end PolynomialMainTheorem

/-! ### 4. Sufficient Conditions for Polynomial Stability and Localized Rate -/

section StabilityCriteria

/-- Quotient contraction of `quotSinkhornMap` on `U` with gap `lam₀ * ε ^ r` implies
`PolyStabilityAssumption` with stability constant `K₀ = lam₀⁻¹`. -/
theorem polyStabilityAssumption_of_contraction {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {U : Set (PotentialQuotient X)} {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (hfg : IsSchrodingerPair c ε μ ν f g)
    (hfU : Submodule.Quotient.mk (p := constSubmodule X) f ∈ U)
    {lam₀ r : ℝ} (hlam₀ : 0 < lam₀) (hr : 0 ≤ r)
    (hcontr : ∀ q₁ ∈ U, ∀ q₂ ∈ U,
      dist (quotSinkhornMap c hc hε μ ν q₁) (quotSinkhornMap c hc hε μ ν q₂) ≤
        (1 - lam₀ * ε ^ r) * dist q₁ q₂) :
    PolyStabilityAssumption μ ν c hc hε U f lam₀⁻¹ r := by
  refine ⟨inv_nonneg.mpr hlam₀.le, hr, fun q hq ↦ ?_⟩
  set qf := Submodule.Quotient.mk (p := constSubmodule X) f
  have hfix : quotSinkhornMap c hc hε μ ν qf = qf :=
    (quotSinkhornMap_fixed_of_isSchrodingerPair c hc hε μ ν hfg).1
  have htri : dist q qf ≤ dist q (quotSinkhornMap c hc hε μ ν q) +
      (1 - lam₀ * ε ^ r) * dist q qf := by
    calc dist q qf
        ≤ dist q (quotSinkhornMap c hc hε μ ν q) +
            dist (quotSinkhornMap c hc hε μ ν q) qf :=
          dist_triangle q (quotSinkhornMap c hc hε μ ν q) qf
      _ = dist q (quotSinkhornMap c hc hε μ ν q) +
            dist (quotSinkhornMap c hc hε μ ν q) (quotSinkhornMap c hc hε μ ν qf) := by
          rw [hfix]
      _ ≤ dist q (quotSinkhornMap c hc hε μ ν q) + (1 - lam₀ * ε ^ r) * dist q qf :=
          add_le_add le_rfl (hcontr q hq qf hfU)
  have hgap : lam₀ * ε ^ r * dist q qf ≤ dist q (quotSinkhornMap c hc hε μ ν q) := by linarith
  have hmul : lam₀⁻¹ * ε ^ (-r) * (lam₀ * ε ^ r * dist q qf) ≤
      lam₀⁻¹ * ε ^ (-r) * dist q (quotSinkhornMap c hc hε μ ν q) :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  have hcancel : lam₀⁻¹ * ε ^ (-r) * (lam₀ * ε ^ r * dist q qf) = dist q qf := by
    have hp : ε ^ (-r) * ε ^ r = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    calc lam₀⁻¹ * ε ^ (-r) * (lam₀ * ε ^ r * dist q qf)
        = (lam₀⁻¹ * lam₀) * (ε ^ (-r) * ε ^ r) * dist q qf := by ring
      _ = 1 * 1 * dist q qf := by rw [inv_mul_cancel₀ hlam₀.ne', hp]
      _ = dist q qf := by ring
  rwa [hcancel] at hmul

/-- Fréchet differentiability, invertible linearization bound, and quadratic remainder hypotheses
for `quotResidualMap` at `[f] ∈ PotentialQuotient X`. -/
def LocalInverseAssumptions {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (f : C(X, ℝ)) (L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X)
    (K₀ M₀ ρ₀ r s : ℝ) : Prop :=
  0 < K₀ ∧ 0 < M₀ ∧ 0 ≤ ρ₀ ∧ 0 ≤ r ∧ 0 ≤ s ∧
    HasFDerivAt (quotResidualMap c hc hε μ ν)
      (L : PotentialQuotient X →L[ℝ] PotentialQuotient X)
      (Submodule.Quotient.mk (p := constSubmodule X) f) ∧
    ‖(L.symm : PotentialQuotient X →L[ℝ] PotentialQuotient X)‖ ≤ K₀ * ε ^ (-r) ∧
    ∀ h : PotentialQuotient X, ‖h‖ ≤ ρ₀ →
      ‖quotResidualMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f + h) -
        L h‖ ≤ M₀ * ε ^ (-s) * ‖h‖ ^ 2

/-- Definitional expansion of `LocalInverseAssumptions`. -/
theorem localInverseAssumptions_def {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (f : C(X, ℝ)) (L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X)
    (K₀ M₀ ρ₀ r s : ℝ) :
    LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s =
      (0 < K₀ ∧ 0 < M₀ ∧ 0 ≤ ρ₀ ∧ 0 ≤ r ∧ 0 ≤ s ∧
        HasFDerivAt (quotResidualMap c hc hε μ ν)
          (L : PotentialQuotient X →L[ℝ] PotentialQuotient X)
          (Submodule.Quotient.mk (p := constSubmodule X) f) ∧
        ‖(L.symm : PotentialQuotient X →L[ℝ] PotentialQuotient X)‖ ≤ K₀ * ε ^ (-r) ∧
        ∀ h : PotentialQuotient X, ‖h‖ ≤ ρ₀ →
          ‖quotResidualMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f + h) -
            L h‖ ≤ M₀ * ε ^ (-s) * ‖h‖ ^ 2) := by
  rfl

@[simp]
theorem localInverseAssumptions_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ} {hε : 0 < ε}
    {f : C(X, ℝ)} {L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X}
    {K₀ M₀ ρ₀ r s : ℝ} :
    LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s ↔
      0 < K₀ ∧ 0 < M₀ ∧ 0 ≤ ρ₀ ∧ 0 ≤ r ∧ 0 ≤ s ∧
        HasFDerivAt (quotResidualMap c hc hε μ ν)
          (L : PotentialQuotient X →L[ℝ] PotentialQuotient X)
          (Submodule.Quotient.mk (p := constSubmodule X) f) ∧
        ‖(L.symm : PotentialQuotient X →L[ℝ] PotentialQuotient X)‖ ≤ K₀ * ε ^ (-r) ∧
        ∀ h : PotentialQuotient X, ‖h‖ ≤ ρ₀ →
          ‖quotResidualMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f + h) -
            L h‖ ≤ M₀ * ε ^ (-s) * ‖h‖ ^ 2 := by
  rfl

/-- Local residual stability bound around `[f]` on the ball of radius
`min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))` under `LocalInverseAssumptions`. -/
theorem local_inverse_stability {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X}
    {K₀ M₀ ρ₀ r s : ℝ}
    (hinv : LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s) :
    ∀ h : PotentialQuotient X, ‖h‖ ≤ min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀)) →
      dist (Submodule.Quotient.mk (p := constSubmodule X) f + h)
        (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
      2 * K₀ * ε ^ (-r) *
        dist (Submodule.Quotient.mk (p := constSubmodule X) f + h)
          (quotSinkhornMap c hc hε μ ν (Submodule.Quotient.mk (p := constSubmodule X) f + h)) := by
  rcases hinv with ⟨hK₀, hM₀, _, _, _, _, hop, hrem⟩
  set qf := Submodule.Quotient.mk (p := constSubmodule X) f
  intro h hh
  have hh_ρ : ‖h‖ ≤ ρ₀ := hh.trans (min_le_left _ _)
  have hh_rad : ‖h‖ ≤ ε ^ (r + s) / (2 * K₀ * M₀) := hh.trans (min_le_right _ _)
  have h_op_le : ‖h‖ ≤ K₀ * ε ^ (-r) * ‖L h‖ := by
    calc ‖h‖
        = ‖(L.symm : PotentialQuotient X →L[ℝ] PotentialQuotient X) (L h)‖ := by simp
      _ ≤ ‖(L.symm : PotentialQuotient X →L[ℝ] PotentialQuotient X)‖ * ‖L h‖ :=
          ContinuousLinearMap.le_opNorm _ (L h)
      _ ≤ K₀ * ε ^ (-r) * ‖L h‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
  have hL_lb : K₀⁻¹ * ε ^ r * ‖h‖ ≤ ‖L h‖ := by
    have hmul : K₀⁻¹ * ε ^ r * ‖h‖ ≤ K₀⁻¹ * ε ^ r * (K₀ * ε ^ (-r) * ‖L h‖) :=
      mul_le_mul_of_nonneg_left h_op_le (by positivity)
    have hrpow : ε ^ r * ε ^ (-r) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    have hrhs : K₀⁻¹ * ε ^ r * (K₀ * ε ^ (-r) * ‖L h‖) = ‖L h‖ := by
      calc K₀⁻¹ * ε ^ r * (K₀ * ε ^ (-r) * ‖L h‖)
          = (K₀⁻¹ * K₀) * (ε ^ r * ε ^ (-r)) * ‖L h‖ := by ring
        _ = 1 * 1 * ‖L h‖ := by rw [inv_mul_cancel₀ hK₀.ne', hrpow]
        _ = ‖L h‖ := by ring
    rwa [hrhs] at hmul
  have hquad_ub : M₀ * ε ^ (-s) * ‖h‖ ^ 2 ≤ (2 * K₀)⁻¹ * ε ^ r * ‖h‖ := by
    have h1 : M₀ * ε ^ (-s) * ‖h‖ ≤ (2 * K₀)⁻¹ * ε ^ r := by
      have hm : M₀ * ε ^ (-s) * ‖h‖ ≤ M₀ * ε ^ (-s) * (ε ^ (r + s) / (2 * K₀ * M₀)) :=
        mul_le_mul_of_nonneg_left hh_rad (by positivity)
      have hrpow : ε ^ (-s) * ε ^ (r + s) = ε ^ r := by
        rw [← Real.rpow_add hε]
        congr 1
        ring
      have hsimp : M₀ * ε ^ (-s) * (ε ^ (r + s) / (2 * K₀ * M₀)) = (2 * K₀)⁻¹ * ε ^ r := by
        calc M₀ * ε ^ (-s) * (ε ^ (r + s) / (2 * K₀ * M₀))
            = (M₀ / M₀) * (2 * K₀)⁻¹ * (ε ^ (-s) * ε ^ (r + s)) := by ring
          _ = 1 * (2 * K₀)⁻¹ * ε ^ r := by rw [div_self hM₀.ne', hrpow]
          _ = (2 * K₀)⁻¹ * ε ^ r := by ring
      rwa [hsimp] at hm
    calc M₀ * ε ^ (-s) * ‖h‖ ^ 2
        = (M₀ * ε ^ (-s) * ‖h‖) * ‖h‖ := by ring
      _ ≤ (2 * K₀)⁻¹ * ε ^ r * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  have hG_lb : (2 * K₀)⁻¹ * ε ^ r * ‖h‖ ≤ ‖quotResidualMap c hc hε μ ν (qf + h)‖ := by
    have htri : ‖L h‖ ≤ ‖quotResidualMap c hc hε μ ν (qf + h)‖ +
        ‖quotResidualMap c hc hε μ ν (qf + h) - L h‖ := by
      have heq : L h = quotResidualMap c hc hε μ ν (qf + h) -
          (quotResidualMap c hc hε μ ν (qf + h) - L h) := by abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have hrem_h := hrem h hh_ρ
    have hhalf : K₀⁻¹ * ε ^ r * ‖h‖ - (2 * K₀)⁻¹ * ε ^ r * ‖h‖ = (2 * K₀)⁻¹ * ε ^ r * ‖h‖ := by
      field_simp [hK₀.ne']
      ring
    linarith
  have hh_le : ‖h‖ ≤ 2 * K₀ * ε ^ (-r) * ‖quotResidualMap c hc hε μ ν (qf + h)‖ := by
    have hmul : 2 * K₀ * ε ^ (-r) * ((2 * K₀)⁻¹ * ε ^ r * ‖h‖) ≤
        2 * K₀ * ε ^ (-r) * ‖quotResidualMap c hc hε μ ν (qf + h)‖ :=
      mul_le_mul_of_nonneg_left hG_lb (by positivity)
    have hrpow : ε ^ (-r) * ε ^ r = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    have hlhs : 2 * K₀ * ε ^ (-r) * ((2 * K₀)⁻¹ * ε ^ r * ‖h‖) = ‖h‖ := by
      calc 2 * K₀ * ε ^ (-r) * ((2 * K₀)⁻¹ * ε ^ r * ‖h‖)
          = ((2 * K₀) * (2 * K₀)⁻¹) * (ε ^ (-r) * ε ^ r) * ‖h‖ := by ring
        _ = 1 * 1 * ‖h‖ := by rw [mul_inv_cancel₀ (by positivity), hrpow]
        _ = ‖h‖ := by ring
    rwa [hlhs] at hmul
  have hdist_lhs : dist (qf + h) qf = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  rw [hdist_lhs, ← norm_quotResidualMap]
  exact hh_le

/-- `LocalInverseAssumptions` imply `PolyStabilityAssumption` with constant `2 * K₀` on the
localized ball `{q | dist q [f] ≤ min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}`. -/
theorem polyStabilityAssumption_of_localInverse {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X}
    {K₀ M₀ ρ₀ r s : ℝ}
    (hinv : LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s) :
    PolyStabilityAssumption μ ν c hc hε
      {q : PotentialQuotient X |
        dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
          min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}
      f (2 * K₀) r := by
  have hK₀ : 0 < K₀ := hinv.1
  have hr : 0 ≤ r := hinv.2.2.2.1
  refine ⟨by positivity, hr, fun q hq ↦ ?_⟩
  set qf := Submodule.Quotient.mk (p := constSubmodule X) f
  have hnorm : ‖q - qf‖ ≤ min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀)) := by
    rwa [← dist_eq_norm]
  have hloc := local_inverse_stability μ ν hc hε hinv (q - qf) hnorm
  simpa only [qf, add_sub_cancel] using hloc

/-- Localized polynomial convergence rate under `LocalInverseAssumptions` and
`PolyComplexityAssumption` when the empirical potential falls outside the localization ball with
probability at most `δ_loc`. -/
theorem local_poly_rate_bound {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X}
    {A₀ E₀ p a Hε K₀ M₀ ρ₀ r s : ℝ}
    (hinv : LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s)
    (hcomp : PolyComplexityAssumption μ ν c hc hε
      {q : PotentialQuotient X |
        dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
          min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}
      A₀ E₀ p a Hε)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ δ_loc : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hloc : ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∉
          {w : PotentialQuotient X |
            dist w (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
              min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}} ≤ δ_loc)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ - δ_loc ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        (polyRateConst * (2 * K₀) / √(n : ℝ)) *
          (A₀ * ε ^ (1 - r - p) * √Hε + E₀ * ε ^ (1 - r - a) * √(Real.log (4 / δ)))} :=
  poly_rate_core μ ν hc hε hcomp (polyStabilityAssumption_of_localInverse μ ν hc hε hinv)
    hn fhat ghat hemp hδ hδ1 hloc hsmall

/-- Simplified localized polynomial rate bound when `0 < ε ≤ 1`, scaling `K₀` by a factor of `2`
and holding with probability at least `1 - δ - δ_loc`. -/
theorem local_poly_rate_summary {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {f : C(X, ℝ)} {L : PotentialQuotient X ≃L[ℝ] PotentialQuotient X}
    {A₀ E₀ p a Hε K₀ M₀ ρ₀ r s : ℝ}
    (hinv : LocalInverseAssumptions μ ν c hc hε f L K₀ M₀ ρ₀ r s)
    (hcomp : PolyComplexityAssumption μ ν c hc hε
      {q : PotentialQuotient X |
        dist q (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
          min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}
      A₀ E₀ p a Hε)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ (x : Fin n → X) (y : Fin n → Y),
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ δ_loc : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hloc : ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2) ∉
          {w : PotentialQuotient X |
            dist w (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
              min ρ₀ (ε ^ (r + s) / (2 * K₀ * M₀))}} ≤ δ_loc)
    (hsmall :
      polyRateConst * (A₀ * ε ^ (-p) * √Hε + E₀ * ε ^ (-a) * √(Real.log (4 / δ))) *
        (√(n : ℝ))⁻¹ ≤ 1 / 2) :
    1 - δ - δ_loc ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {q : (Fin n → X) × (Fin n → Y) |
        dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat q.1 q.2))
          (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
        2 * polyRateConst * (2 * K₀) * (A₀ + E₀) * ε ^ (1 - r - p) *
          √((Hε + Real.log (1 / δ)) / (n : ℝ))} := by
  have hmain :=
    local_poly_rate_bound μ ν hc hε hinv hcomp hn fhat ghat hemp hδ hδ1 hloc hsmall
  rcases hcomp with ⟨hA₀, hE₀, _, hap, hHε, _, _, _, _, _, _, _⟩
  have h2K₀ : 0 ≤ 2 * K₀ := by linarith [hinv.1]
  have hrhs := poly_rate_rhs_simplify (r := r) (n := n) hA₀ hE₀.le h2K₀ hap hHε hε hε1 hδ hδ1.le
  exact hmain.trans (measureReal_mono fun q hq ↦ le_trans hq hrhs)

end StabilityCriteria

/-! ### 5. Laplace-Type Polynomial Gibbs Kernel Envelopes -/

section LaplaceEnvelope

/-- Closed-ball polynomial Gibbs kernel envelope bound under polynomial lower closed-ball mass
on `(0, t₀)` and local `q`-Hölder growth of `Ψ` around a maximizer `z₀ ∈ ρ.support`. -/
theorem laplace_gibbs_envelope_closedBall {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    {d b₀ t₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀) (ht₀ : 0 < t₀)
    (hmass : ∀ z ∈ ρ.support, ∀ t ∈ Set.Ioo 0 t₀, b₀ * t ^ d ≤ ρ.real (Metric.closedBall z t))
    (Ψ : C(Z, ℝ)) {z₀ : Z} (hz₀ : z₀ ∈ ρ.support) (hmax : ∀ z : Z, Ψ z ≤ Ψ z₀)
    {L q ε : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hholder : ∀ z : Z, dist z z₀ ≤ t₀ → Ψ z₀ - Ψ z ≤ L * dist z z₀ ^ q)
    (hε : 0 < ε) (hε_le : ε ≤ L * t₀ ^ q) :
    ∀ z : Z, Real.exp (Ψ z / ε) / ∫ w, Real.exp (Ψ w / ε) ∂ρ ≤
      (Real.exp 1 * L ^ (d / q) / b₀) * ε ^ (-(d / q)) := by
  set tε : ℝ := (ε / L) ^ (1 / q)
  have hεL_pos : 0 < ε / L := div_pos hε hL
  have htε_pos : 0 < tε := Real.rpow_pos_of_pos hεL_pos (1 / q)
  have htε_q : L * tε ^ q = ε := by
    dsimp [tε]
    rw [← Real.rpow_mul hεL_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one,
      mul_div_cancel₀ _ hL.ne']
  have htε_le : tε ≤ t₀ := by
    have hdiv_le : ε / L ≤ t₀ ^ q := (div_le_iff₀' hL).mpr hε_le
    calc tε
        ≤ (t₀ ^ q) ^ (1 / q) := Real.rpow_le_rpow hεL_pos.le hdiv_le (by positivity)
      _ = t₀ := by rw [← Real.rpow_mul ht₀.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hmass_tε : b₀ * tε ^ d ≤ ρ.real (Metric.closedBall z₀ tε) := by
    rcases htε_le.lt_or_eq with ht_lt | rfl
    · exact hmass z₀ hz₀ tε ⟨htε_pos, ht_lt⟩
    · let rSeq : ℕ → ℝ := fun k ↦ tε * (1 - ((k : ℝ) + 2)⁻¹)
      have hr_mem : ∀ k : ℕ, rSeq k ∈ Set.Ioo 0 tε := fun k ↦ by
        have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk2
        refine ⟨mul_pos htε_pos (by linarith), ?_⟩
        nlinarith
      have hr_le : ∀ k : ℕ, b₀ * rSeq k ^ d ≤ ρ.real (Metric.closedBall z₀ tε) := fun k ↦
        (hmass z₀ hz₀ (rSeq k) (hr_mem k)).trans
          (measureReal_mono (Metric.closedBall_subset_closedBall (hr_mem k).2.le))
      have htend_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_r : Tendsto rSeq atTop (𝓝 tε) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub htend_inv
        simpa [rSeq] using h1.const_mul tε
      have htend_lhs : Tendsto (fun k : ℕ ↦ b₀ * rSeq k ^ d) atTop (𝓝 (b₀ * tε ^ d)) :=
        (htend_r.rpow_const (Or.inr hd.le)).const_mul b₀
      exact le_of_tendsto_of_tendsto' htend_lhs tendsto_const_nhds hr_le
  have hint : Integrable (fun w ↦ Real.exp (Ψ w / ε)) ρ := by
    refine Integrable.of_bound ((Real.continuous_exp.comp
      (Ψ.continuous.div_const ε)).aestronglyMeasurable)
      (Real.exp (‖Ψ‖ / ε)) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      ((le_abs_self (Ψ w)).trans (Real.norm_eq_abs (Ψ w) ▸ ContinuousMap.norm_coe_le_norm Ψ w))
      hε.le
  let S : Set Z := Metric.closedBall z₀ tε
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hpt_lb : ∀ w ∈ S, Real.exp (Ψ z₀ / ε - 1) ≤ Real.exp (Ψ w / ε) := fun w hw ↦ by
    have hw_dist : dist w z₀ ≤ tε := Metric.mem_closedBall.mp hw
    have hdiff : Ψ z₀ - Ψ w ≤ ε := by
      calc Ψ z₀ - Ψ w
          ≤ L * dist w z₀ ^ q := hholder w (hw_dist.trans htε_le)
        _ ≤ L * tε ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hw_dist hq.le) hL.le
        _ = ε := htε_q
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (Ψ z₀ - ε) / ε ≤ Ψ w / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    rwa [sub_div, div_self hε.ne'] at hdiv
  have hint_lb : Real.exp (Ψ z₀ / ε - 1) * (b₀ * tε ^ d) ≤ ∫ w, Real.exp (Ψ w / ε) ∂ρ := by
    have hset : ∫ _ in S, Real.exp (Ψ z₀ / ε - 1) ∂ρ ≤ ∫ w in S, Real.exp (Ψ w / ε) ∂ρ :=
      setIntegral_mono_on (integrable_const _) hint.integrableOn hS_meas hpt_lb
    rw [setIntegral_const, smul_eq_mul, mul_comm (ρ.real S)] at hset
    have hsub_int : ∫ w in S, Real.exp (Ψ w / ε) ∂ρ ≤ ∫ w, Real.exp (Ψ w / ε) ∂ρ :=
      setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    calc Real.exp (Ψ z₀ / ε - 1) * (b₀ * tε ^ d)
        ≤ Real.exp (Ψ z₀ / ε - 1) * ρ.real S :=
          mul_le_mul_of_nonneg_left hmass_tε (Real.exp_pos _).le
      _ ≤ ∫ w in S, Real.exp (Ψ w / ε) ∂ρ := hset
      _ ≤ ∫ w, Real.exp (Ψ w / ε) ∂ρ := hsub_int
  have htε_d : tε ^ d = ε ^ (d / q) / L ^ (d / q) := by
    dsimp [tε]
    rw [← Real.rpow_mul hεL_pos.le, one_div_mul_eq_div, Real.div_rpow hε.le hL.le]
  intro z
  have hnum_le : Real.exp (Ψ z / ε) ≤ Real.exp (Ψ z₀ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hmax z) hε.le)
  have hlb_pos : 0 < Real.exp (Ψ z₀ / ε - 1) * (b₀ * tε ^ d) := by positivity
  calc Real.exp (Ψ z / ε) / ∫ w, Real.exp (Ψ w / ε) ∂ρ
      ≤ Real.exp (Ψ z₀ / ε) / (Real.exp (Ψ z₀ / ε - 1) * (b₀ * tε ^ d)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le hlb_pos hint_lb
    _ = (Real.exp 1 * L ^ (d / q) / b₀) * ε ^ (-(d / q)) := by
        rw [Real.exp_sub, htε_d, Real.rpow_neg hε.le]
        have he0 : Real.exp (Ψ z₀ / ε) ≠ 0 := (Real.exp_pos _).ne'
        have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
        have hL0 : L ^ (d / q) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
        have hε0 : ε ^ (d / q) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
        field_simp [he0, he1, hb₀.ne', hL0, hε0]

/-- Open-ball polynomial Gibbs kernel envelope bound: if open balls of radius `t ∈ (0, t₀)` around
points of `ρ.support` have mass at least `b₀ * t ^ d` and `Ψ` satisfies a local `q`-Hölder bound
around its maximizer `z₀ ∈ ρ.support`, then for `0 < ε ≤ L * t₀ ^ q` the normalized Gibbs density
is bounded uniformly by `(e * L ^ (d / q) / b₀) * ε ^ (-(d / q))`. -/
theorem laplace_gibbs_envelope {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    {d b₀ t₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀) (ht₀ : 0 < t₀)
    (hmass : ∀ z ∈ ρ.support, ∀ t ∈ Set.Ioo 0 t₀, b₀ * t ^ d ≤ ρ.real (Metric.ball z t))
    (Ψ : C(Z, ℝ)) {z₀ : Z} (hz₀ : z₀ ∈ ρ.support) (hmax : ∀ z : Z, Ψ z ≤ Ψ z₀)
    {L q ε : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hholder : ∀ z : Z, dist z z₀ ≤ t₀ → Ψ z₀ - Ψ z ≤ L * dist z z₀ ^ q)
    (hε : 0 < ε) (hε_le : ε ≤ L * t₀ ^ q) :
    ∀ z : Z, Real.exp (Ψ z / ε) / ∫ w, Real.exp (Ψ w / ε) ∂ρ ≤
      (Real.exp 1 * L ^ (d / q) / b₀) * ε ^ (-(d / q)) :=
  laplace_gibbs_envelope_closedBall ρ hd hb₀ ht₀
    (fun z hz t ht ↦ (hmass z hz t ht).trans (measureReal_mono Metric.ball_subset_closedBall))
    Ψ hz₀ hmax hL hq hholder hε hε_le

end LaplaceEnvelope

end Papers.arxiv_2608_29152
