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

public import Papers.arxiv_2608_29152.ExponentialRate

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial-Interaction Model Class and Cross-Centering Reduction

Verifiable weak-interaction model class `M_ε`, cross-centering decomposition into separable
functions and rectangular interaction oscillation, Dudley entropy integral bound under polynomial
covering numbers, and polynomial-in-`1/ε` convergence rates for empirical Sinkhorn potentials,
formalized from Section 5.1 (`subsec:verifiable-class`) and Appendix A of Denis Belomestny,
*Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial
Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».IsPolyInteractionModel`:
  Definition 5.1 (`def:poly-interaction-class`), specifying the `ε`-weak-interaction model class
  `M_ε` with polynomial support covering numbers and separable-plus-weak-interaction cost
  `c = a + b + ε * ℓ`.
- `Papers.«arxiv-2608.29152».rectInteractionOsc`,
  `Papers.«arxiv-2608.29152».crossCenterA`, `Papers.«arxiv-2608.29152».crossCenterB`,
  `Papers.«arxiv-2608.29152».crossCenterResidual`,
  `Papers.«arxiv-2608.29152».abs_crossCenterResidual_le`,
  `Papers.«arxiv-2608.29152».osc_crossCenterResidual_le`:
  Lemma 5.3 (`lem:cross-centering`), bounding the supremum norm and oscillation of the
  cross-centered residual cost by `Δ_□(c)` and `2 Δ_□(c)`.
- `Papers.«arxiv-2608.29152».verifiableComplexityTerm`,
  `Papers.«arxiv-2608.29152».verifiableRateConst`,
  `Papers.«arxiv-2608.29152».entropy_integral_poly_bound`,
  `Papers.«arxiv-2608.29152».verifiable_poly_rate_bound`,
  `Papers.«arxiv-2608.29152».verifiable_poly_gauge_rate_bound`:
  Theorem 5.4 (`thm:verifiable-poly-class`), establishing high-probability `O_P(ε^{1 - 5 γ_osc}
  Λ_{ε,δ} n^{-1/2})` convergence in quotient sup norm and zero-anchored gauge.
- `Papers.«arxiv-2608.29152».boundedInteractionConst`,
  `Papers.«arxiv-2608.29152».bounded_interaction_rate_bound`:
  Corollary 5.5 (`cor:bounded-interaction`), specializing Theorem 5.4 to `γ_osc = q = 0`.
- `Papers.«arxiv-2608.29152».exists_isPolyInteractionModel_twoPoint`:
  non-vacuity witness on a two-point metric space with genuinely nonseparable weak interaction.

## Source correspondence

- Definition 5.1 (`def:poly-interaction-class`): `IsPolyInteractionModel`,
  `isPolyInteractionModel_def`, `isPolyInteractionModel_iff`.
- Lemma 5.3 (`lem:cross-centering`): `rectInteractionOsc`, `crossCenterA`, `crossCenterB`,
  `crossCenterResidual`, `abs_crossCenterResidual_le`, `osc_crossCenterResidual_le`.
- Theorem 5.4 (`thm:verifiable-poly-class`, equation (5.2)): `verifiableComplexityTerm`,
  `verifiableRateConst`, `entropy_integral_poly_bound`, `verifiable_poly_rate_bound`,
  `verifiable_poly_gauge_rate_bound`.
- Corollary 5.5 (`cor:bounded-interaction`): `boundedInteractionConst`,
  `bounded_interaction_rate_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Polynomial-Interaction Model Class (Definition 5.1) -/

section PolyInteractionClass

variable {X Y : Type*}

/-- A model `(X, Y, μ, ν, c)` belongs to the polynomial-interaction class `M_ε` if `μ, ν` are
probability measures, the supports `X, Y` have polynomial covering numbers `(1 + DX / t)^dX` and
`(1 + DY / t)^dY`, and the cost decomposes as `c(x, y) = a(x) + b(y) + ε * ℓ(x, y)` with
`osc ℓ ≤ A₀ + γosc * log(1 / ε)` and coordinatewise Lipschitz constants bounded by
`L₀ * ε ^ (-q)`. -/
def IsPolyInteractionModel [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (c : X × Y → ℝ) (ε A₀ L₀ DX DY γosc q dX dY : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    0 < ε ∧ ε ≤ 1 ∧ 0 ≤ A₀ ∧ 0 ≤ L₀ ∧ 0 ≤ DX ∧ 0 ≤ DY ∧ 0 ≤ γosc ∧ 0 ≤ q ∧ 1 ≤ dX ∧ 1 ≤ dY ∧
    (∀ t : ℝ, 0 < t →
      Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set X) ≤
        ENNReal.ofReal ((1 + DX / t) ^ dX)) ∧
    (∀ t : ℝ, 0 < t →
      Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set Y) ≤
        ENNReal.ofReal ((1 + DY / t) ^ dY)) ∧
    ∃ (a : C(X, ℝ)) (b : C(Y, ℝ)) (ℓ : C(X × Y, ℝ)),
      (∀ x y, c (x, y) = a x + b y + ε * ℓ (x, y)) ∧
      osc ℓ ≤ A₀ + γosc * Real.log (1 / ε) ∧
      IsBivariateLipschitz ℓ (L₀ * ε ^ (-q)) (L₀ * ε ^ (-q))

/-- Definitional expansion of `IsPolyInteractionModel`. -/
theorem isPolyInteractionModel_def [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (c : X × Y → ℝ) (ε A₀ L₀ DX DY γosc q dX dY : ℝ) :
    IsPolyInteractionModel μ ν c ε A₀ L₀ DX DY γosc q dX dY =
      (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        0 < ε ∧ ε ≤ 1 ∧ 0 ≤ A₀ ∧ 0 ≤ L₀ ∧ 0 ≤ DX ∧ 0 ≤ DY ∧ 0 ≤ γosc ∧ 0 ≤ q ∧ 1 ≤ dX ∧ 1 ≤ dY ∧
        (∀ t : ℝ, 0 < t →
          Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set X) ≤
            ENNReal.ofReal ((1 + DX / t) ^ dX)) ∧
        (∀ t : ℝ, 0 < t →
          Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set Y) ≤
            ENNReal.ofReal ((1 + DY / t) ^ dY)) ∧
        ∃ (a : C(X, ℝ)) (b : C(Y, ℝ)) (ℓ : C(X × Y, ℝ)),
          (∀ x y, c (x, y) = a x + b y + ε * ℓ (x, y)) ∧
          osc ℓ ≤ A₀ + γosc * Real.log (1 / ε) ∧
          IsBivariateLipschitz ℓ (L₀ * ε ^ (-q)) (L₀ * ε ^ (-q))) := by
  rfl

/-- Equivalence characterization of `IsPolyInteractionModel`. -/
@[simp]
theorem isPolyInteractionModel_iff [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {c : X × Y → ℝ} {ε A₀ L₀ DX DY γosc q dX dY : ℝ} :
    IsPolyInteractionModel μ ν c ε A₀ L₀ DX DY γosc q dX dY ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        0 < ε ∧ ε ≤ 1 ∧ 0 ≤ A₀ ∧ 0 ≤ L₀ ∧ 0 ≤ DX ∧ 0 ≤ DY ∧ 0 ≤ γosc ∧ 0 ≤ q ∧ 1 ≤ dX ∧ 1 ≤ dY ∧
        (∀ t : ℝ, 0 < t →
          Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set X) ≤
            ENNReal.ofReal ((1 + DX / t) ^ dX)) ∧
        (∀ t : ℝ, 0 < t →
          Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set Y) ≤
            ENNReal.ofReal ((1 + DY / t) ^ dY)) ∧
        ∃ (a : C(X, ℝ)) (b : C(Y, ℝ)) (ℓ : C(X × Y, ℝ)),
          (∀ x y, c (x, y) = a x + b y + ε * ℓ (x, y)) ∧
          osc ℓ ≤ A₀ + γosc * Real.log (1 / ε) ∧
          IsBivariateLipschitz ℓ (L₀ * ε ^ (-q)) (L₀ * ε ^ (-q)) :=
  Iff.rfl

end PolyInteractionClass

/-! ### 2. Rectangular Interaction Oscillation and Cross-Centering (Lemma 5.3) -/

section CrossCentering

variable {X Y : Type*}

/-- Rectangular interaction oscillation
`Δ_□(c) := sup_{x,x' ∈ X, y,y' ∈ Y} |c(x, y) + c(x', y') - c(x, y') - c(x', y)|`. -/
def rectInteractionOsc (c : X × Y → ℝ) : ℝ :=
  sSup (Set.range fun p : (X × X) × (Y × Y) ↦
    |c (p.1.1, p.2.1) + c (p.1.2, p.2.2) - c (p.1.1, p.2.2) - c (p.1.2, p.2.1)|)

/-- Definitional expansion of `rectInteractionOsc`. -/
theorem rectInteractionOsc_def (c : X × Y → ℝ) :
    rectInteractionOsc c =
      sSup (Set.range fun p : (X × X) × (Y × Y) ↦
        |c (p.1.1, p.2.1) + c (p.1.2, p.2.2) - c (p.1.1, p.2.2) - c (p.1.2, p.2.1)|) := by
  rfl

/-- Cross-centering left separable component `a(x) := c(x, y₀)`. -/
def crossCenterA (c : X × Y → ℝ) (y₀ : Y) (x : X) : ℝ :=
  c (x, y₀)

/-- Definitional expansion of `crossCenterA`. -/
theorem crossCenterA_def (c : X × Y → ℝ) (y₀ : Y) (x : X) :
    crossCenterA c y₀ x = c (x, y₀) := by
  rfl

/-- Cross-centering right separable component `b(y) := c(x₀, y) - c(x₀, y₀)`. -/
def crossCenterB (c : X × Y → ℝ) (x₀ : X) (y₀ : Y) (y : Y) : ℝ :=
  c (x₀, y) - c (x₀, y₀)

/-- Definitional expansion of `crossCenterB`. -/
theorem crossCenterB_def (c : X × Y → ℝ) (x₀ : X) (y₀ : Y) (y : Y) :
    crossCenterB c x₀ y₀ y = c (x₀, y) - c (x₀, y₀) := by
  rfl

/-- Cross-centered residual cost `c̄(x, y) := c(x, y) - a(x) - b(y)`. -/
def crossCenterResidual (c : X × Y → ℝ) (x₀ : X) (y₀ : Y) (p : X × Y) : ℝ :=
  c p - crossCenterA c y₀ p.1 - crossCenterB c x₀ y₀ p.2

/-- Definitional expansion of `crossCenterResidual`. -/
theorem crossCenterResidual_def (c : X × Y → ℝ) (x₀ : X) (y₀ : Y) (p : X × Y) :
    crossCenterResidual c x₀ y₀ p = c p - crossCenterA c y₀ p.1 - crossCenterB c x₀ y₀ p.2 := by
  rfl

/-- Algebraic identity `c̄(x, y) = c(x, y) + c(x₀, y₀) - c(x, y₀) - c(x₀, y)`. -/
theorem crossCenterResidual_eq_rect (c : X × Y → ℝ) (x₀ : X) (y₀ : Y) (p : X × Y) :
    crossCenterResidual c x₀ y₀ p = c (p.1, p.2) + c (x₀, y₀) - c (p.1, y₀) - c (x₀, p.2) := by
  rw [crossCenterResidual_def, crossCenterA_def, crossCenterB_def]
  ring

/-- `rectInteractionOsc c` is nonnegative on nonempty spaces. -/
theorem rectInteractionOsc_nonneg [Nonempty X] [Nonempty Y] (c : X × Y → ℝ) :
    0 ≤ rectInteractionOsc c := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  rw [rectInteractionOsc_def]
  exact Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- On compact spaces with continuous cost `c`, the cross-centered residual satisfies
`|c̄(x, y)| ≤ Δ_□(c)` everywhere. -/
theorem abs_crossCenterResidual_le [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {c : X × Y → ℝ} (hc : Continuous c) (x₀ : X) (y₀ : Y) (p : X × Y) :
    |crossCenterResidual c x₀ y₀ p| ≤ rectInteractionOsc c := by
  let φ : (X × X) × (Y × Y) → ℝ := fun q ↦
    |c (q.1.1, q.2.1) + c (q.1.2, q.2.2) - c (q.1.1, q.2.2) - c (q.1.2, q.2.1)|
  have hcont : Continuous φ := by
    have h1 : Continuous fun q : (X × X) × (Y × Y) ↦ c (q.1.1, q.2.1) :=
      hc.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun q : (X × X) × (Y × Y) ↦ c (q.1.2, q.2.2) :=
      hc.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    have h3 : Continuous fun q : (X × X) × (Y × Y) ↦ c (q.1.1, q.2.2) :=
      hc.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    have h4 : Continuous fun q : (X × X) × (Y × Y) ↦ c (q.1.2, q.2.1) :=
      hc.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    exact (((h1.add h2).sub h3).sub h4).abs
  have hbdd : BddAbove (Set.range φ) := (isCompact_range hcont).bddAbove
  rw [crossCenterResidual_eq_rect, rectInteractionOsc_def]
  exact le_csSup hbdd ⟨((p.1, x₀), (p.2, y₀)), rfl⟩

/-- On compact spaces with continuous cost `c`, `osc c̄ ≤ 2 * Δ_□(c)`. -/
theorem osc_crossCenterResidual_le [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {c : X × Y → ℝ} (hc : Continuous c) (x₀ : X) (y₀ : Y) :
    osc (crossCenterResidual c x₀ y₀) ≤ 2 * rectInteractionOsc c := by
  have : Nonempty (X × Y) := ⟨(x₀, y₀)⟩
  refine osc_le_of_sub_le fun p p' ↦ ?_
  have hp := abs_le.mp (abs_crossCenterResidual_le hc x₀ y₀ p)
  have hp' := abs_le.mp (abs_crossCenterResidual_le hc x₀ y₀ p')
  linarith

end CrossCentering

/-! ### 3. Polynomial Entropy Integral Bound and Theorem 5.4 (`thm:verifiable-poly-class`) -/

section VerifiablePolyRate

variable {X Y : Type*}

/-- Geometric complexity term
`Λ_{ε,δ} := 1 + √(d_* {1 + log(1 + 2 D_* L₀ ε^{-q})}) + √(log(4 / δ))`
for the polynomial-interaction model class. -/
def verifiableComplexityTerm (L₀ DX DY q dX dY ε δ : ℝ) : ℝ :=
  let dStar := max dX dY
  let DStar := max DX DY
  1 + √(dStar * (1 + Real.log (1 + 2 * DStar * L₀ * ε ^ (-q)))) + √(Real.log (4 / δ))

/-- Definitional expansion of `verifiableComplexityTerm`. -/
theorem verifiableComplexityTerm_def (L₀ DX DY q dX dY ε δ : ℝ) :
    verifiableComplexityTerm L₀ DX DY q dX dY ε δ =
      1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
        √(Real.log (4 / δ)) := by
  rfl

/-- Universal numerical constant `C_verif = 6 * dudleyConst = 288` for the weak-interaction
convergence rate. -/
def verifiableRateConst : ℝ :=
  6 * dudleyConst

/-- Definitional expansion of `verifiableRateConst`. -/
theorem verifiableRateConst_def : verifiableRateConst = 6 * dudleyConst := by
  rfl

/-- Numerical evaluation `verifiableRateConst = 288`. -/
theorem verifiableRateConst_eq_num : verifiableRateConst = 288 := by
  rw [verifiableRateConst_def, dudleyConst_def]
  norm_num

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma intervalIntegrable_and_integral_one_add_log_div {B : ℝ} (hB : 0 < B) :
    IntervalIntegrable (fun u : ℝ ↦ 1 + Real.log (B / u)) volume 0 B ∧
      ∫ u in (0 : ℝ)..B, (1 + Real.log (B / u)) = 2 * B := by
  let F : ℝ → ℝ := fun u ↦ (2 + Real.log B) * u - u * Real.log u
  have hcont : ContinuousOn F (Set.Icc 0 B) :=
    ((continuous_const.mul continuous_id).sub Real.continuous_mul_log).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) B, HasDerivAt F (1 + Real.log (B / u)) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 + Real.log B) * x) (2 + Real.log B) u := by
      simpa using (hasDerivAt_id u).const_mul (2 + Real.log B)
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log u + 1) u :=
      Real.hasDerivAt_mul_log hu0
    convert h1.sub h2 using 1
    rw [Real.log_div hB.ne' hu0]
    ring
  have hnonneg : ∀ u ∈ Set.Ioo (0 : ℝ) B, 0 ≤ 1 + Real.log (B / u) := by
    intro u hu
    have hge1 : 1 ≤ B / u := (one_le_div hu.1).mpr hu.2.le
    linarith [Real.log_nonneg hge1]
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 + Real.log (B / u)) volume 0 B :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (by simpa [Set.uIcc_of_le hB.le] using hcont)
      (by simpa [min_eq_left hB.le, max_eq_right hB.le] using hderiv)
      (by simpa [min_eq_left hB.le, max_eq_right hB.le] using hnonneg)
  have hval : ∫ u in (0 : ℝ)..B, (1 + Real.log (B / u)) = 2 * B := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le hcont hderiv hint]
    dsimp [F]
    simp only [mul_zero, Real.log_zero, sub_zero]
    ring
  exact ⟨hint, hval⟩

/-- **Polynomial-covering Dudley entropy integral bound**: if `0 < B`, `0 ≤ M`, `1 ≤ d`, and
`N(u, F) ≤ (1 + M / u) ^ d` for all `u > 0`, then `F` satisfies the `MetricEntropyAssumption`
covering/integrability conditions on `[0, B]` and
`absDudleyEntropyIntegral B F ≤ 3 * B * (1 + √(d * (1 + Real.log (1 + M / B))))`. -/
theorem entropy_integral_poly_bound {T : Type*} [PseudoMetricSpace T]
    {F : Set T} {B M d : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hd : 1 ≤ d)
    (hcov : ∀ u : ℝ, 0 < u →
      Metric.coveringNumber (Real.toNNReal u) F ≤ ENNReal.ofReal ((1 + M / u) ^ d)) :
    (∀ u ∈ Set.Ioo 0 B, Metric.coveringNumber (Real.toNNReal u) F ≠ ⊤) ∧
      (∀ t ∈ Set.Icc 0 B,
        IntervalIntegrable
          (fun u ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ))))
          volume t B) ∧
      ProbabilityTheory.absDudleyEntropyIntegral B F ≤
        3 * B * (1 + √(d * (1 + Real.log (1 + M / B)))) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hcov_fin_all : ∀ u : ℝ, 0 < u → Metric.coveringNumber (Real.toNNReal u) F ≠ ⊤ := by
    intro u hu
    have hle := hcov u hu
    intro htop
    simp [htop] at hle
  have hcov_fin : ∀ u ∈ Set.Ioo 0 B, Metric.coveringNumber (Real.toNNReal u) F ≠ ⊤ :=
    fun u hu ↦ hcov_fin_all u hu.1
  let g : ℝ → ℝ :=
    fun u ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ)))
  let A : ℝ := √(d * (1 + Real.log (1 + M / B)))
  let linMaj : ℝ → ℝ := fun u ↦ 1 + A + √d * (1 + Real.log (B / u))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hbase_ge1 : ∀ {u : ℝ}, 0 < u → 1 ≤ 1 + M / u := fun {u} hu ↦ by
    have : 0 ≤ M / u := div_nonneg hM hu.le
    linarith
  have hlog_base_nn : ∀ {u : ℝ}, 0 < u → 0 ≤ Real.log (1 + M / u) := fun hu ↦
    Real.log_nonneg (hbase_ge1 hu)
  have hlog_split : ∀ {u : ℝ}, 0 < u → u ≤ B →
      Real.log (1 + M / u) ≤ Real.log (1 + M / B) + Real.log (B / u) := by
    intro u hu huB
    have hprod_pos : 0 < (1 + M / B) * (B / u) :=
      mul_pos (by linarith [div_nonneg hM hB.le]) (div_pos hB hu)
    have hle_prod : 1 + M / u ≤ (1 + M / B) * (B / u) := by
      have hdiff : (1 + M / B) * (B / u) - (1 + M / u) = B / u - 1 := by
        field_simp [hB.ne', hu.ne']
        ring
      have hge1 : 1 ≤ B / u := (one_le_div hu).mpr huB
      linarith
    calc Real.log (1 + M / u)
        ≤ Real.log ((1 + M / B) * (B / u)) :=
          Real.log_le_log (by linarith [div_nonneg hM hu.le]) hle_prod
      _ = Real.log (1 + M / B) + Real.log (B / u) :=
          Real.log_mul (by linarith [div_nonneg hM hB.le]) (div_pos hB hu).ne'
  have hg_le_lin : ∀ u ∈ Set.Ioc (0 : ℝ) B, g u ≤ linMaj u := by
    intro u hu
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hcov_fin_all u hu.1)
    have htoNat : ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ) = (k : ℝ) := by
      rw [← hk, ENat.toNat_natCast]
    have hk_le : (k : ℝ) ≤ (1 + M / u) ^ d := by
      have h1 : ((k : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + M / u) ^ d) := hk ▸ hcov u hu.1
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by linarith [div_nonneg hM hu.1.le]) d)]
        at h1
      exact h1
    have hlog_k : Real.log (2 * (k : ℝ)) ≤ 1 + d * Real.log (1 + M / u) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.cast_zero, mul_zero, Real.log_zero]
        have h1 : 0 ≤ d * Real.log (1 + M / u) := mul_nonneg hd_pos.le (hlog_base_nn hu.1)
        linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
        have h2k_pos : 0 < 2 * (k : ℝ) := by positivity
        have hrpow_pos : 0 < (1 + M / u) ^ d :=
          Real.rpow_pos_of_pos (by linarith [div_nonneg hM hu.1.le]) d
        calc Real.log (2 * (k : ℝ))
            = Real.log 2 + Real.log (k : ℝ) := Real.log_mul two_ne_zero hk_pos_r.ne'
          _ ≤ 1 + Real.log ((1 + M / u) ^ d) :=
              add_le_add (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
                (Real.log_le_log hk_pos_r hk_le)
          _ = 1 + d * Real.log (1 + M / u) := by
              rw [Real.log_rpow (by linarith [div_nonneg hM hu.1.le])]
    have hlog_expand : 1 + d * Real.log (1 + M / u) ≤
        1 + d * (1 + Real.log (1 + M / B)) + d * Real.log (B / u) := by
      have hsp := hlog_split hu.1 hu.2
      nlinarith
    have hsqrt_split : √(1 + d * (1 + Real.log (1 + M / B)) + d * Real.log (B / u)) ≤
        1 + A + √(d * Real.log (B / u)) := by
      have h1 : 0 ≤ 1 + d * (1 + Real.log (1 + M / B)) := by
        have : 0 ≤ d * (1 + Real.log (1 + M / B)) :=
          mul_nonneg hd_pos.le (by linarith [hlog_base_nn hB])
        linarith
      have h2 : 0 ≤ d * Real.log (B / u) :=
        mul_nonneg hd_pos.le (Real.log_nonneg ((one_le_div hu.1).mpr hu.2))
      have hd_term_nn : 0 ≤ d * (1 + Real.log (1 + M / B)) :=
        mul_nonneg hd_pos.le (by linarith [hlog_base_nn hB])
      have hsub1 := sqrt_add_le_add_sqrt h1 h2
      have hsub2 := sqrt_add_le_add_sqrt zero_le_one hd_term_nn
      rw [Real.sqrt_one] at hsub2
      dsimp [A]
      linarith
    have hsqrt_log : √(d * Real.log (B / u)) ≤ √d * (1 + Real.log (B / u)) := by
      have hl_nn : 0 ≤ Real.log (B / u) := Real.log_nonneg ((one_le_div hu.1).mpr hu.2)
      rw [Real.sqrt_mul hd_pos.le]
      have hsq : √(Real.log (B / u)) ≤ 1 + Real.log (B / u) := by
        have h0 : 0 ≤ (√(Real.log (B / u)) - 1) ^ 2 := sq_nonneg _
        have hsq_eq : √(Real.log (B / u)) ^ 2 = Real.log (B / u) := Real.sq_sqrt hl_nn
        nlinarith [Real.sqrt_nonneg (Real.log (B / u))]
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg d)
    calc g u
        = √(Real.log (2 * (k : ℝ))) := by simp only [g, htoNat]
      _ ≤ √(1 + d * (1 + Real.log (1 + M / B)) + d * Real.log (B / u)) :=
          Real.sqrt_le_sqrt (hlog_k.trans hlog_expand)
      _ ≤ 1 + A + √(d * Real.log (B / u)) := hsqrt_split
      _ ≤ linMaj u := by dsimp [linMaj]; linarith
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 B)) := by
    let g_trunc : ℕ → ℝ → ℝ := fun m u ↦
      √(Real.log
        (2 * ((Metric.coveringNumber (Real.toNNReal (max u (1 / ((m : ℝ) + 1)))) F).toNat : ℝ)))
    have hanti_trunc : ∀ m : ℕ, Antitone (g_trunc m) := by
      intro m u v huv
      have hm_pos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      have hmax_le : max u (1 / ((m : ℝ) + 1)) ≤ max v (1 / ((m : ℝ) + 1)) :=
        max_le_max_right _ huv
      have hcov_anti :
          Metric.coveringNumber (Real.toNNReal (max v (1 / ((m : ℝ) + 1)))) F ≤
            Metric.coveringNumber (Real.toNNReal (max u (1 / ((m : ℝ) + 1)))) F :=
        Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hmax_le)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
        (hcov_fin_all (max u (1 / ((m : ℝ) + 1))) (lt_of_lt_of_le hm_pos (le_max_right _ _)))
      have htoNat :
          (Metric.coveringNumber (Real.toNNReal (max v (1 / ((m : ℝ) + 1)))) F).toNat ≤
            (Metric.coveringNumber (Real.toNNReal (max u (1 / ((m : ℝ) + 1)))) F).toNat := by
        rw [← hk] at hcov_anti ⊢
        exact ENat.toNat_le_of_le_natCast hcov_anti
      dsimp [g_trunc]
      rcases Nat.eq_zero_or_pos
          (Metric.coveringNumber (Real.toNNReal (max v (1 / ((m : ℝ) + 1)))) F).toNat with
        hv0 | hv_pos
      · rw [hv0]
        simp [Real.sqrt_nonneg]
      · exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_left 2 htoNat))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hanti_trunc m).measurable.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu ↦ tendsto_atTop_nhds.mpr fun U hU_mem hU_open ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / u)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_le : 1 / ((m : ℝ) + 1) ≤ u := by
      have hm1 : (1 : ℝ) / u < (m : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      rw [div_lt_iff₀ hu.1] at hm1
      rw [div_le_iff₀ (by positivity)]
      linarith
    have heq : g_trunc m u = g u := by
      simp only [g_trunc, g, max_eq_left hm_le]
    rwa [heq]
  obtain ⟨hint_log, hval_log⟩ := intervalIntegrable_and_integral_one_add_log_div hB
  have hint_linMaj : IntervalIntegrable linMaj volume 0 B := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ 1 + A) volume 0 B := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ ↦ √d * (1 + Real.log (B / u))) volume 0 B :=
      hint_log.const_mul (√d)
    exact h1.add h2
  have hint_g_0B : IntervalIntegrable g volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le] at hint_linMaj ⊢
    refine hint_linMaj.mono' hmeas_g ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hg_le_lin u hu
  have hint_all : ∀ t ∈ Set.Icc 0 B, IntervalIntegrable g volume t B := fun t ht ↦
    hint_g_0B.mono_set (Set.uIcc_subset_uIcc
      (Set.uIcc_of_le hB.le ▸ ht) Set.right_mem_uIcc)
  have hval_linMaj : ∫ u in (0 : ℝ)..B, linMaj u ≤ 3 * B * (1 + A) := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ 1 + A) volume 0 B := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ ↦ √d * (1 + Real.log (B / u))) volume 0 B :=
      hint_log.const_mul (√d)
    dsimp [linMaj]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hval_log, sub_zero, smul_eq_mul]
    have hd_le_A : √d ≤ A := by
      dsimp [A]
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ Real.log (1 + M / B) := hlog_base_nn hB
      nlinarith
    have hB_nn : 0 ≤ B := hB.le
    calc B * (1 + A) + √d * (2 * B)
        = B * (1 + A + 2 * √d) := by ring
      _ ≤ B * (1 + A + 2 * A) := by gcongr
      _ = B * (1 + 3 * A) := by ring
      _ ≤ 3 * B * (1 + A) := by nlinarith
  refine ⟨hcov_fin, hint_all, ?_⟩
  rw [ProbabilityTheory.absDudleyEntropyIntegral_def]
  exact (setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp hint_g_0B)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp hint_linMaj)
    measurableSet_Ioc hg_le_lin).trans
    ((intervalIntegral.integral_of_le hB.le).symm.trans_le hval_linMaj)

/-- For any model in `M_ε`, with probability at least `1 - δ` under `μ^⊗n ⊗ ν^⊗n`,
`d_∞([f̂_{ε,n}], [f_ε]) ≤ C_verif * exp(5 A₀) * ε^{1 - 5 γ_osc} * Λ_{ε,δ} * n^{-1/2}`. -/
theorem verifiable_poly_rate_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {c : X × Y → ℝ} {ε A₀ L₀ DX DY γosc q dX dY : ℝ}
    (hmodel : IsPolyInteractionModel μ ν c ε A₀ L₀ DX DY γosc q dX dY)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ x y,
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {p : (Fin n → X) × (Fin n → Y) |
          dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat p.1 p.2))
              (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
            verifiableRateConst * Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc) *
              verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹} := by
  rcases hmodel with
    ⟨hμ_prob, hν_prob, hε, hε1, hA₀, hL₀, hDX, hDY, hγosc, hq, hdX, hdY,
      hcovX_base, hcovY_base, a, b, ℓ, hc_decomp, hosc_ℓ, hLip_ℓ⟩
  have hμ : IsProbabilityMeasure μ := hμ_prob
  have hν : IsProbabilityMeasure ν := hν_prob
  let cbar : X × Y → ℝ := fun z ↦ ε * ℓ z
  have hcbar : Continuous cbar := continuous_const.mul ℓ.continuous
  have hc_eq : c = fun z : X × Y ↦ cbar z + a z.1 + b z.2 := by
    ext ⟨x, y⟩
    dsimp [cbar]
    linarith [hc_decomp x y]
  let fbar : C(X, ℝ) := f - a
  let gbar : C(Y, ℝ) := g - b
  have hpair_bar : IsSchrodingerPair cbar ε μ ν fbar gbar := by
    have h1 : fbar + a = f := sub_add_cancel f a
    have h2 : gbar + b = g := sub_add_cancel g b
    have hpair' : IsSchrodingerPair (fun z : X × Y ↦ cbar z + a z.1 + b z.2) ε μ ν
        (fbar + a) (gbar + b) := by
      rwa [← hc_eq, h1, h2]
    exact (isSchrodingerPair_add_separable_iff hcbar a b hε μ ν fbar gbar).mp hpair'
  let fbar_hat : (Fin n → X) → (Fin n → Y) → C(X, ℝ) := fun x y ↦ fhat x y - a
  let gbar_hat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ) := fun x y ↦ ghat x y - b
  have hemp_bar : ∀ x y,
      IsSchrodingerPair cbar ε (empiricalMeasure x) (empiricalMeasure y)
        (fbar_hat x y) (gbar_hat x y) := by
    intro x y
    have : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hn x
    have : IsProbabilityMeasure (empiricalMeasure y) := isProbabilityMeasure_empiricalMeasure hn y
    have h1 : fbar_hat x y + a = fhat x y := sub_add_cancel (fhat x y) a
    have h2 : gbar_hat x y + b = ghat x y := sub_add_cancel (ghat x y) b
    have hemp' : IsSchrodingerPair (fun z : X × Y ↦ cbar z + a z.1 + b z.2) ε
        (empiricalMeasure x) (empiricalMeasure y) (fbar_hat x y + a) (gbar_hat x y + b) := by
      rw [← hc_eq, h1, h2]
      exact hemp x y
    exact (isSchrodingerPair_add_separable_iff hcbar a b hε
      (empiricalMeasure x) (empiricalMeasure y) (fbar_hat x y) (gbar_hat x y)).mp hemp'
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by simp : μ Set.univ ≠ 0)
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ν Set.univ ≠ 0)
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have hosc_cbar : osc cbar = ε * osc ℓ :=
    (ProbabilityTheory.osc_const_mul ε ℓ).trans (by rw [abs_of_pos hε])
  have hosc_cbar_div : osc cbar / ε = osc ℓ := by
    rw [hosc_cbar, mul_div_cancel_left₀ _ hε.ne']
  have hexp_k : ∀ {k : ℝ}, 0 ≤ k →
      Real.exp (k * osc ℓ) ≤ Real.exp (k * A₀) * ε ^ (-k * γosc) := by
    intro k hk
    have hlin : k * osc ℓ ≤ k * A₀ + (-k * γosc) * Real.log ε := by
      have hlog1 : Real.log (1 / ε) = -Real.log ε := by
        rw [one_div, Real.log_inv]
      have hmul : k * osc ℓ ≤ k * (A₀ + γosc * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hosc_ℓ hk
      rw [hlog1] at hmul
      linarith
    calc Real.exp (k * osc ℓ)
        ≤ Real.exp (k * A₀ + (-k * γosc) * Real.log ε) := Real.exp_le_exp.mpr hlin
      _ = Real.exp (k * A₀) * Real.exp (Real.log ε * (-k * γosc)) := by
          rw [Real.exp_add]; ring_nf
      _ = Real.exp (k * A₀) * ε ^ (-k * γosc) := by
          rw [Real.rpow_def_of_pos hε]
  set B := expEnvBound cbar ε
  have hB_pos : 0 < B := expEnvBound_pos cbar ε
  have hB_le : B ≤ Real.exp (2 * A₀) * ε ^ (-2 * γosc) := by
    dsimp [B]
    rw [expEnvBound_def, show 2 * osc cbar / ε = 2 * (osc cbar / ε) by ring, hosc_cbar_div]
    simpa [neg_mul] using hexp_k zero_le_two
  have htau_inv_le : (1 - contractionFactor cbar ε ^ 2)⁻¹ ≤ Real.exp A₀ * ε ^ (-γosc) := by
    set u := osc cbar / (2 * ε)
    have hu_nn : 0 ≤ u := div_nonneg (ProbabilityTheory.osc_nonneg cbar) (by positivity)
    have h2u : 2 * u = osc ℓ := by
      dsimp [u]
      rw [← hosc_cbar_div]
      ring
    have hinv_eq : (1 - contractionFactor cbar ε ^ 2)⁻¹ = Real.cosh u ^ 2 :=
      inv_one_sub_contractionFactor_sq_eq_cosh_sq cbar ε
    have hcosh_le : Real.cosh u ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have hexp_neg : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcosh_sq_le : Real.cosh u ^ 2 ≤ Real.exp (2 * u) := by
      calc Real.cosh u ^ 2
          ≤ Real.exp u ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos (Real.cosh_pos u), abs_of_pos (Real.exp_pos u)]
            exact hcosh_le)
        _ = Real.exp (2 * u) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hinv_eq]
    calc Real.cosh u ^ 2
        ≤ Real.exp (2 * u) := hcosh_sq_le
      _ = Real.exp (1 * osc ℓ) := by rw [h2u, one_mul]
      _ ≤ Real.exp (1 * A₀) * ε ^ (-1 * γosc) := hexp_k zero_le_one
      _ = Real.exp A₀ * ε ^ (-γosc) := by simp
  let Lbar : ℝ := L₀ * ε ^ (1 - q)
  have hLbar_nn : 0 ≤ Lbar := mul_nonneg hL₀ (Real.rpow_nonneg hε.le (1 - q))
  have hLbar_eq : Lbar = ε * (L₀ * ε ^ (-q)) := by
    dsimp [Lbar]
    have hpow : ε ^ (1 - q) = ε * ε ^ (-q) := by
      rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
    rw [hpow]
    ring
  have hLip_cbar : IsBivariateLipschitz cbar Lbar Lbar := by
    rw [isBivariateLipschitz_iff] at hLip_ℓ ⊢
    refine ⟨fun y x x' ↦ ?_, fun x y y' ↦ ?_⟩
    · dsimp [cbar]
      rw [← mul_sub, abs_mul, abs_of_pos hε, hLbar_eq]
      calc ε * |ℓ (x, y) - ℓ (x', y)|
          ≤ ε * (L₀ * ε ^ (-q) * dist x x') :=
            mul_le_mul_of_nonneg_left (hLip_ℓ.1 y x x') hε.le
        _ = ε * (L₀ * ε ^ (-q)) * dist x x' := by ring
    · dsimp [cbar]
      rw [← mul_sub, abs_mul, abs_of_pos hε, hLbar_eq]
      calc ε * |ℓ (x, y) - ℓ (x, y')|
          ≤ ε * (L₀ * ε ^ (-q) * dist y y') :=
            mul_le_mul_of_nonneg_left (hLip_ℓ.2 x y y') hε.le
        _ = ε * (L₀ * ε ^ (-q)) * dist y y' := by ring
  let MY : ℝ := 2 * DX * B * L₀ * ε ^ (-q)
  let MX : ℝ := 2 * DY * B * L₀ * ε ^ (-q)
  have hMY_nn : 0 ≤ MY := by positivity
  have hMX_nn : 0 ≤ MX := by positivity
  have hcov_RY : ∀ u : ℝ, 0 < u →
      Metric.coveringNumber (Real.toNNReal u) (normSectionClassY cbar hcbar ε ν gbar) ≤
        ENNReal.ofReal ((1 + MY / u) ^ dX) := by
    intro u hu
    rcases hL₀.eq_or_lt with hL₀_zero | hL₀_pos
    · have hLbar0 : Lbar = 0 := by simp [Lbar, ← hL₀_zero]
      have hLip0 : IsBivariateLipschitz cbar 0 0 := hLbar0 ▸ hLip_cbar
      have his_cov : Metric.IsCover (Real.toNNReal u)
          (normSectionClassY cbar hcbar ε ν gbar)
          {normSectionContinuousY cbar hcbar ε ν gbar x₀} := by
        intro r hr
        rw [mem_normSectionClassY_iff] at hr
        rcases hr with ⟨x, rfl⟩
        refine ⟨normSectionContinuousY cbar hcbar ε ν gbar x₀, Set.mem_singleton _, ?_⟩
        change edist _ _ ≤ _
        rw [edist_dist]
        have hd0 : dist (normSectionContinuousY cbar hcbar ε ν gbar x)
            (normSectionContinuousY cbar hcbar ε ν gbar x₀) ≤ 0 := by
          simpa using dist_normSectionContinuousY_le μ ν hcbar hε hpair_bar hLip0 x x₀
        rw [le_antisymm hd0 dist_nonneg, ENNReal.ofReal_zero]
        exact zero_le
      have hsub_sing : {normSectionContinuousY cbar hcbar ε ν gbar x₀} ⊆
          normSectionClassY cbar hcbar ε ν gbar :=
        Set.singleton_subset_iff.mpr (by rw [mem_normSectionClassY_iff]; exact ⟨x₀, rfl⟩)
      have hcov1 : Metric.coveringNumber (Real.toNNReal u)
          (normSectionClassY cbar hcbar ε ν gbar) ≤ 1 :=
        (his_cov.coveringNumber_le_encard hsub_sing).trans_eq (Set.encard_singleton _)
      have hMY0 : MY = 0 := by simp [MY, ← hL₀_zero]
      calc (Metric.coveringNumber (Real.toNNReal u) (normSectionClassY cbar hcbar ε ν gbar) : ℝ≥0∞)
          ≤ ((1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov1
        _ = ENNReal.ofReal ((1 + MY / u) ^ dX) := by simp [hMY0]
    · have hLbar_pos : 0 < Lbar := mul_pos hL₀_pos (Real.rpow_pos_of_pos hε (1 - q))
      have h1 := coveringNumber_normSectionClassY_le μ ν hcbar hε hpair_bar hLbar_pos hLip_cbar u
      have hrad_pos : 0 < ε * u / (2 * B * Lbar) := by positivity
      have hrad_eq : ε * u / (2 * B * Lbar) = u / (2 * B * L₀ * ε ^ (-q)) := by
        rw [hLbar_eq]
        field_simp [hε.ne', hB_pos.ne', hL₀_pos.ne', (Real.rpow_pos_of_pos hε (-q)).ne']
      have hdiv_eq : DX / (u / (2 * B * L₀ * ε ^ (-q))) = MY / u := by
        dsimp [MY]
        field_simp [hu.ne', hB_pos.ne', hL₀_pos.ne', (Real.rpow_pos_of_pos hε (-q)).ne']
      calc (Metric.coveringNumber (Real.toNNReal u) (normSectionClassY cbar hcbar ε ν gbar) : ℝ≥0∞)
          ≤ Metric.coveringNumber (Real.toNNReal (ε * u / (2 * B * Lbar))) (Set.univ : Set X) :=
            ENat.toENNReal_mono h1
        _ ≤ ENNReal.ofReal ((1 + DX / (ε * u / (2 * B * Lbar))) ^ dX) := hcovX_base _ hrad_pos
        _ = ENNReal.ofReal ((1 + MY / u) ^ dX) := by rw [hrad_eq, hdiv_eq]
  have hcov_RX : ∀ u : ℝ, 0 < u →
      Metric.coveringNumber (Real.toNNReal u) (normSectionClassX cbar hcbar ε μ fbar) ≤
        ENNReal.ofReal ((1 + MX / u) ^ dY) := by
    intro u hu
    rcases hL₀.eq_or_lt with hL₀_zero | hL₀_pos
    · have hLbar0 : Lbar = 0 := by simp [Lbar, ← hL₀_zero]
      have hLip0 : IsBivariateLipschitz cbar 0 0 := hLbar0 ▸ hLip_cbar
      have his_cov : Metric.IsCover (Real.toNNReal u)
          (normSectionClassX cbar hcbar ε μ fbar)
          {normSectionContinuousX cbar hcbar ε μ fbar y₀} := by
        intro s hs
        rw [mem_normSectionClassX_iff] at hs
        rcases hs with ⟨y, rfl⟩
        refine ⟨normSectionContinuousX cbar hcbar ε μ fbar y₀, Set.mem_singleton _, ?_⟩
        change edist _ _ ≤ _
        rw [edist_dist]
        have hd0 : dist (normSectionContinuousX cbar hcbar ε μ fbar y)
            (normSectionContinuousX cbar hcbar ε μ fbar y₀) ≤ 0 := by
          simpa using dist_normSectionContinuousX_le μ ν hcbar hε hpair_bar hLip0 y y₀
        rw [le_antisymm hd0 dist_nonneg, ENNReal.ofReal_zero]
        exact zero_le
      have hsub_sing : {normSectionContinuousX cbar hcbar ε μ fbar y₀} ⊆
          normSectionClassX cbar hcbar ε μ fbar :=
        Set.singleton_subset_iff.mpr (by rw [mem_normSectionClassX_iff]; exact ⟨y₀, rfl⟩)
      have hcov1 : Metric.coveringNumber (Real.toNNReal u)
          (normSectionClassX cbar hcbar ε μ fbar) ≤ 1 :=
        (his_cov.coveringNumber_le_encard hsub_sing).trans_eq (Set.encard_singleton _)
      have hMX0 : MX = 0 := by simp [MX, ← hL₀_zero]
      calc (Metric.coveringNumber (Real.toNNReal u) (normSectionClassX cbar hcbar ε μ fbar) : ℝ≥0∞)
          ≤ ((1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov1
        _ = ENNReal.ofReal ((1 + MX / u) ^ dY) := by simp [hMX0]
    · have hLbar_pos : 0 < Lbar := mul_pos hL₀_pos (Real.rpow_pos_of_pos hε (1 - q))
      have h1 := coveringNumber_normSectionClassX_le μ ν hcbar hε hpair_bar hLbar_pos hLip_cbar u
      have hrad_pos : 0 < ε * u / (2 * B * Lbar) := by positivity
      have hrad_eq : ε * u / (2 * B * Lbar) = u / (2 * B * L₀ * ε ^ (-q)) := by
        rw [hLbar_eq]
        field_simp [hε.ne', hB_pos.ne', hL₀_pos.ne', (Real.rpow_pos_of_pos hε (-q)).ne']
      have hdiv_eq : DY / (u / (2 * B * L₀ * ε ^ (-q))) = MX / u := by
        dsimp [MX]
        field_simp [hu.ne', hB_pos.ne', hL₀_pos.ne', (Real.rpow_pos_of_pos hε (-q)).ne']
      calc (Metric.coveringNumber (Real.toNNReal u) (normSectionClassX cbar hcbar ε μ fbar) : ℝ≥0∞)
          ≤ Metric.coveringNumber (Real.toNNReal (ε * u / (2 * B * Lbar))) (Set.univ : Set Y) :=
            ENat.toENNReal_mono h1
        _ ≤ ENNReal.ofReal ((1 + DY / (ε * u / (2 * B * Lbar))) ^ dY) := hcovY_base _ hrad_pos
        _ = ENNReal.ofReal ((1 + MX / u) ^ dY) := by rw [hrad_eq, hdiv_eq]
  obtain ⟨hfinY, hintY, hentY⟩ := entropy_integral_poly_bound hB_pos hMY_nn hdX hcov_RY
  obtain ⟨hfinX, hintX, hentX⟩ := entropy_integral_poly_bound hB_pos hMX_nn hdY hcov_RX
  have hass : MetricEntropyAssumption μ ν cbar hcbar ε fbar gbar Lbar Lbar :=
    metricEntropyAssumption_iff.mpr
      ⟨hLbar_nn, hLbar_nn, hLip_cbar, hfinY, hintY, hfinX, hintX⟩
  let dStar := max dX dY
  let DStar := max DX DY
  have hMY_div : MY / B = 2 * DX * L₀ * ε ^ (-q) := by
    dsimp [MY]
    field_simp [hB_pos.ne']
  have hMX_div : MX / B = 2 * DY * L₀ * ε ^ (-q) := by
    dsimp [MX]
    field_simp [hB_pos.ne']
  have hΓY_le : ProbabilityTheory.absDudleyEntropyIntegral B
      (normSectionClassY cbar hcbar ε ν gbar) ≤
      3 * B * (1 + √(dStar * (1 + Real.log (1 + 2 * DStar * L₀ * ε ^ (-q))))) := by
    refine hentY.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hMY_div]
    dsimp [dStar, DStar]
    have hlog_nn : 0 ≤ 1 + Real.log (1 + 2 * DX * L₀ * ε ^ (-q)) := by
      have : 0 ≤ Real.log (1 + 2 * DX * L₀ * ε ^ (-q)) :=
        Real.log_nonneg (by linarith [show 0 ≤ 2 * DX * L₀ * ε ^ (-q) by positivity])
      linarith
    gcongr
    · exact le_max_left dX dY
    · exact le_max_left DX DY
  have hΓX_le : ProbabilityTheory.absDudleyEntropyIntegral B
      (normSectionClassX cbar hcbar ε μ fbar) ≤
      3 * B * (1 + √(dStar * (1 + Real.log (1 + 2 * DStar * L₀ * ε ^ (-q))))) := by
    refine hentX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hMX_div]
    dsimp [dStar, DStar]
    have hlog_nn : 0 ≤ 1 + Real.log (1 + 2 * DY * L₀ * ε ^ (-q)) := by
      have : 0 ≤ Real.log (1 + 2 * DY * L₀ * ε ^ (-q)) :=
        Real.log_nonneg (by linarith [show 0 ≤ 2 * DY * L₀ * ε ^ (-q) by positivity])
      linarith
    gcongr
    · exact le_max_right dX dY
    · exact le_max_right DX DY
  have hlog4δ_nn : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hstatY_le : expStatErrorY cbar hcbar ε ν gbar δ n ≤
      (3 * dudleyConst / √(n : ℝ)) * B * verifiableComplexityTerm L₀ DX DY q dX dY ε δ := by
    rw [expStatErrorY_def, verifiableComplexityTerm_def]
    dsimp [B, dStar, DStar] at hΓY_le ⊢
    have hconst_nn : 0 ≤ dudleyConst / √(n : ℝ) := by rw [dudleyConst_def]; positivity
    have hbrack :
        ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound cbar ε)
          (normSectionClassY cbar hcbar ε ν gbar) +
        expEnvBound cbar ε * √(Real.log (4 / δ)) ≤
        3 * expEnvBound cbar ε *
          (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
            √(Real.log (4 / δ))) := by
      have hterm_nn : 0 ≤ expEnvBound cbar ε * √(Real.log (4 / δ)) := by positivity
      linarith
    calc (dudleyConst / √(n : ℝ)) *
          (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound cbar ε)
            (normSectionClassY cbar hcbar ε ν gbar) +
            expEnvBound cbar ε * √(Real.log (4 / δ)))
        ≤ (dudleyConst / √(n : ℝ)) * (3 * expEnvBound cbar ε *
            (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
              √(Real.log (4 / δ)))) :=
          mul_le_mul_of_nonneg_left hbrack hconst_nn
      _ = (3 * dudleyConst / √(n : ℝ)) * expEnvBound cbar ε *
            (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
              √(Real.log (4 / δ))) := by ring
  have hstatX_le : expStatErrorX cbar hcbar ε μ fbar δ n ≤
      (3 * dudleyConst / √(n : ℝ)) * B * verifiableComplexityTerm L₀ DX DY q dX dY ε δ := by
    rw [expStatErrorX_def, verifiableComplexityTerm_def]
    dsimp [B, dStar, DStar] at hΓX_le ⊢
    have hconst_nn : 0 ≤ dudleyConst / √(n : ℝ) := by rw [dudleyConst_def]; positivity
    have hbrack :
        ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound cbar ε)
          (normSectionClassX cbar hcbar ε μ fbar) +
        expEnvBound cbar ε * √(Real.log (4 / δ)) ≤
        3 * expEnvBound cbar ε *
          (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
            √(Real.log (4 / δ))) := by
      have hterm_nn : 0 ≤ expEnvBound cbar ε * √(Real.log (4 / δ)) := by positivity
      linarith
    calc (dudleyConst / √(n : ℝ)) *
          (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound cbar ε)
            (normSectionClassX cbar hcbar ε μ fbar) +
            expEnvBound cbar ε * √(Real.log (4 / δ)))
        ≤ (dudleyConst / √(n : ℝ)) * (3 * expEnvBound cbar ε *
            (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
              √(Real.log (4 / δ)))) :=
          mul_le_mul_of_nonneg_left hbrack hconst_nn
      _ = (3 * dudleyConst / √(n : ℝ)) * expEnvBound cbar ε *
            (1 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀ * ε ^ (-q)))) +
              √(Real.log (4 / δ))) := by ring
  have hLambda_nn : 0 ≤ verifiableComplexityTerm L₀ DX DY q dX dY ε δ := by
    rw [verifiableComplexityTerm_def]
    positivity
  have htau_nn : 0 ≤ contractionFactor cbar ε := contractionFactor_nonneg cbar hε
  have htau_lt : contractionFactor cbar ε < 1 := contractionFactor_lt_one cbar ε
  have h1_sub_pos : 0 < 1 - contractionFactor cbar ε ^ 2 :=
    one_sub_contractionFactor_sq_pos cbar ε
  have hpref_bound :
      ε * B ^ 2 * (1 - contractionFactor cbar ε ^ 2)⁻¹ ≤
        Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc) := by
    have hB2 : B ^ 2 ≤ Real.exp (4 * A₀) * ε ^ (-4 * γosc) := by
      calc B ^ 2
          ≤ (Real.exp (2 * A₀) * ε ^ (-2 * γosc)) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos hB_pos, abs_of_pos (by positivity)]
              exact hB_le)
        _ = (Real.exp (2 * A₀)) ^ 2 * (ε ^ (-2 * γosc)) ^ 2 := mul_pow _ _ 2
        _ = Real.exp (4 * A₀) * ε ^ (-4 * γosc) := by
            rw [sq, ← Real.exp_add, ← Real.rpow_natCast (ε ^ (-2 * γosc)) 2,
              ← Real.rpow_mul hε.le]
            congr 2 <;> ring
    have hexp_prod : Real.exp (4 * A₀) * Real.exp A₀ = Real.exp (5 * A₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow_prod : ε * (ε ^ (-4 * γosc) * ε ^ (-γosc)) = ε ^ (1 - 5 * γosc) := by
      calc ε * (ε ^ (-4 * γosc) * ε ^ (-γosc))
          = ε ^ (1 : ℝ) * ε ^ (-4 * γosc + -γosc) := by
              rw [Real.rpow_one, Real.rpow_add hε]
        _ = ε ^ (1 - 5 * γosc) := by
              rw [← Real.rpow_add hε]
              congr 1
              ring
    calc ε * B ^ 2 * (1 - contractionFactor cbar ε ^ 2)⁻¹
        ≤ ε * (Real.exp (4 * A₀) * ε ^ (-4 * γosc)) * (Real.exp A₀ * ε ^ (-γosc)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB2 hε.le) htau_inv_le
            (inv_nonneg.mpr h1_sub_pos.le) (by positivity)
      _ = (Real.exp (4 * A₀) * Real.exp A₀) * (ε * (ε ^ (-4 * γosc) * ε ^ (-γosc))) := by ring
      _ = Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc) := by rw [hexp_prod, hrpow_prod]
  refine (exp_rate_bound μ ν hcbar hε hpair_bar hass hn fbar_hat gbar_hat hemp_bar hδ hδ1).trans
    (measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _))
  have hdist_eq :
      dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat p.1 p.2))
        (Submodule.Quotient.mk (p := constSubmodule X) f) =
      dist (Submodule.Quotient.mk (p := constSubmodule X) (fbar_hat p.1 p.2))
        (Submodule.Quotient.mk (p := constSubmodule X) fbar) := by
    rw [dist_mkQ_eq_half_osc, dist_mkQ_eq_half_osc]
    congr 2
    ext w
    simp [fbar_hat, fbar]
  change dist (Submodule.Quotient.mk (p := constSubmodule X) (fbar_hat p.1 p.2))
      (Submodule.Quotient.mk (p := constSubmodule X) fbar) ≤ _ at hp
  change dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat p.1 p.2))
      (Submodule.Quotient.mk (p := constSubmodule X) f) ≤ _
  rw [hdist_eq]
  have hstep1 :
      (ε * B / (1 - contractionFactor cbar ε ^ 2)) *
        (contractionFactor cbar ε * expStatErrorX cbar hcbar ε μ fbar δ n +
          expStatErrorY cbar hcbar ε ν gbar δ n) ≤
      (ε * B / (1 - contractionFactor cbar ε ^ 2)) *
        (2 * ((3 * dudleyConst / √(n : ℝ)) * B *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ)) := by
    have hcoef_nn : 0 ≤ ε * B / (1 - contractionFactor cbar ε ^ 2) :=
      div_nonneg (mul_nonneg hε.le hB_pos.le) h1_sub_pos.le
    have hstat_nn : 0 ≤ (3 * dudleyConst / √(n : ℝ)) * B *
        verifiableComplexityTerm L₀ DX DY q dX dY ε δ := by
      rw [dudleyConst_def]; positivity
    have hsum_le :
        contractionFactor cbar ε * expStatErrorX cbar hcbar ε μ fbar δ n +
          expStatErrorY cbar hcbar ε ν gbar δ n ≤
        2 * ((3 * dudleyConst / √(n : ℝ)) * B *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ) := by
      have h1 : contractionFactor cbar ε * expStatErrorX cbar hcbar ε μ fbar δ n ≤
          1 * ((3 * dudleyConst / √(n : ℝ)) * B *
            verifiableComplexityTerm L₀ DX DY q dX dY ε δ) :=
        mul_le_mul htau_lt.le hstatX_le
          (by
            rw [expStatErrorX_def, dudleyConst_def]
            have := ProbabilityTheory.absDudleyEntropyIntegral_nonneg (expEnvBound cbar ε)
              (normSectionClassX cbar hcbar ε μ fbar)
            positivity)
          zero_le_one
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le hcoef_nn
  have hstep2 :
      (ε * B / (1 - contractionFactor cbar ε ^ 2)) *
        (2 * ((3 * dudleyConst / √(n : ℝ)) * B *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ)) =
      verifiableRateConst * (ε * B ^ 2 * (1 - contractionFactor cbar ε ^ 2)⁻¹) *
        verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹ := by
    rw [verifiableRateConst_def, div_eq_mul_inv, div_eq_mul_inv]
    ring
  calc dist (Submodule.Quotient.mk (p := constSubmodule X) (fbar_hat p.1 p.2))
        (Submodule.Quotient.mk (p := constSubmodule X) fbar)
      ≤ (ε * B / (1 - contractionFactor cbar ε ^ 2)) *
          (contractionFactor cbar ε * expStatErrorX cbar hcbar ε μ fbar δ n +
            expStatErrorY cbar hcbar ε ν gbar δ n) := hp
    _ ≤ verifiableRateConst * (ε * B ^ 2 * (1 - contractionFactor cbar ε ^ 2)⁻¹) *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹ :=
        hstep1.trans_eq hstep2
    _ ≤ verifiableRateConst * (Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc)) *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹ := by
        have hv_nn : 0 ≤ verifiableRateConst := by
          rw [verifiableRateConst_def, dudleyConst_def]; norm_num
        have hinv_nn : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpref_bound hv_nn) hLambda_nn) hinv_nn
    _ = verifiableRateConst * Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc) *
          verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹ := by ring

/-- Fixing an anchor point `x₀ : X`, the uniform supremum error of
`anchorAt x₀ (f̂_{ε,n}) - anchorAt x₀ f` is at most twice the quotient-norm bound of
`verifiable_poly_rate_bound` with probability at least `1 - δ`. -/
theorem verifiable_poly_gauge_rate_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {c : X × Y → ℝ} {ε A₀ L₀ DX DY γosc q dX dY : ℝ}
    (hmodel : IsPolyInteractionModel μ ν c ε A₀ L₀ DX DY γosc q dX dY)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ x y,
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    (x₀ : X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {p : (Fin n → X) × (Fin n → Y) |
          ∀ x : X,
            |anchorAt x₀ (fhat p.1 p.2) x - anchorAt x₀ f x| ≤
              2 * (verifiableRateConst * Real.exp (5 * A₀) * ε ^ (1 - 5 * γosc) *
                verifiableComplexityTerm L₀ DX DY q dX dY ε δ * (√(n : ℝ))⁻¹)} := by
  have : Nonempty X := ⟨x₀⟩
  have hμ_prob : IsProbabilityMeasure μ := hmodel.1
  have hν_prob : IsProbabilityMeasure ν := hmodel.2.1
  refine (verifiable_poly_rate_bound hmodel hpair hn fhat ghat hemp hδ hδ1).trans
    (measureReal_mono (fun p hp x ↦ ?_) (measure_ne_top _ _))
  exact (abs_anchorAt_sub_le_two_mul_dist x₀ (fhat p.1 p.2) f x).trans
    (mul_le_mul_of_nonneg_left hp zero_le_two)

end VerifiablePolyRate

/-! ### 4. Bounded-Interaction Corollary (Corollary 5.5) and Non-Vacuity -/

section BoundedInteraction

variable {X Y : Type*}

/-- Parameter-dependent constant
`C_{A₀, L₀, D_*, d_*} := C_verif * exp(5 A₀) * (3 + √(d_* {1 + log(1 + 2 D_* L₀)}))`
governing the bounded weak-interaction regime (`γ_osc = q = 0`). -/
def boundedInteractionConst (A₀ L₀ DX DY dX dY : ℝ) : ℝ :=
  verifiableRateConst * Real.exp (5 * A₀) *
    (3 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀))))

/-- Definitional expansion of `boundedInteractionConst`. -/
theorem boundedInteractionConst_def (A₀ L₀ DX DY dX dY : ℝ) :
    boundedInteractionConst A₀ L₀ DX DY dX dY =
      verifiableRateConst * Real.exp (5 * A₀) *
        (3 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀)))) := by
  rfl

/-- In the bounded weak-interaction regime (`γ_osc = q = 0`), with probability at least `1 - δ`
under `μ^⊗n ⊗ ν^⊗n`,
`d_∞([f̂_{ε,n}], [f_ε]) ≤ C_{A₀, L₀, D_*, d_*} * ε * n^{-1/2} * (1 + √(log(1 / δ)))`. -/
theorem bounded_interaction_rate_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {c : X × Y → ℝ} {ε A₀ L₀ DX DY dX dY : ℝ}
    (hmodel : IsPolyInteractionModel μ ν c ε A₀ L₀ DX DY 0 0 dX dY)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ x y,
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {p : (Fin n → X) × (Fin n → Y) |
          dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat p.1 p.2))
              (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
            boundedInteractionConst A₀ L₀ DX DY dX dY * ε * (√(n : ℝ))⁻¹ *
              (1 + √(Real.log (1 / δ)))} := by
  have hmodel' := hmodel
  obtain ⟨hμ_prob, hν_prob, hε, _, _, hL₀, hDX, hDY, _, _, hdX, hdY, _⟩ := hmodel'
  have hlog4_le : √(Real.log (4 / δ)) ≤ 2 + √(Real.log (1 / δ)) := by
    have hlog_eq : Real.log (4 / δ) = Real.log 4 + Real.log (1 / δ) := by
      have hdiv : 4 / δ = 4 * (1 / δ) := by ring
      rw [hdiv, Real.log_mul four_ne_zero (one_div_pos.mpr hδ).ne']
    have hlog4_bd : Real.log 4 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog1δ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    rw [hlog_eq]
    calc √(Real.log 4 + Real.log (1 / δ))
        ≤ √(4 + Real.log (1 / δ)) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ √4 + √(Real.log (1 / δ)) := sqrt_add_le_add_sqrt zero_le_four hlog1δ_nn
      _ = 2 + √(Real.log (1 / δ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hcomp_le :
      verifiableComplexityTerm L₀ DX DY 0 dX dY ε δ ≤
        (3 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀)))) *
          (1 + √(Real.log (1 / δ))) := by
    rw [verifiableComplexityTerm_def]
    simp only [neg_zero, Real.rpow_zero, mul_one]
    set S := √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀)))
    set L := √(Real.log (1 / δ))
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
    calc 1 + S + √(Real.log (4 / δ))
        ≤ 1 + S + (2 + L) := by linarith
      _ ≤ (3 + S) + S * L + 3 * L := by nlinarith
      _ = (3 + S) * (1 + L) := by ring
  refine (verifiable_poly_rate_bound hmodel hpair hn fhat ghat hemp hδ hδ1).trans
    (measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _))
  have heps_pow : ε ^ (1 - 5 * (0 : ℝ)) = ε := by simp
  rw [heps_pow] at hp
  have hv_nn : 0 ≤ verifiableRateConst * Real.exp (5 * A₀) * ε := by
    rw [verifiableRateConst_def, dudleyConst_def]; positivity
  have hinv_nn : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  calc dist (Submodule.Quotient.mk (p := constSubmodule X) (fhat p.1 p.2))
        (Submodule.Quotient.mk (p := constSubmodule X) f)
      ≤ verifiableRateConst * Real.exp (5 * A₀) * ε *
          verifiableComplexityTerm L₀ DX DY 0 dX dY ε δ * (√(n : ℝ))⁻¹ := hp
    _ ≤ verifiableRateConst * Real.exp (5 * A₀) * ε *
          ((3 + √(max dX dY * (1 + Real.log (1 + 2 * max DX DY * L₀)))) *
            (1 + √(Real.log (1 / δ)))) * (√(n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp_le hv_nn) hinv_nn
    _ = boundedInteractionConst A₀ L₀ DX DY dX dY * ε * (√(n : ℝ))⁻¹ *
          (1 + √(Real.log (1 / δ))) := by
        rw [boundedInteractionConst_def]
        ring

/-- Concrete non-vacuity witness on the two-point metric space `↥({0, 1} : Finset ℝ)`: the uniform
measure and genuinely nonseparable interaction cost `c(x, y) = ε * x * y` satisfy
`IsPolyInteractionModel` for every `ε ∈ (0, 1]`. -/
theorem exists_isPolyInteractionModel_twoPoint {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (μ ν : Measure (({(0 : ℝ), 1} : Finset ℝ)))
      (c : (({(0 : ℝ), 1} : Finset ℝ)) × (({(0 : ℝ), 1} : Finset ℝ)) → ℝ),
      IsPolyInteractionModel μ ν c ε 1 1 1 1 0 0 1 1 ∧
      ¬ ∃ (a b : (({(0 : ℝ), 1} : Finset ℝ)) → ℝ), ∀ x y, c (x, y) = a x + b y := by
  let B2 := (({(0 : ℝ), 1} : Finset ℝ) : Type)
  let x₀ : B2 := ⟨0, by simp⟩
  let x₁ : B2 := ⟨1, by simp⟩
  let μ : Measure B2 := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hcases : ∀ x : B2, x = x₀ ∨ x = x₁ := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
  have hval_bounds : ∀ x : B2, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 := fun x ↦ by
    rcases hcases x with rfl | rfl <;> simp [x₀, x₁]
  have hcov : ∀ t : ℝ, 0 < t →
      (Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set B2) : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + 1 / t) ^ (1 : ℝ)) := by
    intro t ht
    rcases le_or_gt 1 t with ht1 | ht1
    · have his_cov : Metric.IsCover (Real.toNNReal t) (Set.univ : Set B2) {x₀} := by
        intro x _
        refine ⟨x₀, Set.mem_singleton x₀, ?_⟩
        change edist x x₀ ≤ ENNReal.ofReal t
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
          show (x₀ : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg (hval_bounds x).1]
        exact ENNReal.ofReal_le_ofReal ((hval_bounds x).2.trans ht1)
      have hcov1 : Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set B2) ≤ 1 := by
        refine (his_cov.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
        simp
      calc (Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set B2) : ℝ≥0∞)
          ≤ ((1 : ℕ) : ℕ∞).toENNReal := ENat.toENNReal_mono hcov1
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal ((1 + 1 / t) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            exact ENNReal.ofReal_le_ofReal (by linarith [one_div_pos.mpr ht])
    · have his_cov2 : Metric.IsCover (Real.toNNReal t) (Set.univ : Set B2) {x₀, x₁} := by
        intro x _
        rcases hcases x with rfl | rfl
        · refine ⟨x₀, Set.mem_insert x₀ {x₁}, ?_⟩
          change edist x₀ x₀ ≤ _
          simp
        · refine ⟨x₁, Set.mem_insert_of_mem x₀ (Set.mem_singleton x₁), ?_⟩
          change edist x₁ x₁ ≤ _
          simp
      have hcov2 : Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set B2) ≤ 2 := by
        refine (his_cov2.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
        calc ({x₀, x₁} : Set B2).encard
            ≤ ({x₁} : Set B2).encard + 1 := Set.encard_insert_le {x₁} x₀
          _ = 2 := by rw [Set.encard_singleton]; norm_num
      have h2_le : (2 : ℝ) ≤ 1 + 1 / t := by
        have : 1 < 1 / t := (one_lt_div ht).mpr ht1
        linarith
      calc (Metric.coveringNumber (Real.toNNReal t) (Set.univ : Set B2) : ℝ≥0∞)
          ≤ ((2 : ℕ) : ℕ∞).toENNReal := ENat.toENNReal_mono hcov2
        _ = ENNReal.ofReal 2 := by norm_num
        _ ≤ ENNReal.ofReal ((1 + 1 / t) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            exact ENNReal.ofReal_le_ofReal h2_le
  let ℓ : C(B2 × B2, ℝ) :=
    ⟨fun p ↦ (p.1 : ℝ) * (p.2 : ℝ),
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)⟩
  let c : B2 × B2 → ℝ := fun p ↦ ε * ℓ p
  refine ⟨μ, μ, c, ?_, ?_⟩
  · refine ⟨hμ_prob, hμ_prob, hε, hε1, zero_le_one, zero_le_one, zero_le_one, zero_le_one,
      le_rfl, le_rfl, le_rfl, le_rfl, hcov, hcov, 0, 0, ℓ, fun _ _ ↦ by simp [c], ?_, ?_⟩
    · have : Nonempty (B2 × B2) := ⟨(x₀, x₀)⟩
      have hosc_le : osc ℓ ≤ 1 := by
        refine osc_le_of_sub_le fun p q ↦ ?_
        have hp0 : 0 ≤ ℓ p := mul_nonneg (hval_bounds p.1).1 (hval_bounds p.2).1
        have hp1 : ℓ p ≤ 1 := by
          change (p.1 : ℝ) * (p.2 : ℝ) ≤ 1
          nlinarith [hval_bounds p.1, hval_bounds p.2]
        have hq0 : 0 ≤ ℓ q := mul_nonneg (hval_bounds q.1).1 (hval_bounds q.2).1
        linarith
      simpa using hosc_le
    · rw [isBivariateLipschitz_iff]
      simp only [neg_zero, Real.rpow_zero, mul_one, one_mul]
      refine ⟨fun y x x' ↦ ?_, fun x y y' ↦ ?_⟩
      · change |(x : ℝ) * (y : ℝ) - (x' : ℝ) * (y : ℝ)| ≤ dist x x'
        rw [← sub_mul, abs_mul, abs_of_nonneg (hval_bounds y).1, Subtype.dist_eq, Real.dist_eq]
        nlinarith [abs_nonneg ((x : ℝ) - (x' : ℝ)), (hval_bounds y).2]
      · change |(x : ℝ) * (y : ℝ) - (x : ℝ) * (y' : ℝ)| ≤ dist y y'
        rw [← mul_sub, abs_mul, abs_of_nonneg (hval_bounds x).1, Subtype.dist_eq, Real.dist_eq]
        nlinarith [abs_nonneg ((y : ℝ) - (y' : ℝ)), (hval_bounds x).2]
  · rintro ⟨a, b, hab⟩
    have h00 : c (x₀, x₀) = a x₀ + b x₀ := hab x₀ x₀
    have h01 : c (x₀, x₁) = a x₀ + b x₁ := hab x₀ x₁
    have h10 : c (x₁, x₀) = a x₁ + b x₀ := hab x₁ x₀
    have h11 : c (x₁, x₁) = a x₁ + b x₁ := hab x₁ x₁
    change ε * (0 * 0) = a x₀ + b x₀ at h00
    change ε * (0 * 1) = a x₀ + b x₁ at h01
    change ε * (1 * 0) = a x₁ + b x₀ at h10
    change ε * (1 * 1) = a x₁ + b x₁ at h11
    linarith

end BoundedInteraction

end Papers.arxiv_2608_29152
