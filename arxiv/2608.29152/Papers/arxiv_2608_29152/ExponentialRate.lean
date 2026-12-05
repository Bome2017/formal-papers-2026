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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2608_29152.EmpiricalProcess

/-!
# Parametric Convergence Rates with Exponential Regularization Dependence

Fixed-regularization (`ε > 0`) statistical convergence rates for empirical Sinkhorn potentials in
the quotient supremum metric `C(X, ℝ) ⧸ ℝ` and in zero-anchored gauge, formalized from Section 3
(`sec:exponential`) and the corresponding proofs in Appendix A of Denis Belomestny,
*Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial
Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».expEnvBound`, `Papers.«arxiv-2608.29152».contractionFactor`,
  `Papers.«arxiv-2608.29152».inv_one_sub_contractionFactor_sq_eq_cosh_sq`:
  upper envelope `B_ε = exp (2 * osc c / ε)`, projective contraction factor
  `τ_ε = tanh (osc c / (2 * ε))`, and hyperbolic-cosine identity
  `(1 - τ_ε^2)⁻¹ = cosh(osc c / (2 * ε))^2`.
- `Papers.«arxiv-2608.29152».IsBivariateLipschitz`,
  `Papers.«arxiv-2608.29152».MetricEntropyAssumption`:
  Assumption 3.3 (`ass:metric-entropy`), combining coordinatewise Lipschitz continuity of `c` with
  finite covering numbers and integrability of the Dudley entropy integrals for `R_{ν,ε}` and
  `R_{μ,ε}`.
- `Papers.«arxiv-2608.29152».normSectionY_mem_Icc`,
  `Papers.«arxiv-2608.29152».normSectionX_mem_Icc`,
  `Papers.«arxiv-2608.29152».dist_normSectionContinuousY_le`,
  `Papers.«arxiv-2608.29152».dist_normSectionContinuousX_le`,
  `Papers.«arxiv-2608.29152».coveringNumber_normSectionClassY_le`,
  `Papers.«arxiv-2608.29152».coveringNumber_normSectionClassX_le`:
  Lemma 3.4 (`lem:exp-entropy`), establishing `[B_ε⁻¹, B_ε]` envelope bounds, Lipschitz
  parameterization bounds, and covering-number transfer for the normalized section classes.
- `Papers.«arxiv-2608.29152».dist_schrodingerPair_le_of_sup_dev`,
  `Papers.«arxiv-2608.29152».expStatErrorY`, `Papers.«arxiv-2608.29152».expStatErrorX`,
  `Papers.«arxiv-2608.29152».exp_rate_bound`,
  `Papers.«arxiv-2608.29152».exp_rate_bound_right`:
  Theorem 3.6 (`thm:exp-main`), giving deterministic empirical-perturbation stability and
  high-probability `O_P(n^{-1/2})` rates in the quotient supremum metric.
- `Papers.«arxiv-2608.29152».exp_gauge_rate_bound`:
  Corollary 3.7 (`cor:exp-gauge`), transferring quotient convergence to uniform convergence of
  zero-anchored potentials with an explicit factor of `2`.

## Source correspondence

- Section 3.1 (`sec:exponential`): `expEnvBound`, `contractionFactor`.
- Assumption 3.3 (`ass:metric-entropy`): `IsBivariateLipschitz`, `MetricEntropyAssumption`.
- Lemma 3.4 (`lem:exp-entropy`): `normSectionY_mem_Icc`, `normSectionX_mem_Icc`,
  `dist_normSectionContinuousY_le`, `dist_normSectionContinuousX_le`,
  `coveringNumber_normSectionClassY_le`, `coveringNumber_normSectionClassX_le`.
- Theorem 3.6 (`thm:exp-main`): `dist_schrodingerPair_le_of_sup_dev`, `expStatErrorY`,
  `expStatErrorX`, `exp_rate_bound`, `exp_rate_bound_right`.
- Corollary 3.7 (`cor:exp-gauge`): `exp_gauge_rate_bound`.
- Remark 3.8 (Section 3.2): `inv_one_sub_contractionFactor_sq_eq_cosh_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Exponential Envelope Bound and Contraction Factor -/

section EnvelopeAndContraction

variable {X Y : Type*}

/-- Exponential section envelope `B_ε := exp (2 * osc c / ε)`. -/
def expEnvBound (c : X × Y → ℝ) (ε : ℝ) : ℝ :=
  Real.exp (2 * osc c / ε)

/-- Definitional expansion of `expEnvBound`. -/
theorem expEnvBound_def (c : X × Y → ℝ) (ε : ℝ) :
    expEnvBound c ε = Real.exp (2 * osc c / ε) := by
  rfl

/-- `expEnvBound c ε` is strictly positive for all `c` and `ε`. -/
theorem expEnvBound_pos (c : X × Y → ℝ) (ε : ℝ) : 0 < expEnvBound c ε :=
  Real.exp_pos _

/-- For `ε > 0`, `1 ≤ expEnvBound c ε`. -/
theorem one_le_expEnvBound (c : X × Y → ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ expEnvBound c ε := by
  have hosc : 0 ≤ osc c := ProbabilityTheory.osc_nonneg c
  rw [expEnvBound_def]
  exact Real.one_le_exp (div_nonneg (mul_nonneg zero_le_two hosc) hε.le)

/-- Birkhoff–Hopf projective contraction factor `τ_ε := tanh (osc c / (2 * ε))`. -/
def contractionFactor (c : X × Y → ℝ) (ε : ℝ) : ℝ :=
  Real.tanh (osc c / (2 * ε))

/-- Definitional expansion of `contractionFactor`. -/
theorem contractionFactor_def (c : X × Y → ℝ) (ε : ℝ) :
    contractionFactor c ε = Real.tanh (osc c / (2 * ε)) := by
  rfl

/-- For `ε > 0`, `0 ≤ contractionFactor c ε`. -/
theorem contractionFactor_nonneg (c : X × Y → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ contractionFactor c ε := by
  have hosc : 0 ≤ osc c := ProbabilityTheory.osc_nonneg c
  have ht : 0 ≤ osc c / (2 * ε) := div_nonneg hosc (by positivity)
  rw [contractionFactor_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg
    (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two)
    (Real.cosh_pos _).le

/-- The contraction factor satisfies `contractionFactor c ε < 1`. -/
theorem contractionFactor_lt_one (c : X × Y → ℝ) (ε : ℝ) :
    contractionFactor c ε < 1 := by
  rw [contractionFactor_def, Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _),
    Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-(osc c / (2 * ε)))]

/-- Strict positivity `0 < 1 - contractionFactor c ε ^ 2`. -/
theorem one_sub_contractionFactor_sq_pos (c : X × Y → ℝ) (ε : ℝ) :
    0 < 1 - contractionFactor c ε ^ 2 := by
  have hlt : contractionFactor c ε < 1 := contractionFactor_lt_one c ε
  have hgt : -1 < contractionFactor c ε := by
    rw [contractionFactor_def, Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _),
      Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (osc c / (2 * ε))]
  have hprod : 0 < (1 - contractionFactor c ε) * (1 + contractionFactor c ε) :=
    mul_pos (by linarith) (by linarith)
  linarith [show (1 - contractionFactor c ε) * (1 + contractionFactor c ε) =
    1 - contractionFactor c ε ^ 2 by ring]

/-- Hyperbolic-cosine identity `(1 - τ_ε^2)⁻¹ = cosh(osc c / (2 * ε))^2` for the Birkhoff
contraction prefactor. -/
theorem inv_one_sub_contractionFactor_sq_eq_cosh_sq (c : X × Y → ℝ) (ε : ℝ) :
    (1 - contractionFactor c ε ^ 2)⁻¹ = Real.cosh (osc c / (2 * ε)) ^ 2 := by
  set u := osc c / (2 * ε)
  have hsub_eq : 1 - contractionFactor c ε ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
    rw [contractionFactor_def]
    change 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hid := Real.cosh_sq_sub_sinh_sq u
    field_simp [hcosh_ne]
    linarith
  rw [hsub_eq, inv_pow, inv_inv]

private lemma expEnvBound_comp_swap (c : X × Y → ℝ) (ε : ℝ) :
    expEnvBound (c ∘ Prod.swap) ε = expEnvBound c ε := by
  simp only [expEnvBound_def, osc_comp_swap]

private lemma contractionFactor_comp_swap (c : X × Y → ℝ) (ε : ℝ) :
    contractionFactor (c ∘ Prod.swap) ε = contractionFactor c ε := by
  simp only [contractionFactor_def, osc_comp_swap]

end EnvelopeAndContraction

/-! ### 2. Assumption 3.3 (`ass:metric-entropy`) -/

section MetricEntropyAssumption

variable {X Y : Type*}

/-- Coordinatewise Lipschitz continuity of a bivariate cost `c : X × Y → ℝ` with constants
`LX` in the first variable and `LY` in the second variable. -/
def IsBivariateLipschitz [MetricSpace X] [MetricSpace Y] (c : X × Y → ℝ) (LX LY : ℝ) : Prop :=
  (∀ y : Y, ∀ x x' : X, |c (x, y) - c (x', y)| ≤ LX * dist x x') ∧
    (∀ x : X, ∀ y y' : Y, |c (x, y) - c (x, y')| ≤ LY * dist y y')

/-- Definitional expansion of `IsBivariateLipschitz`. -/
theorem isBivariateLipschitz_def [MetricSpace X] [MetricSpace Y] (c : X × Y → ℝ) (LX LY : ℝ) :
    IsBivariateLipschitz c LX LY =
      ((∀ y : Y, ∀ x x' : X, |c (x, y) - c (x', y)| ≤ LX * dist x x') ∧
        (∀ x : X, ∀ y y' : Y, |c (x, y) - c (x, y')| ≤ LY * dist y y')) := by
  rfl

/-- Equivalence characterization of `IsBivariateLipschitz`. -/
@[simp]
theorem isBivariateLipschitz_iff [MetricSpace X] [MetricSpace Y]
    {c : X × Y → ℝ} {LX LY : ℝ} :
    IsBivariateLipschitz c LX LY ↔
      (∀ y : Y, ∀ x x' : X, |c (x, y) - c (x', y)| ≤ LX * dist x x') ∧
        (∀ x : X, ∀ y y' : Y, |c (x, y) - c (x, y')| ≤ LY * dist y y') :=
  Iff.rfl

private lemma isBivariateLipschitz_comp_swap [MetricSpace X] [MetricSpace Y]
    {c : X × Y → ℝ} {LX LY : ℝ} (h : IsBivariateLipschitz c LX LY) :
    IsBivariateLipschitz (c ∘ Prod.swap) LY LX := by
  rw [isBivariateLipschitz_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Metric-entropy regularity hypothesis: `c` is coordinatewise Lipschitz with nonnegative
constants `(LX, LY)`, and the normalized section classes `R_{ν,ε}` and `R_{μ,ε}` have finite
supremum-norm covering numbers on `(0, B_ε)` and interval-integrable Dudley entropy integrands on
`[0, B_ε]`. -/
def MetricEntropyAssumption [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (f : C(X, ℝ)) (g : C(Y, ℝ)) (LX LY : ℝ) : Prop :=
  0 ≤ LX ∧ 0 ≤ LY ∧ IsBivariateLipschitz c LX LY ∧
    (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
      Metric.coveringNumber (Real.toNNReal u) (normSectionClassY c hc ε ν g) ≠ ⊤) ∧
    (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
      IntervalIntegrable
        (fun u ↦ √(Real.log
          (2 * ((Metric.coveringNumber (Real.toNNReal u)
            (normSectionClassY c hc ε ν g)).toNat : ℝ))))
        volume t (expEnvBound c ε)) ∧
    (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
      Metric.coveringNumber (Real.toNNReal u) (normSectionClassX c hc ε μ f) ≠ ⊤) ∧
    (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
      IntervalIntegrable
        (fun u ↦ √(Real.log
          (2 * ((Metric.coveringNumber (Real.toNNReal u)
            (normSectionClassX c hc ε μ f)).toNat : ℝ))))
        volume t (expEnvBound c ε))

/-- Definitional expansion of `MetricEntropyAssumption`. -/
theorem metricEntropyAssumption_def [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (f : C(X, ℝ)) (g : C(Y, ℝ)) (LX LY : ℝ) :
    MetricEntropyAssumption μ ν c hc ε f g LX LY =
      (0 ≤ LX ∧ 0 ≤ LY ∧ IsBivariateLipschitz c LX LY ∧
        (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
          Metric.coveringNumber (Real.toNNReal u) (normSectionClassY c hc ε ν g) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
          IntervalIntegrable
            (fun u ↦ √(Real.log
              (2 * ((Metric.coveringNumber (Real.toNNReal u)
                (normSectionClassY c hc ε ν g)).toNat : ℝ))))
            volume t (expEnvBound c ε)) ∧
        (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
          Metric.coveringNumber (Real.toNNReal u) (normSectionClassX c hc ε μ f) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
          IntervalIntegrable
            (fun u ↦ √(Real.log
              (2 * ((Metric.coveringNumber (Real.toNNReal u)
                (normSectionClassX c hc ε μ f)).toNat : ℝ))))
            volume t (expEnvBound c ε))) := by
  rfl

/-- Equivalence characterization of `MetricEntropyAssumption`. -/
@[simp]
theorem metricEntropyAssumption_iff [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {c : X × Y → ℝ} {hc : Continuous c} {ε : ℝ}
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {LX LY : ℝ} :
    MetricEntropyAssumption μ ν c hc ε f g LX LY ↔
      0 ≤ LX ∧ 0 ≤ LY ∧ IsBivariateLipschitz c LX LY ∧
        (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
          Metric.coveringNumber (Real.toNNReal u) (normSectionClassY c hc ε ν g) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
          IntervalIntegrable
            (fun u ↦ √(Real.log
              (2 * ((Metric.coveringNumber (Real.toNNReal u)
                (normSectionClassY c hc ε ν g)).toNat : ℝ))))
            volume t (expEnvBound c ε)) ∧
        (∀ u ∈ Set.Ioo 0 (expEnvBound c ε),
          Metric.coveringNumber (Real.toNNReal u) (normSectionClassX c hc ε μ f) ≠ ⊤) ∧
        (∀ t ∈ Set.Icc 0 (expEnvBound c ε),
          IntervalIntegrable
            (fun u ↦ √(Real.log
              (2 * ((Metric.coveringNumber (Real.toNNReal u)
                (normSectionClassX c hc ε μ f)).toNat : ℝ))))
            volume t (expEnvBound c ε)) :=
  Iff.rfl

end MetricEntropyAssumption

/-! ### 3. Lemma 3.4 (`lem:exp-entropy`): Envelope, Lipschitz, and Covering-Number Bounds -/

section ExpEntropy

variable {X Y : Type*}

private lemma exists_abs_le_of_continuous {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (u : C(Z, ℝ)) : ∃ B : ℝ, ∀ z : Z, |u z| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp u.continuous).continuousOn
  exact ⟨max B 0, fun z ↦ (hB ⟨z, mem_univ z, rfl⟩).trans (le_max_left B 0)⟩

private lemma isSchrodingerPair_comp_swap [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {ε : ℝ} {μ : Measure X} {ν : Measure Y} {f : C(X, ℝ)} {g : C(Y, ℝ)}
    (h : IsSchrodingerPair c ε μ ν f g) :
    IsSchrodingerPair (c ∘ Prod.swap) ε ν μ g f := by
  rw [isSchrodingerPair_iff] at h ⊢
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [h.2 y, sinkhornOpX_def, sinkhornOpY_def]; rfl
  · rw [h.1 x, sinkhornOpY_def, sinkhornOpX_def]; rfl

private lemma normSectionX_eq_swap [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ)
    (μ : Measure X) (f : X → ℝ) (y : Y) (x : X) :
    normSectionX c ε μ f y x = normSectionY (c ∘ Prod.swap) ε μ f y x := by
  rw [normSectionX_def, normSectionY_def]
  rfl

private lemma normSectionContinuousX_eq_swap [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (y : Y) :
    normSectionContinuousX c hc ε μ f y =
      normSectionContinuousY (c ∘ Prod.swap) (hc.comp continuous_swap) ε μ f y := by
  ext x
  rw [normSectionContinuousX_apply, normSectionContinuousY_apply, normSectionX_eq_swap]

private lemma normSectionClassX_eq_swap [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) :
    normSectionClassX c hc ε μ f =
      normSectionClassY (c ∘ Prod.swap) (hc.comp continuous_swap) ε μ f := by
  ext h
  simp only [mem_normSectionClassX_iff, mem_normSectionClassY_iff, normSectionContinuousX_eq_swap]

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, max_comm] using this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
    abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left (Real.exp_le_exp.mpr hba)]
  have h1 : 1 - Real.exp (b - a) ≤ a - b := by
    linarith [Real.add_one_le_exp (b - a)]
  calc Real.exp a - Real.exp b
      = Real.exp a * (1 - Real.exp (b - a)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le

/-- For any Schrödinger pair `(f, g)` (`ε > 0`), every normalized right-marginal section value
`r_x^ν(y)` lies in `[B_ε⁻¹, B_ε]`. -/
theorem normSectionY_mem_Icc [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    (x : X) (y : Y) :
    normSectionY c ε ν g x y ∈ Set.Icc (expEnvBound c ε)⁻¹ (expEnvBound c ε) := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨y⟩
  obtain ⟨Bf, hBf⟩ := exists_abs_le_of_continuous f
  obtain ⟨Bg, hBg⟩ := exists_abs_le_of_continuous g
  rw [isSchrodingerPair_iff] at hpair
  have hg_eq : (g : Y → ℝ) = sinkhornOpX c ε μ f := funext hpair.2
  have hosc_g : osc g ≤ osc c := by
    rw [hg_eq]
    exact osc_sinkhornOpX_le μ hc hε f.continuous.measurable hBf
  have hg_bd : BddBelow (Set.range g) := (isCompact_range g.continuous).bddBelow
  have hg_bu : BddAbove (Set.range g) := (isCompact_range g.continuous).bddAbove
  have hc_bd : BddBelow (Set.range c) := (isCompact_range hc).bddBelow
  have hc_bu : BddAbove (Set.range c) := (isCompact_range hc).bddAbove
  have hint : Integrable (fun z ↦ Real.exp ((g z - c (x, z)) / ε)) ν :=
    integrable_exp_sub_div ν hc hε g.continuous.measurable hBg x
  have hpos : 0 < ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν :=
    integral_exp_sub_div_pos ν hc hε g.continuous.measurable hBg x
  have hden_le : ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν ≤
      Real.exp ((g y - c (x, y)) / ε) * expEnvBound c ε := by
    calc ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν
        ≤ ∫ _ : Y, Real.exp ((g y - c (x, y)) / ε) * expEnvBound c ε ∂ν := by
          refine integral_mono hint (integrable_const _) fun z ↦ ?_
          rw [expEnvBound_def, ← Real.exp_add, Real.exp_le_exp, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hε.le
          have h1 : g z - g y ≤ osc c := (sub_le_osc hg_bd hg_bu z y).trans hosc_g
          have h2 : c (x, y) - c (x, z) ≤ osc c := sub_le_osc hc_bd hc_bu (x, y) (x, z)
          linarith
      _ = Real.exp ((g y - c (x, y)) / ε) * expEnvBound c ε := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hden_ge : Real.exp ((g y - c (x, y)) / ε) * (expEnvBound c ε)⁻¹ ≤
      ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν := by
    calc Real.exp ((g y - c (x, y)) / ε) * (expEnvBound c ε)⁻¹
        = ∫ _ : Y, Real.exp ((g y - c (x, y)) / ε) * (expEnvBound c ε)⁻¹ ∂ν := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν := by
          refine integral_mono (integrable_const _) hint fun z ↦ ?_
          rw [expEnvBound_def, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg,
            ← sub_div]
          refine div_le_div_of_nonneg_right ?_ hε.le
          have h1 : g y - g z ≤ osc c := (sub_le_osc hg_bd hg_bu y z).trans hosc_g
          have h2 : c (x, z) - c (x, y) ≤ osc c := sub_le_osc hc_bd hc_bu (x, z) (x, y)
          linarith
  have hBpos : 0 < expEnvBound c ε := expEnvBound_pos c ε
  rw [normSectionY_def]
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · calc (expEnvBound c ε)⁻¹ * ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν
        ≤ (expEnvBound c ε)⁻¹ * (Real.exp ((g y - c (x, y)) / ε) * expEnvBound c ε) :=
          mul_le_mul_of_nonneg_left hden_le (inv_pos.mpr hBpos).le
      _ = Real.exp ((g y - c (x, y)) / ε) := by field_simp [hBpos.ne']
  · calc Real.exp ((g y - c (x, y)) / ε)
        = expEnvBound c ε * (Real.exp ((g y - c (x, y)) / ε) * (expEnvBound c ε)⁻¹) := by
          field_simp [hBpos.ne']
      _ ≤ expEnvBound c ε * ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν :=
          mul_le_mul_of_nonneg_left hden_ge hBpos.le

/-- For any Schrödinger pair `(f, g)` (`ε > 0`), every normalized left-marginal section value
`s_y^μ(x)` lies in `[B_ε⁻¹, B_ε]`. -/
theorem normSectionX_mem_Icc [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    (y : Y) (x : X) :
    normSectionX c ε μ f y x ∈ Set.Icc (expEnvBound c ε)⁻¹ (expEnvBound c ε) := by
  rw [normSectionX_eq_swap, ← expEnvBound_comp_swap]
  exact normSectionY_mem_Icc ν μ (hc.comp continuous_swap) hε
    (isSchrodingerPair_comp_swap hpair) y x

/-- Under `IsSchrodingerPair c ε μ ν f g` and `IsBivariateLipschitz c LX LY`, the section map
`x ↦ r_x^ν` satisfies `dist r_x^ν r_{x'}^ν ≤ 2 * B_ε * LX * ε⁻¹ * dist x x'`. -/
theorem dist_normSectionContinuousY_le [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hLip : IsBivariateLipschitz c LX LY) (x x' : X) :
    dist (normSectionContinuousY c hc ε ν g x) (normSectionContinuousY c hc ε ν g x') ≤
      2 * expEnvBound c ε * LX * ε⁻¹ * dist x x' := by
  rcases eq_or_ne x x' with rfl | hne
  · simp
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ν Set.univ ≠ 0)
  have hd_pos : 0 < dist x x' := dist_pos.mpr hne
  have hLX_nn : 0 ≤ LX := by
    have h0 : 0 ≤ LX * dist x x' := (abs_nonneg _).trans (hLip.1 y₀ x x')
    exact nonneg_of_mul_nonneg_left h0 hd_pos
  have hBpos : 0 < expEnvBound c ε := expEnvBound_pos c ε
  refine (ContinuousMap.dist_le (by positivity)).mpr fun y ↦ ?_
  rw [normSectionContinuousY_apply, normSectionContinuousY_apply, Real.dist_eq]
  obtain ⟨Bg, hBg⟩ := exists_abs_le_of_continuous g
  have hint (w : X) : Integrable (fun z ↦ Real.exp ((g z - c (w, z)) / ε)) ν :=
    integrable_exp_sub_div ν hc hε g.continuous.measurable hBg w
  have hpos_int (w : X) : 0 < ∫ z, Real.exp ((g z - c (w, z)) / ε) ∂ν :=
    integral_exp_sub_div_pos ν hc hε g.continuous.measurable hBg w
  have hlog_int_le (w w' : X) :
      Real.log (∫ z, Real.exp ((g z - c (w', z)) / ε) ∂ν) -
        Real.log (∫ z, Real.exp ((g z - c (w, z)) / ε) ∂ν) ≤
          LX * ε⁻¹ * dist w w' := by
    have hmono : ∫ z, Real.exp ((g z - c (w', z)) / ε) ∂ν ≤
        Real.exp (LX * ε⁻¹ * dist w w') * ∫ z, Real.exp ((g z - c (w, z)) / ε) ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hint w') ((hint w).const_mul _) fun z ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hc_le : c (w, z) - c (w', z) ≤ LX * dist w w' :=
        (le_abs_self _).trans (hLip.1 z w w')
      have hdiv : (g z - c (w', z)) / ε ≤
          (LX * dist w w' + (g z - c (w, z))) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
      calc (g z - c (w', z)) / ε
          ≤ (LX * dist w w' + (g z - c (w, z))) / ε := hdiv
        _ = LX * ε⁻¹ * dist w w' + (g z - c (w, z)) / ε := by ring
    have hlog := Real.log_le_log (hpos_int w') hmono
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos_int w).ne', Real.log_exp] at hlog
    linarith
  have habs_int :
      |Real.log (∫ z, Real.exp ((g z - c (x', z)) / ε) ∂ν) -
        Real.log (∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν)| ≤ LX * ε⁻¹ * dist x x' := by
    rw [abs_sub_le_iff]
    exact ⟨hlog_int_le x x', by simpa [dist_comm] using hlog_int_le x' x⟩
  set rx := normSectionY c ε ν g x y
  set rx' := normSectionY c ε ν g x' y
  have hrx_mem := normSectionY_mem_Icc μ ν hc hε hpair x y
  have hrx'_mem := normSectionY_mem_Icc μ ν hc hε hpair x' y
  have hrx_pos : 0 < rx := (inv_pos.mpr hBpos).trans_le hrx_mem.1
  have hrx'_pos : 0 < rx' := (inv_pos.mpr hBpos).trans_le hrx'_mem.1
  have hlog_rx (w : X) : Real.log (normSectionY c ε ν g w y) =
      (g y - c (w, y)) / ε - Real.log (∫ z, Real.exp ((g z - c (w, z)) / ε) ∂ν) := by
    rw [normSectionY_def, Real.log_div (Real.exp_pos _).ne' (hpos_int w).ne', Real.log_exp]
  have hlog_diff : |Real.log rx - Real.log rx'| ≤ 2 * LX * ε⁻¹ * dist x x' := by
    have heq : Real.log rx - Real.log rx' =
        (c (x', y) - c (x, y)) / ε +
          (Real.log (∫ z, Real.exp ((g z - c (x', z)) / ε) ∂ν) -
            Real.log (∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν)) := by
      dsimp [rx, rx']
      rw [hlog_rx x, hlog_rx x']
      ring
    have hc_term : |(c (x', y) - c (x, y)) / ε| ≤ LX * ε⁻¹ * dist x x' := by
      rw [abs_div, abs_of_pos hε, abs_sub_comm, div_eq_mul_inv]
      calc |c (x, y) - c (x', y)| * ε⁻¹
          ≤ (LX * dist x x') * ε⁻¹ :=
            mul_le_mul_of_nonneg_right (hLip.1 y x x') (inv_pos.mpr hε).le
        _ = LX * ε⁻¹ * dist x x' := by ring
    rw [heq]
    calc |(c (x', y) - c (x, y)) / ε +
            (Real.log (∫ z, Real.exp ((g z - c (x', z)) / ε) ∂ν) -
              Real.log (∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν))|
        ≤ |(c (x', y) - c (x, y)) / ε| +
            |Real.log (∫ z, Real.exp ((g z - c (x', z)) / ε) ∂ν) -
              Real.log (∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν)| := abs_add_le _ _
      _ ≤ LX * ε⁻¹ * dist x x' + LX * ε⁻¹ * dist x x' := add_le_add hc_term habs_int
      _ = 2 * LX * ε⁻¹ * dist x x' := by ring
  have hexp_mvt := abs_exp_sub_exp_le (Real.log rx) (Real.log rx')
  rw [Real.exp_log hrx_pos, Real.exp_log hrx'_pos] at hexp_mvt
  have hmax_le : max rx rx' ≤ expEnvBound c ε := max_le hrx_mem.2 hrx'_mem.2
  calc |rx - rx'|
      ≤ max rx rx' * |Real.log rx - Real.log rx'| := hexp_mvt
    _ ≤ expEnvBound c ε * (2 * LX * ε⁻¹ * dist x x') :=
        mul_le_mul hmax_le hlog_diff (abs_nonneg _) hBpos.le
    _ = 2 * expEnvBound c ε * LX * ε⁻¹ * dist x x' := by ring

/-- Under `IsSchrodingerPair c ε μ ν f g` and `IsBivariateLipschitz c LX LY`, the section map
`y ↦ s_y^μ` satisfies `dist s_y^μ s_{y'}^μ ≤ 2 * B_ε * LY * ε⁻¹ * dist y y'`. -/
theorem dist_normSectionContinuousX_le [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hLip : IsBivariateLipschitz c LX LY) (y y' : Y) :
    dist (normSectionContinuousX c hc ε μ f y) (normSectionContinuousX c hc ε μ f y') ≤
      2 * expEnvBound c ε * LY * ε⁻¹ * dist y y' := by
  rw [normSectionContinuousX_eq_swap, normSectionContinuousX_eq_swap, ← expEnvBound_comp_swap]
  exact dist_normSectionContinuousY_le ν μ (hc.comp continuous_swap) hε
    (isSchrodingerPair_comp_swap hpair) (isBivariateLipschitz_comp_swap hLip) y y'

/-- Supremum-norm covering-number bound for `R_{ν,ε}` (`LX > 0`):
`N(t, R_{ν,ε}, ‖·‖_∞) ≤ N(ε * t / (2 * B_ε * LX), X, d_X)`. -/
theorem coveringNumber_normSectionClassY_le [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hLX : 0 < LX) (hLip : IsBivariateLipschitz c LX LY) (t : ℝ) :
    Metric.coveringNumber (Real.toNNReal t) (normSectionClassY c hc ε ν g) ≤
      Metric.coveringNumber
        (Real.toNNReal (ε * t / (2 * expEnvBound c ε * LX))) (Set.univ : Set X) := by
  have hBpos : 0 < expEnvBound c ε := expEnvBound_pos c ε
  let K : ℝ := 2 * expEnvBound c ε * LX * ε⁻¹
  have hK : 0 < K := by positivity
  let L : ℝ≥0 := Real.toNNReal K
  have hL : 0 < L := Real.toNNReal_pos.mpr hK
  have hφ : LipschitzWith L (normSectionContinuousY c hc ε ν g) :=
    LipschitzWith.of_dist_le_mul fun x x' ↦ by
      rw [Real.coe_toNNReal K hK.le]
      exact dist_normSectionContinuousY_le μ ν hc hε hpair hLip x x'
  have hclass : normSectionClassY c hc ε ν g =
      Set.range (normSectionContinuousY c hc ε ν g) := by
    ext h
    simp only [mem_normSectionClassY_iff, Set.mem_range]
  have hrad : Real.toNNReal t / L =
      Real.toNNReal (ε * t / (2 * expEnvBound c ε * LX)) := by
    ext
    simp only [NNReal.coe_div, Real.coe_toNNReal', L, max_eq_left hK.le]
    rcases le_or_gt 0 t with ht | ht
    · have ht' : 0 ≤ ε * t / (2 * expEnvBound c ε * LX) := by positivity
      rw [max_eq_left ht, max_eq_left ht']
      dsimp [K]
      field_simp [hε.ne', hBpos.ne', hLX.ne']
    · have ht' : ε * t / (2 * expEnvBound c ε * LX) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε ht) (by positivity)
      rw [max_eq_right ht.le, max_eq_right ht'.le, zero_div]
  rw [hclass, ← hrad]
  exact coveringNumber_range_le_of_lipschitzWith hL hφ (Real.toNNReal t)

/-- Supremum-norm covering-number bound for `R_{μ,ε}` (`LY > 0`):
`N(t, R_{μ,ε}, ‖·‖_∞) ≤ N(ε * t / (2 * B_ε * LY), Y, d_Y)`. -/
theorem coveringNumber_normSectionClassX_le [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hLY : 0 < LY) (hLip : IsBivariateLipschitz c LX LY) (t : ℝ) :
    Metric.coveringNumber (Real.toNNReal t) (normSectionClassX c hc ε μ f) ≤
      Metric.coveringNumber
        (Real.toNNReal (ε * t / (2 * expEnvBound c ε * LY))) (Set.univ : Set Y) := by
  rw [normSectionClassX_eq_swap, ← expEnvBound_comp_swap]
  exact coveringNumber_normSectionClassY_le ν μ (hc.comp continuous_swap) hε
    (isSchrodingerPair_comp_swap hpair) hLY (isBivariateLipschitz_comp_swap hLip) t

end ExpEntropy

/-! ### 4. Theorem 3.6 (`thm:exp-main`) and Corollary 3.7 (`cor:exp-gauge`) -/

section ExponentialTheorem

variable {X Y : Type*}

private lemma abs_log_le_mul_abs_sub_one {B A : ℝ} (hB1 : 1 ≤ B) (hA : B⁻¹ ≤ A) :
    |Real.log A| ≤ B * |A - 1| := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hA_pos : 0 < A := (inv_pos.mpr hB_pos).trans_le hA
  rcases le_or_gt 1 A with h1A | hA1
  · rw [abs_of_nonneg (Real.log_nonneg h1A), abs_of_nonneg (sub_nonneg.mpr h1A)]
    calc Real.log A
        ≤ A - 1 := Real.log_le_sub_one_of_pos hA_pos
      _ = 1 * (A - 1) := (one_mul _).symm
      _ ≤ B * (A - 1) := mul_le_mul_of_nonneg_right hB1 (sub_nonneg.mpr h1A)
  · have hlog_nonpos : Real.log A ≤ 0 := Real.log_nonpos hA_pos.le hA1.le
    have hinv_le : A⁻¹ ≤ B := by
      have h := inv_anti₀ (inv_pos.mpr hB_pos) hA
      rwa [inv_inv] at h
    rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv, abs_of_neg (sub_neg.mpr hA1), neg_sub]
    calc Real.log A⁻¹
        ≤ A⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hA_pos)
      _ = A⁻¹ * (1 - A) := by field_simp [hA_pos.ne']
      _ ≤ B * (1 - A) := mul_le_mul_of_nonneg_right hinv_le (sub_nonneg.mpr hA1.le)

private lemma osc_sinkhornOpY_empirical_sub_le [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n) (y : Fin n → Y) :
    osc (fun x ↦ sinkhornOpY c ε (empiricalMeasure y) g x - sinkhornOpY c ε ν g x) ≤
      2 * ε * expEnvBound c ε *
        ProbabilityTheory.empiricalSupDiscrepancy ν
          ((⇑) '' normSectionClassY c hc ε ν g) y := by
  have hprob_emp : IsProbabilityMeasure (empiricalMeasure y) :=
    isProbabilityMeasure_empiricalMeasure hn y
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty Y := ⟨y ⟨0, hn⟩⟩
  have hB1 : 1 ≤ expEnvBound c ε := one_le_expEnvBound c hε
  have hBpos : 0 < expEnvBound c ε := expEnvBound_pos c ε
  obtain ⟨Bg, hBg⟩ := exists_abs_le_of_continuous g
  have hbdd_sup : BddAbove ((fun r : Y → ℝ ↦
      |ProbabilityTheory.empiricalExpectation y r - ∫ z, r z ∂ν|) ''
        ((⇑) '' normSectionClassY c hc ε ν g)) := by
    refine ProbabilityTheory.bddAbove_empiricalSupDiscrepancy_of_osc ν ?_ (B := expEnvBound c ε)
      ?_ y
    · rintro _ ⟨r, _, rfl⟩
      exact r.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace r)
    · rintro _ ⟨r, hr, rfl⟩ a b
      rw [mem_normSectionClassY_iff] at hr
      obtain ⟨w, rfl⟩ := hr
      rw [normSectionContinuousY_apply, normSectionContinuousY_apply]
      have ha := normSectionY_mem_Icc μ ν hc hε hpair w a
      have hb := normSectionY_mem_Icc μ ν hc hε hpair w b
      have ha0 : 0 ≤ normSectionY c ε ν g w a := (inv_pos.mpr hBpos).le.trans ha.1
      have hb0 : 0 ≤ normSectionY c ε ν g w b := (inv_pos.mpr hBpos).le.trans hb.1
      exact abs_le.mpr ⟨by linarith [ha0, hb.2], by linarith [ha.2, hb0]⟩
  have hpt : ∀ x : X, |sinkhornOpY c ε (empiricalMeasure y) g x - sinkhornOpY c ε ν g x| ≤
      ε * expEnvBound c ε *
        ProbabilityTheory.empiricalSupDiscrepancy ν
          ((⇑) '' normSectionClassY c hc ε ν g) y := fun x ↦ by
    have hpos_pop : 0 < ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν :=
      integral_exp_sub_div_pos ν hc hε g.continuous.measurable hBg x
    have hpos_emp : 0 < ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂empiricalMeasure y :=
      integral_exp_sub_div_pos (empiricalMeasure y) hc hε g.continuous.measurable hBg x
    have hcoe : (normSectionContinuousY c hc ε ν g x : Y → ℝ) = normSectionY c ε ν g x :=
      funext fun z ↦ normSectionContinuousY_apply c hc ε ν g x z
    set A := ∫ z, normSectionY c ε ν g x z ∂empiricalMeasure y
    have hA_eq : A = (∫ z, Real.exp ((g z - c (x, z)) / ε) ∂empiricalMeasure y) /
        ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν := by
      simp only [A, normSectionY_def, div_eq_mul_inv, integral_mul_const]
    have hdiff_eq : sinkhornOpY c ε (empiricalMeasure y) g x - sinkhornOpY c ε ν g x =
        -ε * Real.log A := by
      rw [sinkhornOpY_def, sinkhornOpY_def, hA_eq, Real.log_div hpos_emp.ne' hpos_pop.ne']
      ring
    have hA_ge : (expEnvBound c ε)⁻¹ ≤ A := by
      have hint_r : Integrable (normSectionY c ε ν g x) (empiricalMeasure y) := by
        rw [← hcoe]
        exact (normSectionContinuousY c hc ε ν g x).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc (expEnvBound c ε)⁻¹
          = ∫ _ : Y, (expEnvBound c ε)⁻¹ ∂empiricalMeasure y := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ z, normSectionY c ε ν g x z ∂empiricalMeasure y :=
            integral_mono (integrable_const _) hint_r fun z ↦
              (normSectionY_mem_Icc μ ν hc hε hpair x z).1
    have hlog_le : |Real.log A| ≤ expEnvBound c ε * |A - 1| :=
      abs_log_le_mul_abs_sub_one hB1 hA_ge
    have hA_emp : A - 1 =
        ProbabilityTheory.empiricalExpectation y (normSectionContinuousY c hc ε ν g x) -
          ∫ z, (normSectionContinuousY c hc ε ν g x) z ∂ν := by
      rw [hcoe, ← integral_empiricalMeasure y (normSectionY c ε ν g x),
        integral_normSectionY ν hc hε g x]
    have hmem : (normSectionContinuousY c hc ε ν g x : Y → ℝ) ∈
        (⇑) '' normSectionClassY c hc ε ν g :=
      Set.mem_image_of_mem _ (by rw [mem_normSectionClassY_iff]; exact ⟨x, rfl⟩)
    have hdev : |A - 1| ≤
        ProbabilityTheory.empiricalSupDiscrepancy ν
          ((⇑) '' normSectionClassY c hc ε ν g) y := by
      rw [hA_emp]
      exact ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd_sup hmem
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hε]
    calc ε * |Real.log A|
        ≤ ε * (expEnvBound c ε * |A - 1|) := mul_le_mul_of_nonneg_left hlog_le hε.le
      _ ≤ ε * (expEnvBound c ε * ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' normSectionClassY c hc ε ν g) y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdev hBpos.le) hε.le
      _ = ε * expEnvBound c ε * ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' normSectionClassY c hc ε ν g) y := by ring
  refine osc_le_of_sub_le fun x x' ↦ ?_
  have hx := (le_abs_self _).trans (hpt x)
  have hx' := (neg_le_abs _).trans (hpt x')
  linarith

private lemma dist_schrodingerPair_fst_le_of_sup_dev [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y)
    {fhat : C(X, ℝ)} {ghat : C(Y, ℝ)}
    (hemp : IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) fhat ghat) :
    dist (Submodule.Quotient.mk (p := constSubmodule X) fhat)
        (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
      (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
        (contractionFactor c ε *
            ProbabilityTheory.empiricalSupDiscrepancy μ
              ((⇑) '' normSectionClassX c hc ε μ f) x +
          ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' normSectionClassY c hc ε ν g) y) := by
  have : Nonempty X := ⟨x ⟨0, hn⟩⟩
  have : Nonempty Y := ⟨y ⟨0, hn⟩⟩
  have hprob_x : IsProbabilityMeasure (empiricalMeasure x) :=
    isProbabilityMeasure_empiricalMeasure hn x
  have hprob_y : IsProbabilityMeasure (empiricalMeasure y) :=
    isProbabilityMeasure_empiricalMeasure hn y
  obtain ⟨Bf, hBf⟩ := exists_abs_le_of_continuous f
  obtain ⟨Bg, hBg⟩ := exists_abs_le_of_continuous g
  obtain ⟨Bfhat, hBfhat⟩ := exists_abs_le_of_continuous fhat
  obtain ⟨Bghat, hBghat⟩ := exists_abs_le_of_continuous ghat
  let gtilde : C(Y, ℝ) := ⟨sinkhornOpX c ε (empiricalMeasure x) f,
    continuous_sinkhornOpX (empiricalMeasure x) hc hε f.continuous.measurable hBf⟩
  obtain ⟨Bgtilde, hBgtilde⟩ := exists_abs_le_of_continuous gtilde
  let d₁ : C(X, ℝ) := ⟨fun w ↦ sinkhornOpY c ε (empiricalMeasure y) ghat w -
      sinkhornOpY c ε (empiricalMeasure y) gtilde w,
    (continuous_sinkhornOpY (empiricalMeasure y) hc hε ghat.continuous.measurable hBghat).sub
      (continuous_sinkhornOpY (empiricalMeasure y) hc hε gtilde.continuous.measurable hBgtilde)⟩
  let d₂ : C(X, ℝ) := ⟨fun w ↦ sinkhornOpY c ε (empiricalMeasure y) gtilde w -
      sinkhornOpY c ε (empiricalMeasure y) g w,
    (continuous_sinkhornOpY (empiricalMeasure y) hc hε gtilde.continuous.measurable hBgtilde).sub
      (continuous_sinkhornOpY (empiricalMeasure y) hc hε g.continuous.measurable hBg)⟩
  let d₃ : C(X, ℝ) := ⟨fun w ↦ sinkhornOpY c ε (empiricalMeasure y) g w -
      sinkhornOpY c ε ν g w,
    (continuous_sinkhornOpY (empiricalMeasure y) hc hε g.continuous.measurable hBg).sub
      (continuous_sinkhornOpY ν hc hε g.continuous.measurable hBg)⟩
  have hpair' := isSchrodingerPair_iff.mp hpair
  have hemp' := isSchrodingerPair_iff.mp hemp
  have htau_nn : 0 ≤ contractionFactor c ε := contractionFactor_nonneg c hε
  have hd₁_osc : osc d₁ ≤
      contractionFactor c ε ^ 2 * osc (fun w ↦ fhat w - f w) := by
    have hstep1 : osc d₁ ≤ contractionFactor c ε * osc (fun z ↦ ghat z - gtilde z) := by
      rw [contractionFactor_def]
      exact osc_sinkhornOpY_sub_le_tanh (empiricalMeasure y) hc hε
        ghat.continuous.measurable gtilde.continuous.measurable hBghat hBgtilde
    have hstep2 : osc (fun z ↦ ghat z - gtilde z) ≤
        contractionFactor c ε * osc (fun w ↦ fhat w - f w) := by
      have heq : (fun z ↦ ghat z - gtilde z) =
          fun z ↦ sinkhornOpX c ε (empiricalMeasure x) fhat z -
            sinkhornOpX c ε (empiricalMeasure x) f z :=
        funext fun z ↦ by rw [hemp'.2 z]; rfl
      rw [heq, contractionFactor_def]
      exact osc_sinkhornOpX_sub_le_tanh (empiricalMeasure x) hc hε
        fhat.continuous.measurable f.continuous.measurable hBfhat hBf
    calc osc d₁
        ≤ contractionFactor c ε * osc (fun z ↦ ghat z - gtilde z) := hstep1
      _ ≤ contractionFactor c ε * (contractionFactor c ε * osc (fun w ↦ fhat w - f w)) :=
          mul_le_mul_of_nonneg_left hstep2 htau_nn
      _ = contractionFactor c ε ^ 2 * osc (fun w ↦ fhat w - f w) := by ring
  have hd₂_osc : osc d₂ ≤
      contractionFactor c ε * (2 * ε * expEnvBound c ε *
        ProbabilityTheory.empiricalSupDiscrepancy μ
          ((⇑) '' normSectionClassX c hc ε μ f) x) := by
    have hstep1 : osc d₂ ≤ contractionFactor c ε * osc (fun z ↦ gtilde z - g z) := by
      rw [contractionFactor_def]
      exact osc_sinkhornOpY_sub_le_tanh (empiricalMeasure y) hc hε
        gtilde.continuous.measurable g.continuous.measurable hBgtilde hBg
    have hstep2 : osc (fun z ↦ gtilde z - g z) ≤
        2 * ε * expEnvBound c ε *
          ProbabilityTheory.empiricalSupDiscrepancy μ
            ((⇑) '' normSectionClassX c hc ε μ f) x := by
      have heq : (fun z ↦ gtilde z - g z) =
          fun z ↦ sinkhornOpY (c ∘ Prod.swap) ε (empiricalMeasure x) f z -
            sinkhornOpY (c ∘ Prod.swap) ε μ f z :=
        funext fun z ↦ by
          change sinkhornOpX c ε (empiricalMeasure x) f z - g z = _
          rw [hpair'.2 z, sinkhornOpX_def, sinkhornOpX_def, sinkhornOpY_def, sinkhornOpY_def]
          rfl
      rw [heq, normSectionClassX_eq_swap, ← expEnvBound_comp_swap]
      exact osc_sinkhornOpY_empirical_sub_le ν μ (hc.comp continuous_swap) hε
        (isSchrodingerPair_comp_swap hpair) hn x
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 htau_nn)
  have hd₃_osc : osc d₃ ≤
      2 * ε * expEnvBound c ε *
        ProbabilityTheory.empiricalSupDiscrepancy ν
          ((⇑) '' normSectionClassY c hc ε ν g) y :=
    osc_sinkhornOpY_empirical_sub_le μ ν hc hε hpair hn y
  have hosc_sum : osc (fun w ↦ fhat w - f w) ≤
      contractionFactor c ε ^ 2 * osc (fun w ↦ fhat w - f w) +
        2 * ε * expEnvBound c ε *
          (contractionFactor c ε *
              ProbabilityTheory.empiricalSupDiscrepancy μ
                ((⇑) '' normSectionClassX c hc ε μ f) x +
            ProbabilityTheory.empiricalSupDiscrepancy ν
              ((⇑) '' normSectionClassY c hc ε ν g) y) := by
    have htel : ∀ w : X, fhat w - f w = d₁ w + d₂ w + d₃ w := fun w ↦ by
      change fhat w - f w =
        (sinkhornOpY c ε (empiricalMeasure y) ghat w -
          sinkhornOpY c ε (empiricalMeasure y) gtilde w) +
        (sinkhornOpY c ε (empiricalMeasure y) gtilde w -
          sinkhornOpY c ε (empiricalMeasure y) g w) +
        (sinkhornOpY c ε (empiricalMeasure y) g w - sinkhornOpY c ε ν g w)
      rw [hemp'.1 w, hpair'.1 w]
      ring
    have htri : osc (fun w ↦ fhat w - f w) ≤ osc d₁ + osc d₂ + osc d₃ := by
      refine osc_le_of_sub_le fun w w' ↦ ?_
      have h1 := sub_le_osc (isCompact_range d₁.continuous).bddBelow
        (isCompact_range d₁.continuous).bddAbove w w'
      have h2 := sub_le_osc (isCompact_range d₂.continuous).bddBelow
        (isCompact_range d₂.continuous).bddAbove w w'
      have h3 := sub_le_osc (isCompact_range d₃.continuous).bddBelow
        (isCompact_range d₃.continuous).bddAbove w w'
      rw [htel w, htel w']
      linarith
    calc osc (fun w ↦ fhat w - f w)
        ≤ osc d₁ + osc d₂ + osc d₃ := htri
      _ ≤ contractionFactor c ε ^ 2 * osc (fun w ↦ fhat w - f w) +
            contractionFactor c ε * (2 * ε * expEnvBound c ε *
              ProbabilityTheory.empiricalSupDiscrepancy μ
                ((⇑) '' normSectionClassX c hc ε μ f) x) +
            2 * ε * expEnvBound c ε *
              ProbabilityTheory.empiricalSupDiscrepancy ν
                ((⇑) '' normSectionClassY c hc ε ν g) y :=
          add_le_add (add_le_add hd₁_osc hd₂_osc) hd₃_osc
      _ = contractionFactor c ε ^ 2 * osc (fun w ↦ fhat w - f w) +
            2 * ε * expEnvBound c ε *
              (contractionFactor c ε *
                  ProbabilityTheory.empiricalSupDiscrepancy μ
                    ((⇑) '' normSectionClassX c hc ε μ f) x +
                ProbabilityTheory.empiricalSupDiscrepancy ν
                  ((⇑) '' normSectionClassY c hc ε ν g) y) := by ring
  have h1_sub : 0 < 1 - contractionFactor c ε ^ 2 := one_sub_contractionFactor_sq_pos c ε
  rw [dist_mkQ_eq_half_osc]
  have hcoe : osc (fhat - f) = osc (fun w ↦ fhat w - f w) := rfl
  rw [hcoe, div_le_iff₀ zero_lt_two]
  have hrew : (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
      (contractionFactor c ε *
          ProbabilityTheory.empiricalSupDiscrepancy μ
            ((⇑) '' normSectionClassX c hc ε μ f) x +
        ProbabilityTheory.empiricalSupDiscrepancy ν
          ((⇑) '' normSectionClassY c hc ε ν g) y) * 2 =
      (2 * ε * expEnvBound c ε *
        (contractionFactor c ε *
            ProbabilityTheory.empiricalSupDiscrepancy μ
              ((⇑) '' normSectionClassX c hc ε μ f) x +
          ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' normSectionClassY c hc ε ν g) y)) /
      (1 - contractionFactor c ε ^ 2) := by ring
  rw [hrew, le_div_iff₀ h1_sub]
  linarith

/-- Deterministic empirical perturbation bound: for any samples `x : Fin n → X`, `y : Fin n → Y`
(`n > 0`) and any empirical Schrödinger pair `(fhat, ghat)`, the quotient errors `d_∞([fhat], [f])`
and `d_∞([ghat], [g])` are bounded by the empirical supremum discrepancies on `R_{μ,ε}` and
`R_{ν,ε}`. -/
theorem dist_schrodingerPair_le_of_sup_dev [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y)
    {fhat : C(X, ℝ)} {ghat : C(Y, ℝ)}
    (hemp : IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) fhat ghat) :
    dist (Submodule.Quotient.mk (p := constSubmodule X) fhat)
        (Submodule.Quotient.mk (p := constSubmodule X) f) ≤
      (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
        (contractionFactor c ε *
            ProbabilityTheory.empiricalSupDiscrepancy μ
              ((⇑) '' normSectionClassX c hc ε μ f) x +
          ProbabilityTheory.empiricalSupDiscrepancy ν
            ((⇑) '' normSectionClassY c hc ε ν g) y) ∧
    dist (Submodule.Quotient.mk (p := constSubmodule Y) ghat)
        (Submodule.Quotient.mk (p := constSubmodule Y) g) ≤
      (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
        (contractionFactor c ε *
            ProbabilityTheory.empiricalSupDiscrepancy ν
              ((⇑) '' normSectionClassY c hc ε ν g) y +
          ProbabilityTheory.empiricalSupDiscrepancy μ
            ((⇑) '' normSectionClassX c hc ε μ f) x) := by
  refine ⟨dist_schrodingerPair_fst_le_of_sup_dev μ ν hc hε hpair hn x y hemp, ?_⟩
  have hswap := dist_schrodingerPair_fst_le_of_sup_dev ν μ (hc.comp continuous_swap) hε
    (isSchrodingerPair_comp_swap hpair) hn y x (isSchrodingerPair_comp_swap hemp)
  have hclassX : normSectionClassX (c ∘ Prod.swap) (hc.comp continuous_swap) ε ν g =
      normSectionClassY c hc ε ν g := by
    ext h
    simp only [mem_normSectionClassX_iff, mem_normSectionClassY_iff]
    refine exists_congr fun w ↦ ?_
    have heq : normSectionContinuousX (c ∘ Prod.swap) (hc.comp continuous_swap) ε ν g w =
        normSectionContinuousY c hc ε ν g w := by
      ext z
      rw [normSectionContinuousX_apply, normSectionContinuousY_apply,
        normSectionX_def, normSectionY_def]
      rfl
    rw [heq]
  rw [expEnvBound_comp_swap, contractionFactor_comp_swap, hclassX,
    ← normSectionClassX_eq_swap] at hswap
  exact hswap

/-- Right-marginal statistical error term
`q_{ν,n}(δ) := (C_D / √n) * (Γ_{ν,ε} + B_ε * √(log (4 / δ)))`. -/
def expStatErrorY [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) (δ : ℝ) (n : ℕ) : ℝ :=
  (dudleyConst / √(n : ℝ)) *
    (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound c ε)
      (normSectionClassY c hc ε ν g) + expEnvBound c ε * √(Real.log (4 / δ)))

/-- Definitional expansion of `expStatErrorY`. -/
theorem expStatErrorY_def [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) (δ : ℝ) (n : ℕ) :
    expStatErrorY c hc ε ν g δ n =
      (dudleyConst / √(n : ℝ)) *
        (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound c ε)
          (normSectionClassY c hc ε ν g) + expEnvBound c ε * √(Real.log (4 / δ))) := by
  rfl

/-- Left-marginal statistical error term
`q_{μ,n}(δ) := (C_D / √n) * (Γ_{μ,ε} + B_ε * √(log (4 / δ)))`. -/
def expStatErrorX [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (δ : ℝ) (n : ℕ) : ℝ :=
  (dudleyConst / √(n : ℝ)) *
    (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound c ε)
      (normSectionClassX c hc ε μ f) + expEnvBound c ε * √(Real.log (4 / δ)))

/-- Definitional expansion of `expStatErrorX`. -/
theorem expStatErrorX_def [MetricSpace X] [CompactSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (δ : ℝ) (n : ℕ) :
    expStatErrorX c hc ε μ f δ n =
      (dudleyConst / √(n : ℝ)) *
        (ProbabilityTheory.absDudleyEntropyIntegral (expEnvBound c ε)
          (normSectionClassX c hc ε μ f) + expEnvBound c ε * √(Real.log (4 / δ))) := by
  rfl

private lemma exp_rate_event_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hass : MetricEntropyAssumption μ ν c hc ε f g LX LY)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        ({x : Fin n → X |
            ProbabilityTheory.empiricalSupDiscrepancy μ
              ((⇑) '' normSectionClassX c hc ε μ f) x ≤ expStatErrorX c hc ε μ f δ n} ×ˢ
          {y : Fin n → Y |
            ProbabilityTheory.empiricalSupDiscrepancy ν
              ((⇑) '' normSectionClassY c hc ε ν g) y ≤ expStatErrorY c hc ε ν g δ n}) := by
  obtain ⟨_, _, _, hcovY, hintY, hcovX, hintX⟩ := metricEntropyAssumption_iff.mp hass
  have hBpos : 0 < expEnvBound c ε := expEnvBound_pos c ε
  have hδ2_pos : 0 < δ / 2 := half_pos hδ
  have hδ2_lt : δ / 2 < 1 := by linarith
  have hdiv4 : 2 / (δ / 2) = 4 / δ := by ring
  have hrangeX : ∀ h ∈ normSectionClassX c hc ε μ f, ∀ z : X,
      h z ∈ Set.Icc 0 (expEnvBound c ε) := by
    intro h hh z
    rw [mem_normSectionClassX_iff] at hh
    obtain ⟨w, rfl⟩ := hh
    rw [normSectionContinuousX_apply]
    have hm := normSectionX_mem_Icc μ ν hc hε hpair w z
    exact ⟨(inv_pos.mpr hBpos).le.trans hm.1, hm.2⟩
  have hrangeY : ∀ h ∈ normSectionClassY c hc ε ν g, ∀ z : Y,
      h z ∈ Set.Icc 0 (expEnvBound c ε) := by
    intro h hh z
    rw [mem_normSectionClassY_iff] at hh
    obtain ⟨w, rfl⟩ := hh
    rw [normSectionContinuousY_apply]
    have hm := normSectionY_mem_Icc μ ν hc hε hpair w z
    exact ⟨(inv_pos.mpr hBpos).le.trans hm.1, hm.2⟩
  have hprobX :=
    empirical_process_sup_bound μ hn hBpos hrangeX hcovX hintX hδ2_pos hδ2_lt
  have hprobY :=
    empirical_process_sup_bound ν hn hBpos hrangeY hcovY hintY hδ2_pos hδ2_lt
  rw [hdiv4, ← expStatErrorX_def] at hprobX
  rw [hdiv4, ← expStatErrorY_def] at hprobY
  rw [measureReal_prod_prod]
  have h1_nn : 0 ≤ 1 - δ / 2 := by linarith
  calc 1 - δ
      ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → X |
            ProbabilityTheory.empiricalSupDiscrepancy μ
              ((⇑) '' normSectionClassX c hc ε μ f) x ≤ expStatErrorX c hc ε μ f δ n} *
        (Measure.pi fun _ : Fin n ↦ ν).real
          {y : Fin n → Y |
            ProbabilityTheory.empiricalSupDiscrepancy ν
              ((⇑) '' normSectionClassY c hc ε ν g) y ≤ expStatErrorY c hc ε ν g δ n} :=
        mul_le_mul hprobX hprobY h1_nn (h1_nn.trans hprobX)

/-- High-probability quotient-norm convergence rate for the left Sinkhorn potential: under
`IsSchrodingerPair c ε μ ν f g` and `MetricEntropyAssumption μ ν c hc ε f g LX LY`, for any
empirical Schrödinger pair selectors `(fhat, ghat)` and `δ ∈ (0, 1)`, with probability at least
`1 - δ` under `μ^⊗n ⊗ ν^⊗n`,
`d_∞([fhat], [f]) ≤ (ε * B_ε / (1 - τ_ε^2)) * (τ_ε * q_{μ,n}(δ) + q_{ν,n}(δ))`. -/
theorem exp_rate_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hass : MetricEntropyAssumption μ ν c hc ε f g LX LY)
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
            (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
              (contractionFactor c ε * expStatErrorX c hc ε μ f δ n +
                expStatErrorY c hc ε ν g δ n)} := by
  refine (exp_rate_event_bound μ ν hc hε hpair hass hn hδ hδ1).trans (measureReal_mono ?_)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have : Nonempty X := ⟨x ⟨0, hn⟩⟩
  have : Nonempty Y := ⟨y ⟨0, hn⟩⟩
  have htau_nn : 0 ≤ contractionFactor c ε := contractionFactor_nonneg c hε
  have hcoef_pos : 0 < ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2) :=
    div_pos (mul_pos hε (expEnvBound_pos c ε)) (one_sub_contractionFactor_sq_pos c ε)
  have hdet :=
    (dist_schrodingerPair_le_of_sup_dev μ ν hc hε hpair hn x y (hemp x y)).1
  exact hdet.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hx htau_nn) hy) hcoef_pos.le)

/-- High-probability quotient-norm convergence rate for the right Sinkhorn potential: under
`IsSchrodingerPair c ε μ ν f g` and `MetricEntropyAssumption μ ν c hc ε f g LX LY`,
`d_∞([ghat], [g]) ≤ (ε * B_ε / (1 - τ_ε^2)) * (τ_ε * q_{ν,n}(δ) + q_{μ,n}(δ))` holds with
probability at least `1 - δ` under `μ^⊗n ⊗ ν^⊗n`. -/
theorem exp_rate_bound_right [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hass : MetricEntropyAssumption μ ν c hc ε f g LX LY)
    {n : ℕ} (hn : 0 < n)
    (fhat : (Fin n → X) → (Fin n → Y) → C(X, ℝ))
    (ghat : (Fin n → X) → (Fin n → Y) → C(Y, ℝ))
    (hemp : ∀ x y,
      IsSchrodingerPair c ε (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {p : (Fin n → X) × (Fin n → Y) |
          dist (Submodule.Quotient.mk (p := constSubmodule Y) (ghat p.1 p.2))
              (Submodule.Quotient.mk (p := constSubmodule Y) g) ≤
            (ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
              (contractionFactor c ε * expStatErrorY c hc ε ν g δ n +
                expStatErrorX c hc ε μ f δ n)} := by
  refine (exp_rate_event_bound μ ν hc hε hpair hass hn hδ hδ1).trans (measureReal_mono ?_)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have : Nonempty X := ⟨x ⟨0, hn⟩⟩
  have : Nonempty Y := ⟨y ⟨0, hn⟩⟩
  have htau_nn : 0 ≤ contractionFactor c ε := contractionFactor_nonneg c hε
  have hcoef_pos : 0 < ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2) :=
    div_pos (mul_pos hε (expEnvBound_pos c ε)) (one_sub_contractionFactor_sq_pos c ε)
  have hdet :=
    (dist_schrodingerPair_le_of_sup_dev μ ν hc hε hpair hn x y (hemp x y)).2
  exact hdet.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hy htau_nn) hx) hcoef_pos.le)

/-- Fixing an anchor point `x₀ : X`, with probability at least `1 - δ` under `μ^⊗n ⊗ ν^⊗n`,
the uniform supremum error of the zero-anchored potential
`anchorAt x₀ (fhat p.1 p.2) - anchorAt x₀ f` is bounded by twice the quotient error bound. -/
theorem exp_gauge_rate_bound [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hpair : IsSchrodingerPair c ε μ ν f g)
    {LX LY : ℝ} (hass : MetricEntropyAssumption μ ν c hc ε f g LX LY)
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
              2 * ((ε * expEnvBound c ε / (1 - contractionFactor c ε ^ 2)) *
                (contractionFactor c ε * expStatErrorX c hc ε μ f δ n +
                  expStatErrorY c hc ε ν g δ n))} := by
  have : Nonempty X := ⟨x₀⟩
  refine (exp_rate_bound μ ν hc hε hpair hass hn fhat ghat hemp hδ hδ1).trans
    (measureReal_mono fun p hp x ↦ ?_)
  exact (abs_anchorAt_sub_le_two_mul_dist x₀ (fhat p.1 p.2) f x).trans
    (mul_le_mul_of_nonneg_left hp zero_le_two)

end ExponentialTheorem

end Papers.arxiv_2608_29152
