module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Local Chart and Taylor Bounds for Smooth $f$-Divergence Density Fusion

Formalizes the local chart setup, weighted $L^\infty$ chart norm, local Taylor bounds for
smooth $f$-divergence generators, and Lemma `\label{lem:chart}` of Ratan Bahadur Thapa,
"Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `ProbDensity`: predicate characterizing a strictly positive probability density `p` on `(Ω, μ)`.
- `pInfNorm`, `PInfBounded`, `PInfLittleO2`: weighted $L^\infty$ chart norm `‖q‖_{p,∞} = ‖q / p‖_∞`
  and `o(ε^2)` asymptotic remainder predicate.
- `LocalChartPerturbation`: second-order local density expansion around `p` in `‖·‖_{p,∞}`.
- `SmoothDivergenceGen`: predicate characterizing a convex $f$-divergence generator `f` that is
  $C^3$ near `1` with `f 1 = 0`, `f' 1 = 0`, and `f'' 1 > 0`.
- `taylor_bounds_at_one`: uniform cubic remainder bound for `f(1 + z)` and quadratic remainder
  bound for `f'(1 + z)` near `z = 0`.
- `lem_chart`: positivity, uniform two-sided comparability with `p`, and uniform convergence of
  endpoint-to-segment likelihood ratios to `1`.

## Source correspondence

- Section 4 setup (lines 147–190): `ProbDensity`, `pInfNorm`, `LocalChartPerturbation`,
  `SmoothDivergenceGen`, `fDiv`, `leadingRoot`, `tauCoeff`, `firstOrderMerge`, `secondOrderMerge`.
- `\label{lem:chart}` (Section 4, lines 191–198): `lem_chart`.
- Appendix A.1 Taylor formulas (lines 786–790, 909–928): `taylor_bounds_at_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics

public section

/-- A strictly positive probability density `p` on `(Ω, μ)`. -/
def ProbDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) : Prop :=
  Measurable p ∧ (∀ ω, 0 < p ω) ∧ Integrable p μ ∧ ∫ ω, p ω ∂μ = 1

theorem probDensity_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    ProbDensity μ p ↔
      Measurable p ∧ (∀ ω, 0 < p ω) ∧ Integrable p μ ∧ ∫ ω, p ω ∂μ = 1 := by
  unfold ProbDensity; rfl

/-- Weighted $L^\infty$ chart norm `‖q‖_{p,∞} = ‖q / p‖_{L^\infty(μ)}`. -/
noncomputable def pInfNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ) : ℝ :=
  (eLpNorm (fun ω ↦ q ω / p ω) ⊤ μ).toReal

/-- Unapplied definition lemma for `pInfNorm`. -/
theorem pInfNorm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) :
    pInfNorm μ p q = (eLpNorm (fun ω ↦ q ω / p ω) ⊤ μ).toReal := by
  unfold pInfNorm; rfl

/-- `q` is measurable and `q / p ∈ L^\infty(μ)`. -/
def PInfBounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) : Prop :=
  Measurable q ∧ MemLp (fun ω ↦ q ω / p ω) ⊤ μ

theorem pInfBounded_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) :
    PInfBounded μ p q ↔ Measurable q ∧ MemLp (fun ω ↦ q ω / p ω) ⊤ μ := by
  unfold PInfBounded; rfl

/-- `r ε` is `o(ε^2)` in `‖·‖_{p,∞}` as `ε → 0`. -/
def PInfLittleO2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ)
    (r : ℝ → Ω → ℝ) : Prop :=
  (∀ᶠ ε in 𝓝 (0 : ℝ), PInfBounded μ p (r ε)) ∧
    (fun ε ↦ pInfNorm μ p (r ε)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2)

theorem pInfLittleO2_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ)
    (r : ℝ → Ω → ℝ) :
    PInfLittleO2 μ p r ↔
      (∀ᶠ ε in 𝓝 (0 : ℝ), PInfBounded μ p (r ε)) ∧
        (fun ε ↦ pInfNorm μ p (r ε)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  unfold PInfLittleO2; rfl

/-- Local second-order density family `fam ε = p + ε h + ε^2 B + o(ε^2)` in `‖·‖_{p,∞}`. -/
def LocalChartPerturbation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ)
    (h B : Ω → ℝ) (fam : ℝ → Ω → ℝ) : Prop :=
  PInfBounded μ p h ∧ PInfBounded μ p B ∧
    (∫ ω, h ω ∂μ = 0) ∧ (∫ ω, B ω ∂μ = 0) ∧
    (∀ ε, Measurable (fam ε)) ∧
    PInfLittleO2 μ p (fun ε ω ↦ fam ε ω - (p ω + ε * h ω + ε ^ 2 * B ω))

theorem localChartPerturbation_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ)
    (h B : Ω → ℝ) (fam : ℝ → Ω → ℝ) :
    LocalChartPerturbation μ p h B fam ↔
      PInfBounded μ p h ∧ PInfBounded μ p B ∧
        (∫ ω, h ω ∂μ = 0) ∧ (∫ ω, B ω ∂μ = 0) ∧
        (∀ ε, Measurable (fam ε)) ∧
        PInfLittleO2 μ p (fun ε ω ↦ fam ε ω - (p ω + ε * h ω + ε ^ 2 * B ω)) := by
  unfold LocalChartPerturbation; rfl

/-- Smooth normalized $f$-divergence generator: convex on `(0, ∞)`, $C^3$ at `1`, with
`f(1) = f'(1) = 0` and `f''(1) > 0`. -/
def SmoothDivergenceGen (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ioi 0) f ∧ ContDiffAt ℝ 3 f 1 ∧
    f 1 = 0 ∧ deriv f 1 = 0 ∧ 0 < deriv (deriv f) 1

theorem smoothDivergenceGen_iff (f : ℝ → ℝ) :
    SmoothDivergenceGen f ↔
      ConvexOn ℝ (Ioi 0) f ∧ ContDiffAt ℝ 3 f 1 ∧
        f 1 = 0 ∧ deriv f 1 = 0 ∧ 0 < deriv (deriv f) 1 := by
  unfold SmoothDivergenceGen; rfl

/-- $f$-divergence `D_f(r ‖ q) = ∫ q · f(r / q) dμ`. -/
noncomputable def fDiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (r q : Ω → ℝ) : ℝ :=
  ∫ ω, q ω * f (r ω / q ω) ∂μ

/-- Unapplied definition lemma for `fDiv`. -/
theorem fDiv_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (r q : Ω → ℝ) :
    fDiv μ f r q = ∫ ω, q ω * f (r ω / q ω) ∂μ := by
  unfold fDiv; rfl

/-- Second derivative `f''(1)`. -/
noncomputable def secondDerivAtOne (f : ℝ → ℝ) : ℝ :=
  deriv (deriv f) 1

theorem secondDerivAtOne_def (f : ℝ → ℝ) :
    secondDerivAtOne f = deriv (deriv f) 1 := by
  unfold secondDerivAtOne; rfl

/-- Third derivative `f'''(1)`. -/
noncomputable def thirdDerivAtOne (f : ℝ → ℝ) : ℝ :=
  deriv (deriv (deriv f)) 1

theorem thirdDerivAtOne_def (f : ℝ → ℝ) :
    thirdDerivAtOne f = deriv (deriv (deriv f)) 1 := by
  unfold thirdDerivAtOne; rfl

/-- Quadratic coefficient `A_2 = f''(1) / 2`. -/
noncomputable def coeffA2 (f : ℝ → ℝ) : ℝ :=
  secondDerivAtOne f / 2

theorem coeffA2_def (f : ℝ → ℝ) :
    coeffA2 f = secondDerivAtOne f / 2 := by
  unfold coeffA2; rfl

/-- Cubic coefficient `A_3 = f'''(1) / 6`. -/
noncomputable def coeffA3 (f : ℝ → ℝ) : ℝ :=
  thirdDerivAtOne f / 6

theorem coeffA3_def (f : ℝ → ℝ) :
    coeffA3 f = thirdDerivAtOne f / 6 := by
  unfold coeffA3; rfl

/-- Leading balancing root `t_0 = √b / (√a + √b)` for positive weights `a, b > 0`. -/
noncomputable def leadingRoot (a b : ℝ) : ℝ :=
  Real.sqrt b / (Real.sqrt a + Real.sqrt b)

/-- First-order perturbation ratio `u(ω) = h(ω) / p(ω)`. -/
noncomputable def ratioPerturb {Ω : Type*} (p h : Ω → ℝ) (ω : Ω) : ℝ :=
  h ω / p ω

theorem ratioPerturb_apply {Ω : Type*} (p h : Ω → ℝ) (ω : Ω) :
    ratioPerturb p h ω = h ω / p ω := by
  unfold ratioPerturb; rfl

/-- First-order ratio contrast `Δ(ω) = u_B(ω) - u_A(ω)`. -/
noncomputable def contrastRatio {Ω : Type*} (p hA hB : Ω → ℝ) (ω : Ω) : ℝ :=
  ratioPerturb p hB ω - ratioPerturb p hA ω

theorem contrastRatio_apply {Ω : Type*} (p hA hB : Ω → ℝ) (ω : Ω) :
    contrastRatio p hA hB ω = ratioPerturb p hB ω - ratioPerturb p hA ω := by
  unfold contrastRatio; rfl

/-- Nondegeneracy quadratic moment `J = ∫ Δ^2 p dμ`. -/
noncomputable def quadraticMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p hA hB : Ω → ℝ) : ℝ :=
  ∫ ω, (contrastRatio p hA hB ω) ^ 2 * p ω ∂μ

theorem quadraticMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p hA hB : Ω → ℝ) :
    quadraticMoment μ p hA hB = ∫ ω, (contrastRatio p hA hB ω) ^ 2 * p ω ∂μ := by
  unfold quadraticMoment; rfl

/-- Cubic contrast moment `L_3 = ∫ Δ^3 p dμ`. -/
noncomputable def cubicMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p hA hB : Ω → ℝ) : ℝ :=
  ∫ ω, (contrastRatio p hA hB ω) ^ 3 * p ω ∂μ

theorem cubicMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p hA hB : Ω → ℝ) :
    cubicMoment μ p hA hB = ∫ ω, (contrastRatio p hA hB ω) ^ 3 * p ω ∂μ := by
  unfold cubicMoment; rfl

/-- First-order balancing root shift `τ(a, b; u_A, u_B)`. -/
noncomputable def tauCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) (a b : ℝ) (hA hB : Ω → ℝ) : ℝ :=
  let t0 := leadingRoot a b
  (coeffA3 f * cubicMoment μ p hA hB * (a * t0 ^ 3 + b * (1 - t0) ^ 3)) /
    (2 * coeffA2 f * quadraticMoment μ p hA hB * (a * t0 + b * (1 - t0)))

theorem tauCoeff_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) (a b : ℝ) (hA hB : Ω → ℝ) :
    tauCoeff μ f p a b hA hB =
      let t0 := leadingRoot a b
      (coeffA3 f * cubicMoment μ p hA hB * (a * t0 ^ 3 + b * (1 - t0) ^ 3)) /
        (2 * coeffA2 f * quadraticMoment μ p hA hB * (a * t0 + b * (1 - t0))) := by
  unfold tauCoeff; rfl

/-- First-order merged density coefficient `H_{AB} = (1 - t_0) h_A + t_0 h_B`. -/
noncomputable def firstOrderMerge {Ω : Type*} (a b : ℝ) (hA hB : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - leadingRoot a b) * hA ω + leadingRoot a b * hB ω

theorem firstOrderMerge_apply {Ω : Type*} (a b : ℝ) (hA hB : Ω → ℝ) (ω : Ω) :
    firstOrderMerge a b hA hB ω = (1 - leadingRoot a b) * hA ω + leadingRoot a b * hB ω := by
  unfold firstOrderMerge; rfl

/-- Second-order merged density coefficient
`B_{AB} = (1 - t_0) B_A + t_0 B_B + τ(a, b; u_A, u_B)(h_B - h_A)`. -/
noncomputable def secondOrderMerge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) (a b : ℝ) (hA hB BA BB : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - leadingRoot a b) * BA ω + leadingRoot a b * BB ω +
    tauCoeff μ f p a b hA hB * (hB ω - hA ω)

theorem secondOrderMerge_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) (a b : ℝ) (hA hB BA BB : Ω → ℝ) (ω : Ω) :
    secondOrderMerge μ f p a b hA hB BA BB ω =
      (1 - leadingRoot a b) * BA ω + leadingRoot a b * BB ω +
        tauCoeff μ f p a b hA hB * (hB ω - hA ω) := by
  unfold secondOrderMerge; rfl

/-- Convex segment density `(1 - t) r + t s`. -/
def segmentDensity {Ω : Type*} (r s : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (1 - t) * r ω + t * s ω

@[simp]
theorem segmentDensity_apply {Ω : Type*} (r s : Ω → ℝ) (t : ℝ) (ω : Ω) :
    segmentDensity r s t ω = (1 - t) * r ω + t * s ω := by
  unfold segmentDensity; rfl

/-- Balancing equation residual `Φ_ε(t) = a D_f(r^ε ‖ p_t^ε) - b D_f(s^ε ‖ p_t^ε)`. -/
noncomputable def balancingResidual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (r s : ℝ → Ω → ℝ) (a b eps t : ℝ) : ℝ :=
  a * fDiv μ f (r eps) (segmentDensity (r eps) (s eps) t) -
    b * fDiv μ f (s eps) (segmentDensity (r eps) (s eps) t)

theorem balancingResidual_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (r s : ℝ → Ω → ℝ) (a b eps t : ℝ) :
    balancingResidual μ f r s a b eps t =
      a * fDiv μ f (r eps) (segmentDensity (r eps) (s eps) t) -
        b * fDiv μ f (s eps) (segmentDensity (r eps) (s eps) t) := by
  unfold balancingResidual; rfl

/-- Leading quadratic residual `Φ_2(t) = A_2 J (a t^2 - b (1 - t)^2)`. -/
noncomputable def quadBalancePhi2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) (a b t : ℝ) : ℝ :=
  coeffA2 f * quadraticMoment μ p hA hB * (a * t ^ 2 - b * (1 - t) ^ 2)

theorem quadBalancePhi2_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) (a b t : ℝ) :
    quadBalancePhi2 μ f p hA hB a b t =
      coeffA2 f * quadraticMoment μ p hA hB * (a * t ^ 2 - b * (1 - t) ^ 2) := by
  unfold quadBalancePhi2; rfl

/-! ### Algebraic Identities for Leading Root and Balancing Coefficients -/

lemma leadingRoot_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < leadingRoot a b := by
  unfold leadingRoot
  exact div_pos (Real.sqrt_pos.mpr hb) (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))

lemma leadingRoot_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : leadingRoot a b < 1 := by
  unfold leadingRoot
  rw [div_lt_one (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))]
  linarith [Real.sqrt_pos.mpr ha]

lemma one_sub_leadingRoot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - leadingRoot a b = Real.sqrt a / (Real.sqrt a + Real.sqrt b) := by
  unfold leadingRoot
  have hden : Real.sqrt a + Real.sqrt b ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))
  field_simp [hden]
  ring

lemma leadingRoot_sq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (leadingRoot a b) ^ 2 = b * (1 - leadingRoot a b) ^ 2 := by
  rw [one_sub_leadingRoot ha hb]
  unfold leadingRoot
  have hden : Real.sqrt a + Real.sqrt b ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))
  field_simp [hden]
  rw [Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]

lemma leadingRoot_sq_weights {GA GB : ℝ} (hGA : 0 < GA) (hGB : 0 < GB) :
    leadingRoot (GA ^ 2) (GB ^ 2) = GB / (GA + GB) := by
  unfold leadingRoot
  rw [Real.sqrt_sq (le_of_lt hGA), Real.sqrt_sq (le_of_lt hGB)]

lemma leadingRoot_rescaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    leadingRoot (c * a) (c * b) = leadingRoot a b := by
  unfold leadingRoot
  rw [Real.sqrt_mul (le_of_lt hc), Real.sqrt_mul (le_of_lt hc)]
  have hc0 : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hden : Real.sqrt a + Real.sqrt b ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))
  field_simp [hc0, hden]

lemma tauCoeff_rescaled {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA hB : Ω → ℝ) :
    tauCoeff μ f p (c * a) (c * b) hA hB = tauCoeff μ f p a b hA hB := by
  unfold tauCoeff
  dsimp only
  rw [leadingRoot_rescaled ha hb hc]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hnum : c * a * leadingRoot a b ^ 3 + c * b * (1 - leadingRoot a b) ^ 3 =
      c * (a * leadingRoot a b ^ 3 + b * (1 - leadingRoot a b) ^ 3) := by ring
  have hden : c * a * leadingRoot a b + c * b * (1 - leadingRoot a b) =
      c * (a * leadingRoot a b + b * (1 - leadingRoot a b)) := by ring
  rw [hnum, hden]
  by_cases h0 : 2 * coeffA2 f * quadraticMoment μ p hA hB *
      (a * leadingRoot a b + b * (1 - leadingRoot a b)) = 0
  · have hden0 : 2 * coeffA2 f * quadraticMoment μ p hA hB *
        (c * (a * leadingRoot a b + b * (1 - leadingRoot a b))) = 0 := by
      calc 2 * coeffA2 f * quadraticMoment μ p hA hB *
            (c * (a * leadingRoot a b + b * (1 - leadingRoot a b)))
          = c * (2 * coeffA2 f * quadraticMoment μ p hA hB *
              (a * leadingRoot a b + b * (1 - leadingRoot a b))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [h0, hden0, div_zero, div_zero]
  · field_simp [hc0, h0]

lemma quadBalancePhi2_leadingRoot {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    quadBalancePhi2 μ f p hA hB a b (leadingRoot a b) = 0 := by
  unfold quadBalancePhi2
  rw [leadingRoot_sq_eq ha hb]
  ring

lemma quadBalancePhi2_sub_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    quadBalancePhi2 μ f p hA hB a b t =
      (2 * coeffA2 f * quadraticMoment μ p hA hB *
        (a * leadingRoot a b + b * (1 - leadingRoot a b))) * (t - leadingRoot a b) +
      (coeffA2 f * quadraticMoment μ p hA hB * (a - b)) * (t - leadingRoot a b) ^ 2 := by
  unfold quadBalancePhi2
  have h0 := leadingRoot_sq_eq ha hb
  set t0 := leadingRoot a b
  have hpoly : a * t ^ 2 - b * (1 - t) ^ 2 =
      (a * t0 ^ 2 - b * (1 - t0) ^ 2) +
        2 * (a * t0 + b * (1 - t0)) * (t - t0) + (a - b) * (t - t0) ^ 2 := by ring
  rw [hpoly, h0]
  ring

/-! ### Weighted $L^\infty$ Chart Norm API -/

lemma pInfNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) :
    0 ≤ pInfNorm μ p q :=
  ENNReal.toReal_nonneg

lemma PInfBounded.ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ProbDensity μ p) (hq : PInfBounded μ p q) :
    ∀ᵐ ω ∂μ, |q ω| ≤ pInfNorm μ p q * p ω := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ q ω / p ω) μ :=
    (hq.1.div hp.1).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂μ, ‖q ω / p ω‖ₑ ≤ eLpNormEssSup (fun ω ↦ q ω / p ω) μ :=
    ae_le_eLpNormEssSup
  have hne : eLpNorm (fun ω ↦ q ω / p ω) ⊤ μ ≠ ⊤ := ne_of_lt hq.2.eLpNorm_lt_top
  filter_upwards [hae] with ω hω
  rw [← eLpNorm_exponent_top hmeas] at hω
  have h1 : |q ω / p ω| ≤ pInfNorm μ p q := by
    have h2 := ENNReal.toReal_mono hne hω
    simpa [pInfNorm, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h2
  have hpω : 0 < p ω := hp.2.1 ω
  rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω] at h1
  exact h1

lemma PInfBounded.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ProbDensity μ p) (hq : PInfBounded μ p q) :
    Integrable q μ :=
  (hp.2.2.1.const_mul (pInfNorm μ p q)).mono' hq.1.aestronglyMeasurable (hq.ae_le hp)

lemma pInfNorm_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ProbDensity μ p) (hm : Measurable q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ω ∂μ, |q ω| ≤ C * p ω) :
    pInfNorm μ p q ≤ C := by
  unfold pInfNorm
  have hmeas : AEStronglyMeasurable (fun ω ↦ q ω / p ω) μ :=
    (hm.div hp.1).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  have hae : ∀ᵐ ω ∂μ, ‖q ω / p ω‖ ≤ C := by
    filter_upwards [h] with ω hω
    have hpω : 0 < p ω := hp.2.1 ω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
    exact hω
  have hle : eLpNormEssSup (fun ω ↦ q ω / p ω) μ ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

lemma PInfBounded.of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ProbDensity μ p) (hm : Measurable q) {C : ℝ} (h : ∀ᵐ ω ∂μ, |q ω| ≤ C * p ω) :
    PInfBounded μ p q := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ q ω / p ω) μ :=
    (hm.div hp.1).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂μ, ‖q ω / p ω‖ ≤ C := by
    filter_upwards [h] with ω hω
    have hpω : 0 < p ω := hp.2.1 ω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
    exact hω
  exact ⟨hm, by
    simp [MemLp, hmeas, (eLpNormEssSup_le_of_ae_bound hae).trans_lt ENNReal.ofReal_lt_top]⟩

lemma PInfBounded.zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    PInfBounded μ p (fun _ ↦ 0) :=
  ⟨measurable_const, by simp⟩

lemma PInfBounded.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q₁ q₂ : Ω → ℝ}
    (hp : ProbDensity μ p) (h₁ : PInfBounded μ p q₁) (h₂ : PInfBounded μ p q₂) :
    PInfBounded μ p (fun ω ↦ q₁ ω + q₂ ω) := by
  refine PInfBounded.of_ae_le hp (h₁.1.add h₂.1)
    (C := pInfNorm μ p q₁ + pInfNorm μ p q₂) ?_
  filter_upwards [h₁.ae_le hp, h₂.ae_le hp] with ω hω₁ hω₂
  calc |q₁ ω + q₂ ω| ≤ |q₁ ω| + |q₂ ω| := abs_add_le _ _
    _ ≤ pInfNorm μ p q₁ * p ω + pInfNorm μ p q₂ * p ω := add_le_add hω₁ hω₂
    _ = (pInfNorm μ p q₁ + pInfNorm μ p q₂) * p ω := by ring

lemma PInfBounded.sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q₁ q₂ : Ω → ℝ}
    (hp : ProbDensity μ p) (h₁ : PInfBounded μ p q₁) (h₂ : PInfBounded μ p q₂) :
    PInfBounded μ p (fun ω ↦ q₁ ω - q₂ ω) := by
  refine PInfBounded.of_ae_le hp (h₁.1.sub h₂.1)
    (C := pInfNorm μ p q₁ + pInfNorm μ p q₂) ?_
  filter_upwards [h₁.ae_le hp, h₂.ae_le hp] with ω hω₁ hω₂
  calc |q₁ ω - q₂ ω| ≤ |q₁ ω| + |q₂ ω| := abs_sub _ _
    _ ≤ pInfNorm μ p q₁ * p ω + pInfNorm μ p q₂ * p ω := add_le_add hω₁ hω₂
    _ = (pInfNorm μ p q₁ + pInfNorm μ p q₂) * p ω := by ring

lemma PInfBounded.smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : ProbDensity μ p) (c : ℝ) (hq : PInfBounded μ p q) :
    PInfBounded μ p (fun ω ↦ c * q ω) := by
  refine PInfBounded.of_ae_le hp (measurable_const.mul hq.1)
    (C := |c| * pInfNorm μ p q) ?_
  filter_upwards [hq.ae_le hp] with ω hω
  calc |c * q ω| = |c| * |q ω| := abs_mul _ _
    _ ≤ |c| * (pInfNorm μ p q * p ω) := mul_le_mul_of_nonneg_left hω (abs_nonneg c)
    _ = |c| * pInfNorm μ p q * p ω := by ring

lemma PInfBounded.self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    (hp : ProbDensity μ p) : PInfBounded μ p p := by
  refine PInfBounded.of_ae_le hp hp.1 (C := 1) ?_
  filter_upwards with ω
  rw [abs_of_pos (hp.2.1 ω), one_mul]

lemma PInfBounded.integrable_contrast_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p hA hB : Ω → ℝ} (hp : ProbDensity μ p) (hhA : PInfBounded μ p hA)
    (hhB : PInfBounded μ p hB) :
    Integrable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 * p ω) μ := by
  set M := pInfNorm μ p hA + pInfNorm μ p hB
  have hmeas : Measurable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 * p ω) :=
    (((hhB.1.div hp.1).sub (hhA.1.div hp.1)).pow_const 2).mul hp.1
  refine (hp.2.2.1.const_mul (M ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hhA.ae_le hp, hhB.ae_le hp] with ω hωA hωB
  have hpω : 0 < p ω := hp.2.1 ω
  have hΔ : |contrastRatio p hA hB ω| ≤ M := by
    unfold contrastRatio ratioPerturb
    calc |hB ω / p ω - hA ω / p ω|
        ≤ |hB ω / p ω| + |hA ω / p ω| := abs_sub _ _
      _ ≤ pInfNorm μ p hB + pInfNorm μ p hA := by
          rw [abs_div, abs_div, abs_of_pos hpω]
          exact add_le_add ((div_le_iff₀ hpω).mpr hωB) ((div_le_iff₀ hpω).mpr hωA)
      _ = M := add_comm _ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpω, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hΔ 2) (le_of_lt hpω)

lemma PInfBounded.integrable_contrast_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p hA hB : Ω → ℝ} (hp : ProbDensity μ p) (hhA : PInfBounded μ p hA)
    (hhB : PInfBounded μ p hB) :
    Integrable (fun ω ↦ (contrastRatio p hA hB ω) ^ 3 * p ω) μ := by
  set M := pInfNorm μ p hA + pInfNorm μ p hB
  have hmeas : Measurable (fun ω ↦ (contrastRatio p hA hB ω) ^ 3 * p ω) :=
    (((hhB.1.div hp.1).sub (hhA.1.div hp.1)).pow_const 3).mul hp.1
  refine (hp.2.2.1.const_mul (M ^ 3)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hhA.ae_le hp, hhB.ae_le hp] with ω hωA hωB
  have hpω : 0 < p ω := hp.2.1 ω
  have hΔ : |contrastRatio p hA hB ω| ≤ M := by
    unfold contrastRatio ratioPerturb
    calc |hB ω / p ω - hA ω / p ω|
        ≤ |hB ω / p ω| + |hA ω / p ω| := abs_sub _ _
      _ ≤ pInfNorm μ p hB + pInfNorm μ p hA := by
          rw [abs_div, abs_div, abs_of_pos hpω]
          exact add_le_add ((div_le_iff₀ hpω).mpr hωB) ((div_le_iff₀ hpω).mpr hωA)
      _ = M := add_comm _ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpω, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hΔ 3) (le_of_lt hpω)

lemma PInfLittleO2.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    {r₁ r₂ : ℝ → Ω → ℝ} (hp : ProbDensity μ p)
    (h₁ : PInfLittleO2 μ p r₁) (h₂ : PInfLittleO2 μ p r₂) :
    PInfLittleO2 μ p (fun ε ω ↦ r₁ ε ω + r₂ ε ω) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h₁.1, h₂.1] with ε hε₁ hε₂
    exact hε₁.add hp hε₂
  · refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hc2 : 0 < c / 2 := half_pos hc
    filter_upwards [h₁.1, h₂.1, h₁.2.bound hc2, h₂.2.bound hc2] with ε hε₁ hε₂ hb₁ hb₂
    rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _)] at hb₁ hb₂ ⊢
    calc pInfNorm μ p (fun ω ↦ r₁ ε ω + r₂ ε ω)
        ≤ pInfNorm μ p (r₁ ε) + pInfNorm μ p (r₂ ε) := by
          refine pInfNorm_le_of_ae_le hp (hε₁.1.add hε₂.1)
            (add_nonneg (pInfNorm_nonneg _ _ _) (pInfNorm_nonneg _ _ _)) ?_
          filter_upwards [hε₁.ae_le hp, hε₂.ae_le hp] with ω hω₁ hω₂
          calc |r₁ ε ω + r₂ ε ω| ≤ |r₁ ε ω| + |r₂ ε ω| := abs_add_le _ _
            _ ≤ pInfNorm μ p (r₁ ε) * p ω + pInfNorm μ p (r₂ ε) * p ω :=
                add_le_add hω₁ hω₂
            _ = (pInfNorm μ p (r₁ ε) + pInfNorm μ p (r₂ ε)) * p ω := by ring
      _ ≤ c / 2 * ‖ε ^ 2‖ + c / 2 * ‖ε ^ 2‖ := add_le_add hb₁ hb₂
      _ = c * ‖ε ^ 2‖ := by ring

lemma PInfLittleO2.smul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    {r : ℝ → Ω → ℝ} (hp : ProbDensity μ p) (a : ℝ) (hr : PInfLittleO2 μ p r) :
    PInfLittleO2 μ p (fun ε ω ↦ a * r ε ω) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hr.1] with ε hε
    exact hε.smul hp a
  · refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hpos : 0 < c / (|a| + 1) := div_pos hc (by linarith [abs_nonneg a])
    filter_upwards [hr.1, hr.2.bound hpos] with ε hε hb
    rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _)] at hb ⊢
    have hle : pInfNorm μ p (fun ω ↦ a * r ε ω) ≤ |a| * pInfNorm μ p (r ε) := by
      refine pInfNorm_le_of_ae_le hp (measurable_const.mul hε.1)
        (mul_nonneg (abs_nonneg a) (pInfNorm_nonneg _ _ _)) ?_
      filter_upwards [hε.ae_le hp] with ω hω
      calc |a * r ε ω| = |a| * |r ε ω| := abs_mul _ _
        _ ≤ |a| * (pInfNorm μ p (r ε) * p ω) := mul_le_mul_of_nonneg_left hω (abs_nonneg a)
        _ = |a| * pInfNorm μ p (r ε) * p ω := by ring
    calc pInfNorm μ p (fun ω ↦ a * r ε ω)
        ≤ |a| * pInfNorm μ p (r ε) := hle
      _ ≤ |a| * (c / (|a| + 1) * ‖ε ^ 2‖) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg a)
      _ ≤ (|a| + 1) * (c / (|a| + 1) * ‖ε ^ 2‖) := by
          have hnonneg : 0 ≤ c / (|a| + 1) * ‖ε ^ 2‖ :=
            mul_nonneg (le_of_lt hpos) (norm_nonneg _)
          nlinarith
      _ = c * ‖ε ^ 2‖ := by
          have hne : |a| + 1 ≠ 0 := by linarith [abs_nonneg a]
          field_simp [hne]

/-! ### Local Taylor Expansion of Smooth $f$-Divergence Generators -/

/-- Local cubic Taylor bound for `f(1 + z)` and quadratic Taylor bound for `f'(1 + z)` near
`z = 0` under `SmoothDivergenceGen f`. -/
lemma taylor_bounds_at_one {f : ℝ → ℝ} (hf : SmoothDivergenceGen f) :
    ∃ δ₀ > 0,
      DifferentiableOn ℝ f (Ioo (1 - δ₀) (1 + δ₀)) ∧
      DifferentiableOn ℝ (deriv f) (Ioo (1 - δ₀) (1 + δ₀)) ∧
      ∀ η > 0, ∃ δ > 0, δ < δ₀ ∧ ∀ z : ℝ, |z| ≤ δ →
        |f (1 + z) - coeffA2 f * z ^ 2 - coeffA3 f * z ^ 3| ≤ η * |z| ^ 3 ∧
        |deriv f (1 + z) - secondDerivAtOne f * z -
          (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2| ≤ η * z ^ 2 := by
  obtain ⟨u, hu, hcont⟩ := hf.2.1.contDiffOn (m := 3) le_rfl (by decide)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcont_ball : ContDiffOn ℝ 3 f (Metric.ball 1 r₀) := hcont.mono hball
  have hf0 : DifferentiableOn ℝ f (Metric.ball 1 r₀) :=
    hcont_ball.differentiableOn (by decide)
  have hcont1 : ContDiffOn ℝ 2 (deriv f) (Metric.ball 1 r₀) :=
    ContDiffOn.deriv_of_isOpen hcont_ball Metric.isOpen_ball (by decide)
  have hf1 : DifferentiableOn ℝ (deriv f) (Metric.ball 1 r₀) :=
    hcont1.differentiableOn (by decide)
  have hcont2 : ContDiffOn ℝ 1 (deriv (deriv f)) (Metric.ball 1 r₀) :=
    ContDiffOn.deriv_of_isOpen hcont1 Metric.isOpen_ball (by decide)
  have hf2 : DifferentiableOn ℝ (deriv (deriv f)) (Metric.ball 1 r₀) :=
    hcont2.differentiableOn (by decide)
  have hcont3 : ContDiffOn ℝ 0 (deriv (deriv (deriv f))) (Metric.ball 1 r₀) :=
    ContDiffOn.deriv_of_isOpen hcont2 Metric.isOpen_ball (by decide)
  have hcont3_at : ContinuousAt (deriv (deriv (deriv f))) 1 :=
    hcont3.continuousOn.continuousAt (Metric.ball_mem_nhds 1 hr₀)
  have hsub : Ioo (1 - r₀) (1 + r₀) ⊆ Metric.ball 1 r₀ := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨r₀, hr₀, hf0.mono hsub, hf1.mono hsub, ?_⟩
  intro η hη
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (hcont3_at.tendsto (Metric.ball_mem_nhds _ hη))
  refine ⟨min (r₀ / 2) (r₁ / 2), lt_min (half_pos hr₀) (half_pos hr₁),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀), ?_⟩
  intro z hz
  set δ := min (r₀ / 2) (r₁ / 2)
  have hδ_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hδ_r₁ : δ < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁)
  have hIcc_ball : Icc (1 - |z|) (1 + |z|) ⊆ Metric.ball 1 r₀ := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, hz, hδ_r₀]
  have h1_mem : (1 : ℝ) ∈ Icc (1 - |z|) (1 + |z|) := by
    constructor <;> linarith [abs_nonneg z]
  have h1z_mem : (1 + z) ∈ Icc (1 - |z|) (1 + |z|) := by
    constructor <;> linarith [neg_abs_le z, le_abs_self z]
  -- Step 1: bound on f''(y) - f''(1) - f'''(1)(y - 1) for y ∈ [1 - |z|, 1 + |z|]
  let g₂ : ℝ → ℝ := fun y ↦
    deriv (deriv f) y - secondDerivAtOne f - thirdDerivAtOne f * (y - 1)
  have hg₂_bound : ∀ y ∈ Icc (1 - |z|) (1 + |z|), |g₂ y| ≤ η * |z| := by
    intro y hy
    have hderiv : ∀ x ∈ Icc (1 - |z|) (1 + |z|),
        HasDerivWithinAt g₂ (deriv (deriv (deriv f)) x - thirdDerivAtOne f)
          (Icc (1 - |z|) (1 + |z|)) x := by
      intro x hx
      have hx_ball := hIcc_ball hx
      have hd : HasDerivWithinAt (deriv (deriv f)) (deriv (deriv (deriv f)) x)
          (Icc (1 - |z|) (1 + |z|)) x :=
        (hf2.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt.hasDerivWithinAt
      have hlin : HasDerivWithinAt
          (fun w ↦ secondDerivAtOne f + thirdDerivAtOne f * (w - 1))
          (thirdDerivAtOne f) (Icc (1 - |z|) (1 + |z|)) x := by
        simpa using ((hasDerivWithinAt_id x (Icc (1 - |z|) (1 + |z|))).sub_const (1 : ℝ)
          |>.const_mul (thirdDerivAtOne f) |>.const_add (secondDerivAtOne f))
      convert hd.sub hlin using 1
      ext w; simp [g₂]; ring
    have hnorm : ∀ x ∈ Icc (1 - |z|) (1 + |z|),
        ‖deriv (deriv (deriv f)) x - thirdDerivAtOne f‖ ≤ η := by
      intro x hx
      have hx_r₁ : x ∈ Metric.ball 1 r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, hz, hδ_r₁]
      have hmem := hball₁ hx_r₁
      simp only [mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
      exact le_of_lt hmem
    have hmvt := (convex_Icc (1 - |z|) (1 + |z|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hnorm h1_mem hy
    have hg₂_1 : g₂ 1 = 0 := by simp [g₂, secondDerivAtOne]
    rw [hg₂_1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hy1 : |y - 1| ≤ |z| := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hy1 (le_of_lt hη))
  -- Step 2: bound on f'(y) - f''(1)(y - 1) - (1/2) f'''(1)(y - 1)^2
  let g₁ : ℝ → ℝ := fun y ↦
    deriv f y - secondDerivAtOne f * (y - 1) - (1 / 2 : ℝ) * thirdDerivAtOne f * (y - 1) ^ 2
  have hg₁_bound : ∀ y ∈ Icc (1 - |z|) (1 + |z|), |g₁ y| ≤ η * |z| ^ 2 := by
    intro y hy
    have hderiv : ∀ x ∈ Icc (1 - |z|) (1 + |z|),
        HasDerivWithinAt g₁ (g₂ x) (Icc (1 - |z|) (1 + |z|)) x := by
      intro x hx
      have hx_ball := hIcc_ball hx
      have hd : HasDerivWithinAt (deriv f) (deriv (deriv f) x)
          (Icc (1 - |z|) (1 + |z|)) x :=
        (hf1.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt.hasDerivWithinAt
      have hsub1 : HasDerivWithinAt (fun w ↦ w - 1) 1 (Icc (1 - |z|) (1 + |z|)) x :=
        (hasDerivWithinAt_id x (Icc (1 - |z|) (1 + |z|))).sub_const (1 : ℝ)
      have hq1 : HasDerivWithinAt (fun w ↦ secondDerivAtOne f * (w - 1))
          (secondDerivAtOne f) (Icc (1 - |z|) (1 + |z|)) x := by
        simpa using hsub1.const_mul (secondDerivAtOne f)
      have hq2 : HasDerivWithinAt
          (fun w ↦ (1 / 2 : ℝ) * thirdDerivAtOne f * (w - 1) ^ 2)
          (thirdDerivAtOne f * (x - 1)) (Icc (1 - |z|) (1 + |z|)) x := by
        have hp2 := (hsub1.pow 2).const_mul ((1 / 2 : ℝ) * thirdDerivAtOne f)
        convert hp2 using 1
        ring
      convert (hd.sub hq1).sub hq2 using 1
    have hnorm : ∀ x ∈ Icc (1 - |z|) (1 + |z|), ‖g₂ x‖ ≤ η * |z| := by
      intro x hx; rw [Real.norm_eq_abs]; exact hg₂_bound x hx
    have hmvt := (convex_Icc (1 - |z|) (1 + |z|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hnorm h1_mem hy
    have hg₁_1 : g₁ 1 = 0 := by simp [g₁, hf.2.2.2.1]
    rw [hg₁_1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hy1 : |y - 1| ≤ |z| := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    calc |g₁ y| ≤ η * |z| * |y - 1| := hmvt
      _ ≤ η * |z| * |z| :=
          mul_le_mul_of_nonneg_left hy1 (mul_nonneg (le_of_lt hη) (abs_nonneg z))
      _ = η * |z| ^ 2 := by ring
  -- Step 3: bound on f(y) - A_2 (y - 1)^2 - A_3 (y - 1)^3
  let g₀ : ℝ → ℝ := fun y ↦
    f y - coeffA2 f * (y - 1) ^ 2 - coeffA3 f * (y - 1) ^ 3
  have hg₀_bound : ∀ y ∈ Icc (1 - |z|) (1 + |z|), |g₀ y| ≤ η * |z| ^ 3 := by
    intro y hy
    have hderiv : ∀ x ∈ Icc (1 - |z|) (1 + |z|),
        HasDerivWithinAt g₀ (g₁ x) (Icc (1 - |z|) (1 + |z|)) x := by
      intro x hx
      have hx_ball := hIcc_ball hx
      have hd : HasDerivWithinAt f (deriv f x) (Icc (1 - |z|) (1 + |z|)) x :=
        (hf0.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt.hasDerivWithinAt
      have hsub1 : HasDerivWithinAt (fun w ↦ w - 1) 1 (Icc (1 - |z|) (1 + |z|)) x :=
        (hasDerivWithinAt_id x (Icc (1 - |z|) (1 + |z|))).sub_const (1 : ℝ)
      have hq2 : HasDerivWithinAt (fun w ↦ coeffA2 f * (w - 1) ^ 2)
          (secondDerivAtOne f * (x - 1)) (Icc (1 - |z|) (1 + |z|)) x := by
        have hp2 := (hsub1.pow 2).const_mul (coeffA2 f)
        convert hp2 using 1
        unfold coeffA2; ring
      have hq3 : HasDerivWithinAt (fun w ↦ coeffA3 f * (w - 1) ^ 3)
          ((1 / 2 : ℝ) * thirdDerivAtOne f * (x - 1) ^ 2) (Icc (1 - |z|) (1 + |z|)) x := by
        have hp3 := (hsub1.pow 3).const_mul (coeffA3 f)
        convert hp3 using 1
        unfold coeffA3; ring
      convert (hd.sub hq2).sub hq3 using 1
    have hnorm : ∀ x ∈ Icc (1 - |z|) (1 + |z|), ‖g₁ x‖ ≤ η * |z| ^ 2 := by
      intro x hx; rw [Real.norm_eq_abs]; exact hg₁_bound x hx
    have hmvt := (convex_Icc (1 - |z|) (1 + |z|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hnorm h1_mem hy
    have hg₀_1 : g₀ 1 = 0 := by simp [g₀, hf.2.2.1]
    rw [hg₀_1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hy1 : |y - 1| ≤ |z| := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    calc |g₀ y| ≤ η * |z| ^ 2 * |y - 1| := hmvt
      _ ≤ η * |z| ^ 2 * |z| :=
          mul_le_mul_of_nonneg_left hy1 (mul_nonneg (le_of_lt hη) (sq_nonneg _))
      _ = η * |z| ^ 3 := by ring
  have h0 := hg₀_bound (1 + z) h1z_mem
  have h1 := hg₁_bound (1 + z) h1z_mem
  simp only [g₀, g₁, add_sub_cancel_left, sq_abs] at h0 h1
  exact ⟨h0, h1⟩

/-! ### Lemma: Uniform Chart Positivity and Likelihood-Ratio Convergence -/

/-- Helper: uniform `O(|ε|)` deviation of `fam ε / p` from `1` for a local chart perturbation. -/
lemma LocalChartPerturbation.ratio_sub_one_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p h B : Ω → ℝ} {fam : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hfam : LocalChartPerturbation μ p h B fam) :
    ∃ C > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᵐ ω ∂μ,
      |fam ε ω - p ω| ≤ C * |ε| * p ω := by
  obtain ⟨hh, hB, _, _, _, hr_mem, hr_o⟩ := hfam
  set M := pInfNorm μ p h + pInfNorm μ p B + 1
  have hM : 0 < M := by
    linarith [pInfNorm_nonneg μ p h, pInfNorm_nonneg μ p B]
  refine ⟨M, hM, ?_⟩
  have hε1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ 1 := by
    have h := Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
    filter_upwards [h] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact le_of_lt hε
  filter_upwards [hr_mem, hr_o.bound zero_lt_one, hε1] with ε hrem_b hrem_o hε_le
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), one_mul, Real.norm_eq_abs, abs_sq] at hrem_o
  filter_upwards [hh.ae_le hp, hB.ae_le hp, hrem_b.ae_le hp] with ω hωh hωB hωr
  have hpω : 0 < p ω := hp.2.1 ω
  set rem := fam ε ω - (p ω + ε * h ω + ε ^ 2 * B ω)
  have hdecomp : fam ε ω - p ω = ε * h ω + ε ^ 2 * B ω + rem := by simp [rem]; ring
  have hrem_abs : |rem| ≤ |ε| * p ω := by
    calc |rem| ≤ pInfNorm μ p (fun ω' ↦ fam ε ω' - (p ω' + ε * h ω' + ε ^ 2 * B ω')) * p ω :=
          hωr
      _ ≤ ε ^ 2 * p ω := mul_le_mul_of_nonneg_right hrem_o (le_of_lt hpω)
      _ = |ε| ^ 2 * p ω := by rw [sq_abs]
      _ = |ε| * (|ε| * p ω) := by ring
      _ ≤ |ε| * (1 * p ω) := by gcongr
      _ = |ε| * p ω := by ring
  rw [hdecomp]
  calc |ε * h ω + ε ^ 2 * B ω + rem|
      ≤ |ε * h ω| + |ε ^ 2 * B ω| + |rem| := by
        calc |ε * h ω + ε ^ 2 * B ω + rem|
            ≤ |ε * h ω + ε ^ 2 * B ω| + |rem| := abs_add_le _ _
          _ ≤ |ε * h ω| + |ε ^ 2 * B ω| + |rem| := by gcongr; exact abs_add_le _ _
    _ = |ε| * |h ω| + |ε| ^ 2 * |B ω| + |rem| := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |ε| * (pInfNorm μ p h * p ω) + |ε| ^ 2 * (pInfNorm μ p B * p ω) + |ε| * p ω := by
        gcongr
    _ ≤ |ε| * (pInfNorm μ p h * p ω) + |ε| * (pInfNorm μ p B * p ω) + |ε| * p ω := by
        have hε2 : |ε| ^ 2 ≤ |ε| := by nlinarith [abs_nonneg ε]
        have hnonneg : 0 ≤ pInfNorm μ p B * p ω :=
          mul_nonneg (pInfNorm_nonneg μ p B) (le_of_lt hpω)
        gcongr
    _ = M * |ε| * p ω := by simp [M]; ring

/-- Lemma: For sufficiently small `|ε|`, all segment densities
`p_t^ε = (1 - t) r^ε + t s^ε` (`0 ≤ t ≤ 1`) are positive and uniformly comparable with `p`,
and the endpoint-to-segment likelihood ratios `r^ε / p_t^ε` and `s^ε / p_t^ε` converge
uniformly to `1`. -/
theorem lem_chart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    {hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      c₁ * p ω ≤ segmentDensity (r ε) (s ε) t ω ∧
      segmentDensity (r ε) (s ε) t ω ≤ c₂ * p ω) ∧
    (∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      |r ε ω / segmentDensity (r ε) (s ε) t ω - 1| ≤ δ ∧
      |s ε ω / segmentDensity (r ε) (s ε) t ω - 1| ≤ δ) := by
  obtain ⟨Cr, hCr, hbr⟩ := hr.ratio_sub_one_bound hp
  obtain ⟨Cs, hCs, hbs⟩ := hs.ratio_sub_one_bound hp
  set C := max Cr Cs
  have hC : 0 < C := lt_of_lt_of_le hCr (le_max_left _ _)
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), C * |ε| ≤ 1 / 2 := by
    have h := Metric.ball_mem_nhds (0 : ℝ) (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hC)
    filter_upwards [h] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    calc C * |ε| ≤ C * ((1 / 2) / C) := mul_le_mul_of_nonneg_left (le_of_lt hε) (le_of_lt hC)
      _ = 1 / 2 := mul_div_cancel₀ _ (ne_of_gt hC)
  refine ⟨⟨1 / 2, 3 / 2, by norm_num, by norm_num, ?_⟩, ?_⟩
  · filter_upwards [hbr, hbs, hsmall] with ε hεr hεs hεC
    filter_upwards [hεr, hεs] with ω hωr hωs t ht
    have hpω : 0 < p ω := hp.2.1 ω
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hr_dev : |r ε ω - p ω| ≤ C * |ε| * p ω :=
      hωr.trans (by gcongr; exact le_max_left _ _)
    have hs_dev : |s ε ω - p ω| ≤ C * |ε| * p ω :=
      hωs.trans (by gcongr; exact le_max_right _ _)
    have hseg_eq : segmentDensity (r ε) (s ε) t ω - p ω =
        (1 - t) * (r ε ω - p ω) + t * (s ε ω - p ω) := by
      simp [segmentDensity]; ring
    have hseg_dev : |segmentDensity (r ε) (s ε) t ω - p ω| ≤ (1 / 2) * p ω := by
      rw [hseg_eq]
      calc |(1 - t) * (r ε ω - p ω) + t * (s ε ω - p ω)|
          ≤ |(1 - t) * (r ε ω - p ω)| + |t * (s ε ω - p ω)| := abs_add_le _ _
        _ = (1 - t) * |r ε ω - p ω| + t * |s ε ω - p ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (C * |ε| * p ω) + t * (C * |ε| * p ω) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_dev h1t)
              (mul_le_mul_of_nonneg_left hs_dev ht.1)
        _ = C * |ε| * p ω := by ring
        _ ≤ (1 / 2) * p ω := mul_le_mul_of_nonneg_right hεC (le_of_lt hpω)
    rw [abs_le] at hseg_dev
    constructor <;> linarith [hseg_dev.1, hseg_dev.2]
  · intro δ hδ
    have hpos_min : 0 < min (1 / 2) (δ / 4) :=
      lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hδ (by norm_num : (0 : ℝ) < 4))
    have hsmall_δ : ∀ᶠ ε in 𝓝 (0 : ℝ), C * |ε| ≤ min (1 / 2) (δ / 4) := by
      have h := Metric.ball_mem_nhds (0 : ℝ) (div_pos hpos_min hC)
      filter_upwards [h] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      calc C * |ε| ≤ C * (min (1 / 2) (δ / 4) / C) :=
            mul_le_mul_of_nonneg_left (le_of_lt hε) (le_of_lt hC)
        _ = min (1 / 2) (δ / 4) := mul_div_cancel₀ _ (ne_of_gt hC)
    filter_upwards [hbr, hbs, hsmall_δ] with ε hεr hεs hεC
    filter_upwards [hεr, hεs] with ω hωr hωs t ht
    have hpω : 0 < p ω := hp.2.1 ω
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hC_half : C * |ε| ≤ 1 / 2 := hεC.trans (min_le_left _ _)
    have hC_δ : C * |ε| ≤ δ / 4 := hεC.trans (min_le_right _ _)
    have hr_dev : |r ε ω - p ω| ≤ C * |ε| * p ω :=
      hωr.trans (by gcongr; exact le_max_left _ _)
    have hs_dev : |s ε ω - p ω| ≤ C * |ε| * p ω :=
      hωs.trans (by gcongr; exact le_max_right _ _)
    have hseg_eq : segmentDensity (r ε) (s ε) t ω - p ω =
        (1 - t) * (r ε ω - p ω) + t * (s ε ω - p ω) := by
      simp [segmentDensity]; ring
    have hseg_dev : |segmentDensity (r ε) (s ε) t ω - p ω| ≤ (1 / 2) * p ω := by
      rw [hseg_eq]
      calc |(1 - t) * (r ε ω - p ω) + t * (s ε ω - p ω)|
          ≤ |(1 - t) * (r ε ω - p ω)| + |t * (s ε ω - p ω)| := abs_add_le _ _
        _ = (1 - t) * |r ε ω - p ω| + t * |s ε ω - p ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (C * |ε| * p ω) + t * (C * |ε| * p ω) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_dev h1t)
              (mul_le_mul_of_nonneg_left hs_dev ht.1)
        _ = C * |ε| * p ω := by ring
        _ ≤ (1 / 2) * p ω := mul_le_mul_of_nonneg_right hC_half (le_of_lt hpω)
    have hseg_pos : (1 / 2) * p ω ≤ segmentDensity (r ε) (s ε) t ω := by
      linarith [(abs_le.mp hseg_dev).1]
    have hseg_ne : segmentDensity (r ε) (s ε) t ω ≠ 0 := by linarith
    have hrs : |s ε ω - r ε ω| ≤ 2 * (C * |ε| * p ω) := by
      calc |s ε ω - r ε ω| = |(s ε ω - p ω) - (r ε ω - p ω)| := by ring_nf
        _ ≤ |s ε ω - p ω| + |r ε ω - p ω| := abs_sub _ _
        _ ≤ C * |ε| * p ω + C * |ε| * p ω := add_le_add hs_dev hr_dev
        _ = 2 * (C * |ε| * p ω) := by ring
    constructor
    · have hdiff : r ε ω / segmentDensity (r ε) (s ε) t ω - 1 =
          (-t * (s ε ω - r ε ω)) / segmentDensity (r ε) (s ε) t ω := by
        rw [div_sub_one hseg_ne]
        simp [segmentDensity]; ring
      rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < segmentDensity (r ε) (s ε) t ω),
        div_le_iff₀ (by linarith)]
      calc |-t * (s ε ω - r ε ω)| = t * |s ε ω - r ε ω| := by
            rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
        _ ≤ 1 * (2 * (C * |ε| * p ω)) := mul_le_mul ht.2 hrs (abs_nonneg _) zero_le_one
        _ ≤ δ * ((1 / 2) * p ω) := by
            have : 4 * (C * |ε|) ≤ δ := by linarith
            nlinarith
        _ ≤ δ * segmentDensity (r ε) (s ε) t ω :=
            mul_le_mul_of_nonneg_left hseg_pos (le_of_lt hδ)
    · have hdiff : s ε ω / segmentDensity (r ε) (s ε) t ω - 1 =
          ((1 - t) * (s ε ω - r ε ω)) / segmentDensity (r ε) (s ε) t ω := by
        rw [div_sub_one hseg_ne]
        simp [segmentDensity]; ring
      rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < segmentDensity (r ε) (s ε) t ω),
        div_le_iff₀ (by linarith)]
      calc |(1 - t) * (s ε ω - r ε ω)| = (1 - t) * |s ε ω - r ε ω| := by
            rw [abs_mul, abs_of_nonneg h1t]
        _ ≤ 1 * (2 * (C * |ε| * p ω)) :=
            mul_le_mul (by linarith [ht.1]) hrs (abs_nonneg _) zero_le_one
        _ ≤ δ * ((1 / 2) * p ω) := by
            have : 4 * (C * |ε|) ≤ δ := by linarith
            nlinarith
        _ ≤ δ * segmentDensity (r ε) (s ε) t ω :=
            mul_le_mul_of_nonneg_left hseg_pos (le_of_lt hδ)

end

end Papers.arxiv_2608_01420
