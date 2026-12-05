module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.MarkovProcess.TwoParameterSemigroup
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the VIX-Derived Volatility (VDV) Model

Defines the core probabilistic, analytic, and financial objects for the VIX-Derived Volatility
framework (`arXiv:2608.01479v1`):

1. Forward average variance, VIX from variance and from the SPX log-contract, and the
   joint SPX–VIX framework predicate (Section 1.1).
2. General VDV dynamics (using `ProbabilityTheory.IsFilteredCorrelatedBrownian`), consistency
   (`def:consistent`), rolling-window integral expectations, the backward consistency relation, and
   consistent terminal curves (`def:consistency`, Sections 2.1–2.2).
3. Time-inhomogeneous polynomial Markov semigroups and polynomial diffusion definitions
   (Section 2.4).

## Main declarations

* `Papers.arxiv_2608_01479.vixHorizon`
* `Papers.arxiv_2608_01479.forwardAvgVariance`,
  `Papers.arxiv_2608_01479.vixFromVariance`,
  `Papers.arxiv_2608_01479.vixFromLogSPX`,
  `Papers.arxiv_2608_01479.IsJointSPXVIXFramework`
* `Papers.arxiv_2608_01479.IsVDVDynamics`,
  `Papers.arxiv_2608_01479.IsConsistentVDV`
* `Papers.arxiv_2608_01479.fixedHorizonVarianceIntegral`,
  `Papers.arxiv_2608_01479.rollingVarianceIntegral`,
  `Papers.arxiv_2608_01479.horizonExpectation`,
  `Papers.arxiv_2608_01479.HasVDVBackwardRelation`,
  `Papers.arxiv_2608_01479.IsConsistentTerminalCurve`
* `Papers.arxiv_2608_01479.IsPolynomialSemigroup`,
  `Papers.arxiv_2608_01479.IsPolynomialDiffusionCoeffs`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  * Section 1.1 (`sec:def_spxvix`, `def:VIX`, lines 182–242): `vixHorizon`,
    `forwardAvgVariance`, `vixFromVariance`, `vixFromLogSPX`, `IsJointSPXVIXFramework`.
  * Section 2.1–2.2 (`sec:model`, `sec:coupling`, `def:consistent`, `def:consistency`,
    lines 259–380): `IsVDVDynamics`, `IsConsistentVDV`, `fixedHorizonVarianceIntegral`,
    `rollingVarianceIntegral`, `horizonExpectation`, `HasVDVBackwardRelation`,
    `IsConsistentTerminalCurve`.
  * Section 2.4 (`sec:polynomial`, lines 439–448): `IsPolynomialSemigroup`,
    `IsPolynomialDiffusionCoeffs`.

## Formalization Notes

None in the definitions collected here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2608_01479

/-! ### 1. VIX Horizon, Forward Average Variance, and Joint Framework -/

section JointFrameworkDefs

/-- Standard 30-day VIX horizon in years: `\Theta = 30 / 365`. -/
def vixHorizon : ℝ := 30 / 365

/-- Definitional unfolding of `vixHorizon`. -/
lemma vixHorizon_def : vixHorizon = 30 / 365 := by rfl

/-- Positivity of the 30-day VIX horizon `vixHorizon`. -/
lemma vixHorizon_pos : 0 < vixHorizon := by
  rw [vixHorizon_def]; norm_num

/-- Forward average variance over `[t, t + \Theta]`:
`\bar{v}_t = \Theta^{-1} \int_t^{t + \Theta} v_u\,du`. -/
def forwardAvgVariance {Ω : Type*} (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Θ⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + Θ), v u.toNNReal ω

/-- Definitional unfolding of `forwardAvgVariance`. -/
lemma forwardAvgVariance_def {Ω : Type*} (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    forwardAvgVariance Θ v t =
      fun ω ↦ Θ⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + Θ), v u.toNNReal ω := by rfl

/-- Pointwise evaluation of `forwardAvgVariance`. -/
@[simp, grind =]
lemma forwardAvgVariance_apply {Ω : Type*} (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    forwardAvgVariance Θ v t ω = Θ⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + Θ), v u.toNNReal ω := by rfl

/-- Unscaled VIX process defined from conditional expected forward variance:
`X_t = \sqrt{E[\bar{v}_t \mid \mathcal{F}_t]}`. -/
def vixFromVariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (P[forwardAvgVariance Θ v t | ℱ t] ω)

/-- Definitional unfolding of `vixFromVariance`. -/
lemma vixFromVariance_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    vixFromVariance ℱ P Θ v t =
      fun ω ↦ Real.sqrt (P[forwardAvgVariance Θ v t | ℱ t] ω) := by rfl

/-- Pointwise evaluation of `vixFromVariance`. -/
@[simp, grind =]
lemma vixFromVariance_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (v : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    vixFromVariance ℱ P Θ v t ω = Real.sqrt (P[forwardAvgVariance Θ v t | ℱ t] ω) := by rfl

/-- Unscaled VIX process expressed via the SPX log-contract:
`\sqrt{-(2/\Theta) E[\log(S_{t+\Theta}/S_t) \mid \mathcal{F}_t]}`. -/
def vixFromLogSPX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (-(2 / Θ) * P[fun ω' ↦ Real.log (S ((t : ℝ) + Θ).toNNReal ω' / S t ω') | ℱ t] ω)

/-- Definitional unfolding of `vixFromLogSPX`. -/
lemma vixFromLogSPX_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    vixFromLogSPX ℱ P Θ S t = fun ω ↦
      Real.sqrt (-(2 / Θ) *
        P[fun ω' ↦ Real.log (S ((t : ℝ) + Θ).toNNReal ω' / S t ω') | ℱ t] ω) := by rfl

/-- Pointwise evaluation of `vixFromLogSPX`. -/
@[simp, grind =]
lemma vixFromLogSPX_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Θ : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    vixFromLogSPX ℱ P Θ S t ω =
      Real.sqrt (-(2 / Θ) *
        P[fun ω' ↦ Real.log (S ((t : ℝ) + Θ).toNNReal ω' / S t ω') | ℱ t] ω) := by rfl

/-- Joint SPX–VIX framework: under the risk-neutral measure `P`, `(S, X)` is a
strictly positive SPX Itô diffusion with instantaneous variance `v = \sigma^2`, `X` satisfies the
VIX rolling-variance relation for horizon `\Theta > 0`, and model prices of SPX European calls and
puts, VIX European calls and puts, and VIX futures match observed market prices for all `T \ge t_0`
and strikes `K \ge 0`. -/
def IsJointSPXVIXFramework {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (t₀ : ℝ≥0) (Θ : ℝ) (S X σ : ℝ≥0 → Ω → ℝ)
    (cSPX pSPX cVIX pVIX fVIX : ℝ≥0 → ℝ → ℝ) : Prop :=
  0 < Θ ∧
    IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) ∧
    (∀ t : ℝ≥0, t₀ ≤ t →
      (fun ω ↦ X t ω ^ 2) =ᵐ[P] P[forwardAvgVariance Θ (fun s ω' ↦ σ s ω' ^ 2) t | ℱ t]) ∧
    (∀ T : ℝ≥0, t₀ ≤ T → ∀ K : ℝ, 0 ≤ K →
      (∫ ω, callPayoff K (S T ω) ∂P = cSPX T K) ∧
      (∫ ω, max (K - S T ω) 0 ∂P = pSPX T K) ∧
      (∫ ω, callPayoff K (X T ω) ∂P = cVIX T K) ∧
      (∫ ω, max (K - X T ω) 0 ∂P = pVIX T K) ∧
      (∫ ω, (X T ω - K) ∂P = fVIX T K))

/-- Definitional `↔` characterization of `IsJointSPXVIXFramework`. -/
@[simp, grind =]
lemma isJointSPXVIXFramework_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {t₀ : ℝ≥0} {Θ : ℝ} {S X σ : ℝ≥0 → Ω → ℝ}
    {cSPX pSPX cVIX pVIX fVIX : ℝ≥0 → ℝ → ℝ} :
    IsJointSPXVIXFramework ℱ W P t₀ Θ S X σ cSPX pSPX cVIX pVIX fVIX ↔
      0 < Θ ∧
      IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) ∧
      (∀ t : ℝ≥0, t₀ ≤ t →
        (fun ω ↦ X t ω ^ 2) =ᵐ[P] P[forwardAvgVariance Θ (fun s ω' ↦ σ s ω' ^ 2) t | ℱ t]) ∧
      (∀ T : ℝ≥0, t₀ ≤ T → ∀ K : ℝ, 0 ≤ K →
        (∫ ω, callPayoff K (S T ω) ∂P = cSPX T K) ∧
        (∫ ω, max (K - S T ω) 0 ∂P = pSPX T K) ∧
        (∫ ω, callPayoff K (X T ω) ∂P = cVIX T K) ∧
        (∫ ω, max (K - X T ω) 0 ∂P = pVIX T K) ∧
        (∫ ω, (X T ω - K) ∂P = fVIX T K)) := Iff.rfl

end JointFrameworkDefs

/-! ### 2. VDV Dynamics, Coupling Consistency, and Terminal Curves -/

section VDVDynamicsDefs

/-- General VIX-Derived Volatility (VDV) stochastic volatility system:
`(W_S, W_X)` is a `\rho`-correlated Brownian pair (`IsFilteredCorrelatedBrownian`), `S` solves
`dS_t = \sqrt{v_t} S_t dW_t^{(S)}`, `v_t = \psi_t(X_t)` with `\psi` nonnegative on
`\mathbb{R}_+`, and `X` solves `dX_t = \mu(t, X_t) dt + \sigma(t, X_t) dW_t^{(X)}` with linear
growth coefficients and almost surely positive paths. -/
def IsVDVDynamics {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W_S W_X : ℝ≥0 → Ω → ℝ) (ρ : ℝ)
    (S X v : ℝ≥0 → Ω → ℝ) (ψ μ σ : ℝ → ℝ → ℝ) : Prop :=
  IsFilteredCorrelatedBrownian ℱ ρ W_S W_X P ∧
    IsItoProcess ℱ W_S P S 0 (fun t ω ↦ Real.sqrt (v t ω) * S t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
    IsItoProcess ℱ W_X P X (fun t ω ↦ μ (t : ℝ) (X t ω)) (fun t ω ↦ σ (t : ℝ) (X t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω) ∧
    (∀ t ω, v t ω = ψ (t : ℝ) (X t ω)) ∧
    (∀ t x, 0 < x → 0 ≤ ψ t x) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ t x, 0 < x → |μ t x| + |σ t x| ≤ K * (1 + x))

/-- Definitional `↔` characterization of `IsVDVDynamics`. -/
@[simp, grind =]
lemma isVDVDynamics_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W_S W_X : ℝ≥0 → Ω → ℝ} {ρ : ℝ}
    {S X v : ℝ≥0 → Ω → ℝ} {ψ μ σ : ℝ → ℝ → ℝ} :
    IsVDVDynamics ℱ P W_S W_X ρ S X v ψ μ σ ↔
      IsFilteredCorrelatedBrownian ℱ ρ W_S W_X P ∧
      IsItoProcess ℱ W_S P S 0 (fun t ω ↦ Real.sqrt (v t ω) * S t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) ∧
      IsItoProcess ℱ W_X P X (fun t ω ↦ μ (t : ℝ) (X t ω)) (fun t ω ↦ σ (t : ℝ) (X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω) ∧
      (∀ t ω, v t ω = ψ (t : ℝ) (X t ω)) ∧
      (∀ t x, 0 < x → 0 ≤ ψ t x) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ t x, 0 < x → |μ t x| + |σ t x| ≤ K * (1 + x)) := Iff.rfl

/-- Consistency of a VDV coupling function `\psi` starting at `t_0` with horizon `\Theta`:
for every `t \ge t_0`, `X_t^2 = \Theta^{-1} E[\int_t^{t+\Theta} \psi_u(X_u)\,du \mid \mathcal{F}_t]`
almost surely. -/
def IsConsistentVDV {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t₀ : ℝ≥0) (Θ : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  0 < Θ ∧ ∀ t : ℝ≥0, t₀ ≤ t →
    (fun ω ↦ X t ω ^ 2) =ᵐ[P]
      P[forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t | ℱ t]

/-- Definitional `↔` characterization of `IsConsistentVDV`. -/
@[simp, grind =]
lemma isConsistentVDV_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t₀ : ℝ≥0} {Θ : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} :
    IsConsistentVDV ℱ P t₀ Θ X ψ ↔
      0 < Θ ∧ ∀ t : ℝ≥0, t₀ ≤ t →
        (fun ω ↦ X t ω ^ 2) =ᵐ[P]
          P[forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t | ℱ t] := Iff.rfl

/-- Fixed-horizon running expectation functional `W(s, t, x) = E[\int_t^s \psi_u(X_u)\,du \mid
X_t = x]` expressed via the two-parameter Markov transition semigroup `Q`. -/
def fixedHorizonVarianceIntegral (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (s t x : ℝ) : ℝ :=
  ∫ u in t..s, twoParamSemigroupOp Q t u (ψ u) x

/-- Definitional unfolding of `fixedHorizonVarianceIntegral`. -/
lemma fixedHorizonVarianceIntegral_def (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (s t : ℝ) :
    fixedHorizonVarianceIntegral Q ψ s t =
      fun x ↦ ∫ u in t..s, twoParamSemigroupOp Q t u (ψ u) x := by rfl

/-- Pointwise evaluation of `fixedHorizonVarianceIntegral`. -/
@[simp, grind =]
lemma fixedHorizonVarianceIntegral_apply (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (s t x : ℝ) :
    fixedHorizonVarianceIntegral Q ψ s t x =
      ∫ u in t..s, twoParamSemigroupOp Q t u (ψ u) x := by rfl

/-- Diagonal vanishing `W(t, t, x) = 0`. -/
lemma fixedHorizonVarianceIntegral_self (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    fixedHorizonVarianceIntegral Q ψ t t x = 0 := by
  simp [fixedHorizonVarianceIntegral_apply]

/-- Rolling-window expected integrated variance `I_t(x) = W(t + \Theta, t, x)` associated with a
two-parameter Markov semigroup `Q` and coupling map `\psi`. -/
def rollingVarianceIntegral (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (Θ t x : ℝ) : ℝ :=
  fixedHorizonVarianceIntegral Q ψ (t + Θ) t x

/-- Definitional unfolding of `rollingVarianceIntegral`. -/
lemma rollingVarianceIntegral_def (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ) (Θ t : ℝ) :
    rollingVarianceIntegral Q ψ Θ t = fixedHorizonVarianceIntegral Q ψ (t + Θ) t := by rfl

/-- Pointwise evaluation of `rollingVarianceIntegral`. -/
@[simp, grind =]
lemma rollingVarianceIntegral_apply (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    (Θ t x : ℝ) :
    rollingVarianceIntegral Q ψ Θ t x =
      ∫ u in t..(t + Θ), twoParamSemigroupOp Q t u (ψ u) x := by rfl

/-- Horizon transition expectation `\phi_t(x) = E[\psi_{t + \Theta}(X_{t + \Theta}) \mid X_t = x]`
under the two-parameter Markov semigroup `Q`. -/
def horizonExpectation (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ) (Θ t x : ℝ) : ℝ :=
  twoParamSemigroupOp Q t (t + Θ) (ψ (t + Θ)) x

/-- Definitional unfolding of `horizonExpectation`. -/
lemma horizonExpectation_def (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ) (Θ t : ℝ) :
    horizonExpectation Q ψ Θ t = twoParamSemigroupOp Q t (t + Θ) (ψ (t + Θ)) := by rfl

/-- Pointwise evaluation of `horizonExpectation`. -/
@[simp, grind =]
lemma horizonExpectation_apply (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ) (Θ t x : ℝ) :
    horizonExpectation Q ψ Θ t x = twoParamSemigroupOp Q t (t + Θ) (ψ (t + Θ)) x := by rfl

/-- VDV backward consistency relation (`eq:backwards_main`) at `(t, x)`:
`\psi_t(x) = \phi_t(x) - \Theta (2 x \mu(t, x) + \sigma(t, x)^2)`. -/
def HasVDVBackwardRelation (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ : ℝ) (μ σ ψ : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop :=
  ψ t x = horizonExpectation Q ψ Θ t x - Θ * (2 * x * μ t x + σ t x ^ 2)

/-- Definitional `↔` characterization of `HasVDVBackwardRelation`. -/
@[simp, grind =]
lemma hasVDVBackwardRelation_iff {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ : ℝ} {μ σ ψ : ℝ → ℝ → ℝ}
    {t x : ℝ} :
    HasVDVBackwardRelation Q Θ μ σ ψ t x ↔
      ψ t x = horizonExpectation Q ψ Θ t x - Θ * (2 * x * μ t x + σ t x ^ 2) := Iff.rfl

/-- Consistent terminal curve on `[T_F, T_F + \Theta]`: each time slice `\psi_t` is
spatially `C^\infty`, `(t, x) \mapsto \psi_t(x)` is jointly continuous on `[T_F, T_F + \Theta]
\times \mathbb{R}`, `\psi_{T_F}` and `\psi_{T_F + \Theta}` satisfy the backward relation, and
`I_{T_F}(x) = \Theta x^2` holds for all `x \in \mathbb{R}`. -/
def IsConsistentTerminalCurve (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ TF : ℝ)
    (μ σ ψ : ℝ → ℝ → ℝ) : Prop :=
  0 < Θ ∧
    (∀ t ∈ Icc TF (TF + Θ), ContDiff ℝ (⊤ : ℕ∞) (ψ t)) ∧
    ContinuousOn (Function.uncurry ψ) (Icc TF (TF + Θ) ×ˢ univ) ∧
    (∀ x : ℝ, HasVDVBackwardRelation Q Θ μ σ ψ TF x) ∧
    (∀ x : ℝ, rollingVarianceIntegral Q ψ Θ TF x = Θ * x ^ 2)

/-- Definitional `↔` characterization of `IsConsistentTerminalCurve`. -/
@[simp, grind =]
lemma isConsistentTerminalCurve_iff {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ TF : ℝ}
    {μ σ ψ : ℝ → ℝ → ℝ} :
    IsConsistentTerminalCurve Q Θ TF μ σ ψ ↔
      0 < Θ ∧
      (∀ t ∈ Icc TF (TF + Θ), ContDiff ℝ (⊤ : ℕ∞) (ψ t)) ∧
      ContinuousOn (Function.uncurry ψ) (Icc TF (TF + Θ) ×ˢ univ) ∧
      (∀ x : ℝ, HasVDVBackwardRelation Q Θ μ σ ψ TF x) ∧
      (∀ x : ℝ, rollingVarianceIntegral Q ψ Θ TF x = Θ * x ^ 2) := Iff.rfl

end VDVDynamicsDefs

/-! ### 3. Polynomial Semigroups and Polynomial Diffusions -/

section PolynomialDefs

/-- Polynomial process of degree `m`: for every `t_0 \le t \le s` and every
polynomial `p \in \mathcal{P}_k` (`k \le m`), the conditional transition `x \mapsto
twoParamSemigroupOp Q t s p.eval x` agrees with a polynomial in `\mathcal{P}_k`. -/
def IsPolynomialSemigroup (Q : ℝ → ℝ → Kernel ℝ ℝ) (t₀ : ℝ) (m : ℕ) : Prop :=
  ∀ t s : ℝ, t₀ ≤ t → t ≤ s → ∀ k : ℕ, k ≤ m → ∀ p : Polynomial ℝ, p.natDegree ≤ k →
    ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧
      ∀ x : ℝ, twoParamSemigroupOp Q t s (fun y ↦ p.eval y) x = q.eval x

/-- Definitional `↔` characterization of `IsPolynomialSemigroup`. -/
@[simp, grind =]
lemma isPolynomialSemigroup_iff {Q : ℝ → ℝ → Kernel ℝ ℝ} {t₀ : ℝ} {m : ℕ} :
    IsPolynomialSemigroup Q t₀ m ↔
      ∀ t s : ℝ, t₀ ≤ t → t ≤ s → ∀ k : ℕ, k ≤ m → ∀ p : Polynomial ℝ, p.natDegree ≤ k →
        ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧
          ∀ x : ℝ, twoParamSemigroupOp Q t s (fun y ↦ p.eval y) x = q.eval x := Iff.rfl

/-- Polynomial diffusion coefficient structure: affine drift `\mu(t, x) = m_0(t) + m_1(t) x` and
quadratic squared diffusion `\sigma(t, x)^2 = a_0(t) + a_1(t) x + a_2(t) x^2`. -/
def IsPolynomialDiffusionCoeffs (m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ) (μ σ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, μ t x = m₀ t + m₁ t * x) ∧
    (∀ t x, σ t x ^ 2 = a₀ t + a₁ t * x + a₂ t * x ^ 2)

/-- Definitional `↔` characterization of `IsPolynomialDiffusionCoeffs`. -/
@[simp, grind =]
lemma isPolynomialDiffusionCoeffs_iff {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ} :
    IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ ↔
      (∀ t x, μ t x = m₀ t + m₁ t * x) ∧
      (∀ t x, σ t x ^ 2 = a₀ t + a₁ t * x + a₂ t * x ^ 2) := Iff.rfl

end PolynomialDefs

end Papers.arxiv_2608_01479

end
