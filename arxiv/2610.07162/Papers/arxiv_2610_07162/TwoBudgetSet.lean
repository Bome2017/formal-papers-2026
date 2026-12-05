module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2610_07162.Defs

/-!
# Two-Budget OT--$\phi$ Ambiguity Sets and Structured WRAP Definitions

This module defines the two-budget Optimal Transport--$\phi$-divergence objects, local loss
regularity assumptions, sensitivity statistics, and structured first-order WRAP adversary of
`arXiv:2610.07162v1` under standard Lean axioms:

1. **Entropy functions and $\phi$-divergence**: entropy functions (`IsEntropyFunction`), local
   regularity near $1$ (`entropySecondDerivAtOne`, `IsLocallyRegularEntropy`), Kullback--Leibler
   and Pearson $\chi^2$ entropy functions (`klEntropy`, `chiSqEntropy`), measure-level
   $\phi$-divergence (`phiDivergence`), and canonical bridges to `InformationTheory.klFun`,
   `InformationTheory.klDiv`, `InformationTheory.chiSqDiv`, and `InformationTheory.fDiv`.
2. **Two-budget OT--$\phi$ ambiguity sets and empirical slice reductions**: the two-budget
   ambiguity set (`twoBudgetBall`), two-budget robust value (`twoBudgetRobustValue`), anchor
   reweighting polytope (`anchorReweightSet`), inner conditional transport problem
   (`innerSliceFeasibleSet`, `innerTransportValue`), small-reweighting neighborhood
   (`smallReweightSet`), and pure reweighting value (`pureReweightValue`).
3. **Loss regularity, dispersion/sensitivity statistics, and structured adversary**: local loss
   regularity (`LossRegularity`), weighted mean/dispersion (`weightedLossMean`, `weightedLossStd`),
   aggregate transport sensitivity (`transportSensitivity`), and the explicit first-order
   adversarial tilt and path perturbation (`tiltStep`, `structuredMultipliers`, `structuredWeights`,
   `structuredPaths`, `structuredAttackLaw`).

## Main declarations

* `Papers.arxiv_2610_07162.IsEntropyFunction`,
  `Papers.arxiv_2610_07162.IsLocallyRegularEntropy`, `Papers.arxiv_2610_07162.phiDivergence`,
  `Papers.arxiv_2610_07162.phiDivergence_klEntropy_eq_klDiv`,
  `Papers.arxiv_2610_07162.phiDivergence_chiSqEntropy_eq_chiSqDiv`,
  `Papers.arxiv_2610_07162.phiDivergence_ofReal_eq_fDiv`
* `Papers.arxiv_2610_07162.twoBudgetBall`, `Papers.arxiv_2610_07162.twoBudgetRobustValue`,
  `Papers.arxiv_2610_07162.anchorReweightSet`, `Papers.arxiv_2610_07162.innerTransportValue`
* `Papers.arxiv_2610_07162.LossRegularity`, `Papers.arxiv_2610_07162.weightedLossStd`,
  `Papers.arxiv_2610_07162.transportSensitivity`, `Papers.arxiv_2610_07162.structuredAttackLaw`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  - Definitions `\label{def:phi-divergence}` and `\label{def:two_budget_phi_ot_clean}`.
  - Assumption `\label{ass:loss-regularity}`.
  - Equations `\label{eq:short-two-budget-set}`, `\label{eq:A_delta}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Entropy Functions, $\phi$-Divergence, and Two-Budget OT--$\phi$ Ambiguity Set -/

/-- An entropy function $\phi : [0, \infty) \to [0, \infty]$ is proper, convex, and lower
semicontinuous on $[0, \infty)$ with $\phi(1) = 0$. -/
structure IsEntropyFunction (ϕ : ℝ → ℝ≥0∞) : Prop where
  proper : ∃ u ≥ (0 : ℝ), ϕ u ≠ ⊤
  convexOn : ∀ ⦃x y a b : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
    ϕ (a * x + b * y) ≤ ENNReal.ofReal a * ϕ x + ENNReal.ofReal b * ϕ y
  lscOn : LowerSemicontinuousOn ϕ (Set.Ici 0)
  map_one : ϕ 1 = 0

/-- Second derivative $\phi''(1)$ of the finite real branch of $\phi$ at $1$. -/
def entropySecondDerivAtOne (ϕ : ℝ → ℝ≥0∞) : ℝ :=
  deriv (deriv (fun u : ℝ ↦ (ϕ u).toReal)) 1

theorem entropySecondDerivAtOne_def (ϕ : ℝ → ℝ≥0∞) :
    entropySecondDerivAtOne ϕ = deriv (deriv (fun u : ℝ ↦ (ϕ u).toReal)) 1 := rfl

/-- A locally regular entropy function is an entropy function that is finite and $C^2$ on an open
neighborhood of $1$ with $\phi''(1) > 0$. -/
structure IsLocallyRegularEntropy (ϕ : ℝ → ℝ≥0∞) : Prop where
  isEntropy : IsEntropyFunction ϕ
  c2_near_one : ∃ U : Set ℝ, IsOpen U ∧ (1 : ℝ) ∈ U ∧ U ⊆ Set.Ioi 0 ∧
    (∀ u ∈ U, ϕ u ≠ ⊤) ∧ ContDiffOn ℝ 2 (fun u ↦ (ϕ u).toReal) U
  secondDeriv_pos : 0 < entropySecondDerivAtOne ϕ

/-- Kullback--Leibler entropy function $\phi_{\mathrm{KL}}(u) = u \log u - u + 1$ for $u > 0$ and
$\phi_{\mathrm{KL}}(0) = 1$. -/
def klEntropy (u : ℝ) : ℝ≥0∞ :=
  if u < 0 then ⊤
  else if u = 0 then 1
  else ENNReal.ofReal (u * Real.log u - u + 1)

/-- Pearson $\chi^2$ entropy function $\phi_{\chi^2}(u) = (u - 1)^2$ on $[0, \infty)$. -/
def chiSqEntropy (u : ℝ) : ℝ≥0∞ :=
  if u < 0 then ⊤ else ENNReal.ofReal ((u - 1) ^ 2)

/-- $\phi$-divergence $D_\phi(\pi' \| \pi)$ of $\pi'$ with respect to $\pi$:
$\int \phi(d\pi'/d\pi)\,d\pi$ when $\pi' \ll \pi$, and $+\infty$ otherwise. -/
def phiDivergence {α : Type*} [MeasurableSpace α] (ϕ : ℝ → ℝ≥0∞)
    (π' π : Measure α) : ℝ≥0∞ :=
  have := Classical.propDecidable (π' ≪ π)
  if π' ≪ π then ∫⁻ z, ϕ (π'.rnDeriv π z).toReal ∂π else ⊤

theorem phiDivergence_def {α : Type*} [MeasurableSpace α] (ϕ : ℝ → ℝ≥0∞)
    (π' π : Measure α) :
    phiDivergence ϕ π' π = (have := Classical.propDecidable (π' ≪ π)
      if π' ≪ π then ∫⁻ z, ϕ (π'.rnDeriv π z).toReal ∂π else ⊤) := rfl

/-- On $[0, \infty)$, `klEntropy` agrees with `ENNReal.ofReal ∘ InformationTheory.klFun`. -/
theorem klEntropy_of_nonneg_eq_klFun {u : ℝ} (hu : 0 ≤ u) :
    klEntropy u = ENNReal.ofReal (InformationTheory.klFun u) := by
  unfold klEntropy
  have hlt : ¬ u < 0 := not_lt.mpr hu
  split_ifs with h0
  · subst h0; simp [InformationTheory.klFun_apply]
  · rw [InformationTheory.klFun_apply]; ring_nf

/-- For finite measures $\pi'$ and $\pi$, `phiDivergence klEntropy π' π` coincides with the
canonical Kullback--Leibler divergence `InformationTheory.klDiv π' π`. -/
theorem phiDivergence_klEntropy_eq_klDiv {α : Type*} [MeasurableSpace α]
    (π' π : Measure α) [IsFiniteMeasure π'] [IsFiniteMeasure π] :
    phiDivergence klEntropy π' π = InformationTheory.klDiv π' π := by
  classical
  rw [phiDivergence_def, InformationTheory.klDiv_eq_lintegral_klFun]
  split_ifs with hac
  · refine lintegral_congr fun z ↦ ?_
    exact klEntropy_of_nonneg_eq_klFun ENNReal.toReal_nonneg
  · rfl

/-- On any measurable space, `phiDivergence chiSqEntropy π' π` coincides unconditionally with the
canonical Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv π' π`. -/
theorem phiDivergence_chiSqEntropy_eq_chiSqDiv {α : Type*} [MeasurableSpace α]
    (π' π : Measure α) :
    phiDivergence chiSqEntropy π' π = InformationTheory.chiSqDiv π' π := by
  classical
  rw [phiDivergence_def]
  split_ifs with hac
  · rw [InformationTheory.chiSqDiv_of_ac hac]
    refine lintegral_congr fun z ↦ ?_
    have hlt : ¬ (π'.rnDeriv π z).toReal < 0 := not_lt.mpr ENNReal.toReal_nonneg
    simp [chiSqEntropy, hlt]
  · exact (InformationTheory.chiSqDiv_of_not_ac hac).symm

/-- For probability measures $\pi'$ and $\pi$ and any convex nonnegative generator
$f : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ with $f(1) = 0$ and right-hand limit $f(0)$ at
$0$, `phiDivergence` of its `[0, ∞)` extension coincides with Csiszár's
`InformationTheory.fDiv f π' π`. -/
theorem phiDivergence_ofReal_eq_fDiv {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (π' π : Measure α) [IsProbabilityMeasure π'] [IsProbabilityMeasure π] :
    phiDivergence (fun u ↦ if u < 0 then ⊤ else ENNReal.ofReal (f u)) π' π =
      InformationTheory.fDiv f π' π := by
  classical
  rw [phiDivergence_def]
  split_ifs with hac
  · rw [InformationTheory.fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hac]
    refine lintegral_congr fun z ↦ ?_
    have hlt : ¬ (π'.rnDeriv π z).toReal < 0 := not_lt.mpr ENNReal.toReal_nonneg
    simp [hlt]
  · exact (InformationTheory.fDiv_of_not_ac f hac).symm

/-- Two-budget OT--$\phi$ ambiguity set $\mathcal{B}_{\varepsilon,\tau}(\mu)$. -/
def twoBudgetBall {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (Ξ : Set (WeightedTrajectory κ lam p))
    (μ : Measure (WeightedTrajectory κ lam p)) (ε τ : ℝ) :
    Set (Measure (WeightedTrajectory κ lam p)) :=
  {η | IsProbOn Ξ η ∧
    ∃ π π' : Measure (WeightedTrajectory κ lam p × WeightedTrajectory κ lam p),
      IsProbOn (Ξ ×ˢ Ξ) π ∧ IsProbOn (Ξ ×ˢ Ξ) π' ∧
      π.fst = μ ∧ π'.snd = η ∧
      phiDivergence ϕ π' π ≤ ENNReal.ofReal τ ∧
      (∫⁻ z, edist z.1 z.2 ^ p ∂π') ≤ ENNReal.ofReal (ε ^ p)}

@[simp, grind =]
theorem mem_twoBudgetBall_iff {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    {ϕ : ℝ → ℝ≥0∞} {Ξ : Set (WeightedTrajectory κ lam p)}
    {μ η : Measure (WeightedTrajectory κ lam p)} {ε τ : ℝ} :
    η ∈ twoBudgetBall p ϕ Ξ μ ε τ ↔
      IsProbOn Ξ η ∧
        ∃ π π' : Measure (WeightedTrajectory κ lam p × WeightedTrajectory κ lam p),
          IsProbOn (Ξ ×ˢ Ξ) π ∧ IsProbOn (Ξ ×ˢ Ξ) π' ∧
          π.fst = μ ∧ π'.snd = η ∧
          phiDivergence ϕ π' π ≤ ENNReal.ofReal τ ∧
          (∫⁻ z, edist z.1 z.2 ^ p ∂π') ≤ ENNReal.ofReal (ε ^ p) :=
  Iff.rfl

/-- Two-budget robust value
$V_\vartheta(\varepsilon, \tau) = \sup_{\eta \in \mathcal{B}_{\varepsilon,\tau}(\mu)}
\mathbb{E}_{X \sim \eta}[\ell(X)]$. -/
def twoBudgetRobustValue {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (Ξ : Set (WeightedTrajectory κ lam p))
    (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) : ℝ :=
  sSup ((fun η : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂η) ''
    twoBudgetBall p ϕ Ξ μ ε τ)

theorem twoBudgetRobustValue_def {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (Ξ : Set (WeightedTrajectory κ lam p))
    (μ : Measure (WeightedTrajectory κ lam p))
    (L : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) :
    twoBudgetRobustValue p ϕ Ξ μ L ε τ =
      sSup ((fun η : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂η) ''
        twoBudgetBall p ϕ Ξ μ ε τ) := rfl

/-- Empirical anchor-reweighting polytope
$Q_\phi(\tau) = \{a \in [0, \infty)^N : \sum_n w_n a_n = 1,\; \sum_n w_n \phi(a_n) \le \tau\}$. -/
def anchorReweightSet {N : ℕ} (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (τ : ℝ) : Set (Fin N → ℝ) :=
  {a | (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧
    ∑ n, ENNReal.ofReal (w n) * ϕ (a n) ≤ ENNReal.ofReal τ}

@[simp, grind =]
theorem mem_anchorReweightSet_iff {N : ℕ} {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ} {τ : ℝ}
    {a : Fin N → ℝ} :
    a ∈ anchorReweightSet ϕ w τ ↔
      (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧
        ∑ n, ENNReal.ofReal (w n) * ϕ (a n) ≤ ENNReal.ofReal τ :=
  Iff.rfl

/-- Conditional slice family $\nu' = (\nu'_1, \dots, \nu'_N) \in \mathcal{P}(\Xi)^N$ feasible for
the inner transport problem $T_a(\varepsilon)$. -/
def innerSliceFeasibleSet {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (X : Fin N → WeightedTrajectory κ lam p)
    (w a : Fin N → ℝ) (ε : ℝ) : Set (Fin N → Measure (WeightedTrajectory κ lam p)) :=
  {ν' | (∀ n, IsProbOn Ξ (ν' n)) ∧
    ∑ n, ENNReal.ofReal (w n * a n) * (∫⁻ y, edist (X n) y ^ p ∂(ν' n)) ≤
      ENNReal.ofReal (ε ^ p)}

/-- Inner conditional transport supremum $T_a(\varepsilon)$. -/
def innerTransportValue {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (X : Fin N → WeightedTrajectory κ lam p)
    (w a : Fin N → ℝ) (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun ν' : Fin N → Measure (WeightedTrajectory κ lam p) ↦
    ∑ n, w n * a n * ∫ y, L y ∂(ν' n)) '' innerSliceFeasibleSet p Ξ X w a ε)

theorem innerTransportValue_def {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} (p : ℝ)
    (Ξ : Set (WeightedTrajectory κ lam p)) (X : Fin N → WeightedTrajectory κ lam p)
    (w a : Fin N → ℝ) (L : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) :
    innerTransportValue p Ξ X w a L ε =
      sSup ((fun ν' : Fin N → Measure (WeightedTrajectory κ lam p) ↦
        ∑ n, w n * a n * ∫ y, L y ∂(ν' n)) '' innerSliceFeasibleSet p Ξ X w a ε) := rfl

/-- Small-reweighting $\ell_\infty$-ball
$A_\delta = \{a \in [0, \infty)^N : \sum_n w_n a_n = 1,\; \max_n |a_n - 1| \le \delta\}$. -/
def smallReweightSet {N : ℕ} (w : Fin N → ℝ) (δ : ℝ) : Set (Fin N → ℝ) :=
  {a | (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧ ∀ n, |a n - 1| ≤ δ}

@[simp, grind =]
theorem mem_smallReweightSet_iff {N : ℕ} {w : Fin N → ℝ} {δ : ℝ} {a : Fin N → ℝ} :
    a ∈ smallReweightSet w δ ↔
      (∀ n, 0 ≤ a n) ∧ ∑ n, w n * a n = 1 ∧ ∀ n, |a n - 1| ≤ δ := Iff.rfl

/-- Pure anchor-reweighting supremum
$R_\phi(\tau) = \sup_{a \in Q_\phi(\tau)} \sum_n w_n a_n L_n$. -/
def pureReweightValue {N : ℕ} (ϕ : ℝ → ℝ≥0∞) (w L : Fin N → ℝ) (τ : ℝ) : ℝ :=
  sSup ((fun a : Fin N → ℝ ↦ ∑ n, w n * a n * L n) '' anchorReweightSet ϕ w τ)

theorem pureReweightValue_def {N : ℕ} (ϕ : ℝ → ℝ≥0∞) (w L : Fin N → ℝ) (τ : ℝ) :
    pureReweightValue ϕ w L τ =
      sSup ((fun a : Fin N → ℝ ↦ ∑ n, w n * a n * L n) '' anchorReweightSet ϕ w τ) := rfl

/-! ### 2. Loss Regularity, Dispersion/Sensitivity Statistics, and Structured Attack -/

/-- Loss regularity assumption: sample trajectories $X_n$ lie in $\mathrm{int}(\Xi)$, and for each
parameter $\vartheta$, $L_\vartheta$ is Borel measurable, bounded on $\Xi$, and admits the
first-order expansion
$L_\vartheta(X_n + \Delta) = L_\vartheta(X_n) + \langle \nabla_X L_\vartheta(X_n), \Delta \rangle
+ o(\|\Delta\|_{\kappa,\lambda,p})$ as $\|\Delta\|_{\kappa,\lambda,p} \to 0$. -/
structure LossRegularity {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    {Param : Type*} (Ξ : Set (WeightedTrajectory κ lam p))
    (X : Fin N → WeightedTrajectory κ lam p)
    (L : Param → WeightedTrajectory κ lam p → ℝ) : Prop where
  mem_interior : ∀ n : Fin N, X n ∈ interior Ξ
  measurable_loss : ∀ ϑ : Param, Measurable (L ϑ)
  bdd_on_pathSpace : ∀ ϑ : Param, ∃ B : ℝ, ∀ x ∈ Ξ, |L ϑ x| ≤ B
  taylor_at_sample : ∀ (ϑ : Param) (n : Fin N),
    (fun Δ : WeightedTrajectory κ lam p ↦
      L ϑ (X n + Δ) - L ϑ (X n) - pathInner (pathGrad (L ϑ) (X n)) Δ) =o[𝓝 0]
        (fun Δ : WeightedTrajectory κ lam p ↦ ‖Δ‖)

/-- Weighted empirical mean loss $\bar L_w = \sum_{n=1}^N w_n L(X_n)$. -/
def weightedLossMean {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) : ℝ :=
  ∑ n : Fin N, w n * L (X n)

theorem weightedLossMean_def {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) :
    weightedLossMean w X L = ∑ n : Fin N, w n * L (X n) := rfl

/-- Weighted loss dispersion $\sigma_w = (\sum_{n=1}^N w_n (L(X_n) - \bar L_w)^2)^{1/2}$. -/
def weightedLossStd {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) : ℝ :=
  Real.sqrt (∑ n : Fin N, w n * (L (X n) - weightedLossMean w X L) ^ 2)

theorem weightedLossStd_def {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) :
    weightedLossStd w X L =
      Real.sqrt (∑ n : Fin N, w n * (L (X n) - weightedLossMean w X L) ^ 2) := rfl

/-- Aggregate first-order transport sensitivity
$\Upsilon_w = (\sum_{n=1}^N w_n \|\nabla_X L(X_n)\|_{\kappa,\lambda,p}^{\ast q})^{1/q}$. -/
def transportSensitivity {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) : ℝ :=
  let q := conjugateExp p
  (∑ n : Fin N, w n * (pathDualNorm κ lam p (pathGrad L (X n))) ^ q) ^ (1 / q)

theorem transportSensitivity_def {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) :
    transportSensitivity κ lam p w X L =
      (∑ n : Fin N, w n * (pathDualNorm κ lam p (pathGrad L (X n))) ^ conjugateExp p) ^
        (1 / conjugateExp p) := rfl

/-- Centered sample loss $Y_n = L(X_n) - \bar L_w$. -/
def centeredLoss {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (n : Fin N) : ℝ :=
  L (X n) - weightedLossMean w X L

theorem centeredLoss_def {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (n : Fin N) :
    centeredLoss w X L n = L (X n) - weightedLossMean w X L := rfl

/-- Feasible set of linear tilt step sizes $\alpha \ge 0$:
$1 + \alpha Y_n \ge 0$ for all $n$ and $\sum_n w_n \phi(1 + \alpha Y_n) \le \tau$. -/
def tiltStepFeasibleSet {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) : Set ℝ :=
  {α | 0 ≤ α ∧ (∀ n, 0 ≤ 1 + α * centeredLoss w X L n) ∧
    ∑ n, ENNReal.ofReal (w n) * ϕ (1 + α * centeredLoss w X L n) ≤ ENNReal.ofReal τ}

/-- Optimal linear tilt step $\alpha_\tau$ (`0` when $\sigma_w = 0$, and the supremum of
`tiltStepFeasibleSet` when $\sigma_w > 0$). -/
def tiltStep {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) : ℝ :=
  if 0 < weightedLossStd w X L then sSup (tiltStepFeasibleSet ϕ w X L τ) else 0

/-- First-order adversarial probability multipliers $a_n = 1 + \alpha_\tau Y_n$ (`1` when
$\sigma_w = 0$). -/
def structuredMultipliers {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) (n : Fin N) : ℝ :=
  if 0 < weightedLossStd w X L then 1 + tiltStep ϕ w X L τ * centeredLoss w X L n else 1

/-- Reweighted scenario probabilities $\widehat w_n = w_n a_n$. -/
def structuredWeights {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) (n : Fin N) : ℝ :=
  w n * structuredMultipliers ϕ w X L τ n

/-- Perturbed trajectories
$\widehat X_n = X_n + \varepsilon h(g_n) \|g_n\|_{\kappa,\lambda,p}^{\ast(q-1)}
\Upsilon_{\widehat w}^{1-q}$, reducing to $X_n$ when $\Upsilon_{\widehat w} \le 0$. -/
def structuredPaths {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) (n : Fin N) :
    WeightedTrajectory κ lam p :=
  let wHat := structuredWeights ϕ w X L τ
  let ΥHat := transportSensitivity κ lam p wHat X L
  if 0 < ΥHat then
    let q := conjugateExp p
    let g_n := pathGrad L (X n)
    let scale := ε * (pathDualNorm κ lam p g_n) ^ (q - 1) * ΥHat ^ (1 - q)
    X n + scale • pathDualMaximizer κ lam p g_n
  else X n

/-- Explicit first-order empirical adversarial law
$\widehat\eta_{\varepsilon,\tau} = \sum_{n=1}^N \widehat w_n \delta_{\widehat X_n}$. -/
def structuredAttackLaw {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) :
    Measure (WeightedTrajectory κ lam p) :=
  MeasureTheory.finiteProbMeasure (structuredPaths κ lam p ϕ w X L ε τ)
    (structuredWeights ϕ w X L τ)

theorem structuredAttackLaw_def {d T N : ℕ} (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (L : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) :
    structuredAttackLaw κ lam p ϕ w X L ε τ =
      MeasureTheory.finiteProbMeasure (structuredPaths κ lam p ϕ w X L ε τ)
        (structuredWeights ϕ w X L τ) := rfl

end Papers.arxiv_2610_07162
