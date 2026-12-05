module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Definitions for Reflected Mean-Field SDEs with Jumps (`arXiv:2606.18433`)

Formalizes the standing mathematical objects, regularity and growth assumptions, reflected
mean-field SDE with jumps, decoupled reflected SDE, and Neumann integral-PDE from Section 2
and Section 5 of Mohammed Elhachemy, *On a class of Reflected Mean-Field Stochastic Differential
Equations with jumps* (`arXiv:2606.18433`).

## Main declarations

* `Papers.«arxiv-2606.18433».NonZeroEuclidean`, `IsLevyIntensity`, `IsRichInitSubSigma`,
  `IsReflectedMFSDEFrame`: filtered probability space, continuous $d$-dim Brownian motion,
  independent Poisson random measure, and rich null-complete $\mathcal{F}_0$.
* `Papers.«arxiv-2606.18433».partialExpectation`: mean-field partial expectation $\mathbb{E}'$.
* `Papers.«arxiv-2606.18433».SimplePoissonTerm`, `simplePoissonEval`, `simplePoissonGain`,
  `IsValidSimplePoissonTerm`, `IsCompensatedPoissonIntegral`, `IsVecCompensatedPoissonIntegral`:
  $L^2$ compensated Poisson stochastic integral against $\tilde{N}(dr, de)$.
* `Papers.«arxiv-2606.18433».IsSmoothDefiningDomain`, `SatisfiesBoundaryCond`,
  `SatisfiesConvexBoundaryCond`: smooth defining function $\varphi \in C_b^2(\mathbb{R}^d)$ and
  boundary reflection inequalities.
* `Papers.«arxiv-2606.18433».SatisfiesCoeffH1`–`SatisfiesCoeffH4`: continuity, Lipschitz, and
  growth hypotheses $(\mathcal{H}.1)$–$(\mathcal{H}.4)$.
* `Papers.«arxiv-2606.18433».stieltjesOfSegment`, `IsCadlagReflectedMFSDEJumpSolution`,
  `IsContReflectedMFSDEJumpSolution`, `IsDecoupledReflectedSDESolution`, `ipdeR`, `ipdeS`,
  `ipdeL`, `SolvesNeumannIPDE`: solution predicates for the reflected MF-SDE with jumps, the
  decoupled equation, and the associated Neumann integral-PDE.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2 (`\label{sec2}`,
  `\eqref{boundary_conditions}`, $(\mathcal{H}.1)$–$(\mathcal{H}.4)$), Eq. `\eqref{eq.01}`, and
  Section 5 (`\eqref{008}`, `\eqref{ipde}`).

## Formalization notes

See `README.md#formalization-notes` for full discrepancy notes on `arXiv:2606.18433`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Probability Space, Jump Marks, Rich $\mathcal{F}_0$, and Driving Noises -/

section ProbabilityFramework

/-- The jump mark space $E = \mathbb{R}^k \setminus \{0\}$. -/
abbrev NonZeroEuclidean (k : ℕ) : Type :=
  {e : EuclideanSpace ℝ (Fin k) // e ≠ 0}

/-- A $\sigma$-finite Lévy intensity measure $\lambda$ on $E = \mathbb{R}^k \setminus \{0\}$
satisfying $\int_E (1 \wedge |e|^2)\,\lambda(de) < \infty$. -/
def IsLevyIntensity {k : ℕ} (lam : Measure (NonZeroEuclidean k)) : Prop :=
  SigmaFinite lam ∧ Integrable (fun e : NonZeroEuclidean k ↦ min (1 : ℝ) (‖e.1‖ ^ 2)) lam

/-- Characterization of `IsLevyIntensity`. -/
@[simp, grind =]
theorem isLevyIntensity_iff {k : ℕ} {lam : Measure (NonZeroEuclidean k)} :
    IsLevyIntensity lam ↔
      SigmaFinite lam ∧ Integrable (fun e : NonZeroEuclidean k ↦ min (1 : ℝ) (‖e.1‖ ^ 2)) lam :=
  Iff.rfl

/-- Sub-$\sigma$-algebra $\mathcal{F}_0 \subset \mathcal{F}$ containing all $\mathbb{P}$-null
sets and rich enough to realize every finite-second-moment law $\mathcal{P}_2(\mathbb{R}^n)$
for $n \ge 1$. -/
def IsRichInitSubSigma {Ω : Type*} (ℱ₀ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) : Prop :=
  ℱ₀ ≤ mΩ ∧
    (∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ₀] s) ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))),
        IsProbabilityMeasure μ → MemLp id 2 μ →
        ∃ ν : Ω → EuclideanSpace ℝ (Fin n),
          StronglyMeasurable[ℱ₀] ν ∧ MemLp ν 2 P ∧ P.map ν = μ)

/-- Characterization of `IsRichInitSubSigma`. -/
@[simp, grind =]
theorem isRichInitSubSigma_iff {Ω : Type*} {ℱ₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} :
    IsRichInitSubSigma ℱ₀ P ↔
      ℱ₀ ≤ mΩ ∧
        (∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ₀] s) ∧
        (∀ (n : ℕ), 0 < n →
          ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))),
            IsProbabilityMeasure μ → MemLp id 2 μ →
            ∃ ν : Ω → EuclideanSpace ℝ (Fin n),
              StronglyMeasurable[ℱ₀] ν ∧ MemLp ν 2 P ∧ P.map ν = μ) :=
  Iff.rfl

/-- Standing filtered probability framework of Section 2 (`arXiv:2606.18433`):
$(\Omega, \mathcal{F}, \mathbb{P}, (\mathcal{F}_t)_{t \ge 0})$ carrying a continuous
$d$-dimensional Brownian motion $W$, an independent Poisson random measure $N$ on
$\mathbb{R}_+ \times E$ with intensity $dt \otimes \lambda$, and a rich null-complete
sub-$\sigma$-algebra $\mathcal{F}_0$ independent of $(W, N)$ with $\mathcal{F}_0 \le \mathcal{F}_0$
and right-continuous filtration $\mathcal{F}$. -/
def IsReflectedMFSDEFrame (d k : ℕ) (T : ℝ≥0) {Ω : Type*} (ℱ₀ : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k))
    (lam : Measure (NonZeroEuclidean k)) : Prop :=
  0 < d ∧ 0 < k ∧ 0 < T ∧ IsProbabilityMeasure P ∧ IsLevyIntensity lam ∧
    IsRichInitSubSigma ℱ₀ P ∧ ℱ₀ ≤ ℱ 0 ∧ ℱ.rightCont ≤ ℱ ∧
    IsFilteredIndepPreBrownian ℱ W P ∧ (∀ j : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
    IsPoissonRandomMeasure P N (nnvolume.prod lam) ∧
    (∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B))) ∧
    (∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P) ∧
    Indep ℱ₀ (MeasurableSpace.comap (fun ω ↦ (fun j t ↦ W j t ω, N ω)) inferInstance) P ∧
    IndepFun (fun ω j t ↦ W j t ω) N P

/-- Characterization of `IsReflectedMFSDEFrame`. -/
@[simp, grind =]
theorem isReflectedMFSDEFrame_iff {d k : ℕ} {T : ℝ≥0} {Ω : Type*} {ℱ₀ mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} :
    IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam ↔
      0 < d ∧ 0 < k ∧ 0 < T ∧ IsProbabilityMeasure P ∧ IsLevyIntensity lam ∧
        IsRichInitSubSigma ℱ₀ P ∧ ℱ₀ ≤ ℱ 0 ∧ ℱ.rightCont ≤ ℱ ∧
        IsFilteredIndepPreBrownian ℱ W P ∧
        (∀ j : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
        IsPoissonRandomMeasure P N (nnvolume.prod lam) ∧
        (∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
          Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B))) ∧
        (∀ s : ℝ≥0, Indep (MeasurableSpace.comap
          (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P) ∧
        Indep ℱ₀ (MeasurableSpace.comap (fun ω ↦ (fun j t ↦ W j t ω, N ω)) inferInstance) P ∧
        IndepFun (fun ω j t ↦ W j t ω) N P :=
  Iff.rfl

/-- Mean-field partial expectation $\mathbb{E}'[\hbar(\cdot, \omega)] = \int_\Omega
\hbar(\omega', \omega)\,\mathbb{P}(d\omega')$ on the product space $\Omega \times \Omega$. -/
def partialExpectation {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (h : Ω → Ω → E) (ω : Ω) : E :=
  ∫ ω', h ω' ω ∂P

/-- Definitional expansion of `partialExpectation`. -/
theorem partialExpectation_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (h : Ω → Ω → E) (ω : Ω) :
    partialExpectation P h ω = ∫ ω', h ω' ω ∂P := by
  rfl

/-- Pointwise evaluation of `partialExpectation` on constant functions in `ω'`. -/
@[simp]
theorem partialExpectation_const_left {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) (ω : Ω) :
    partialExpectation P (fun _ ω₀ ↦ f ω₀) ω = f ω := by
  simp [partialExpectation]

end ProbabilityFramework

/-! ### 2. $L^2$ Compensated Poisson Stochastic Integral -/

section CompensatedPoissonIntegral

/-- Data for an elementary predictable jump-measure integrand on
$\mathbb{R}_{\ge 0} \times E \times \Omega$: $\eta(\omega) \mathbf{1}_{(a, b]}(r) \mathbf{1}_B(e)$.
-/
structure SimplePoissonTerm (k : ℕ) (Ω : Type*) where
  /-- Left endpoint of the time half-open interval `(tStart, tEnd]`. -/
  tStart : ℝ≥0
  /-- Right endpoint of the time half-open interval `(tStart, tEnd]`. -/
  tEnd : ℝ≥0
  /-- Measurable jump-mark set `B ⊆ E` of finite `lam`-intensity. -/
  setE : Set (NonZeroEuclidean k)
  /-- `ℱ tStart`-measurable `L²` random coefficient. -/
  coeff : Ω → ℝ

/-- Validity predicate for a `SimplePoissonTerm`: ordered endpoints, measurable finite-intensity
mark set, `ℱ tStart`-measurability, and `MemLp · 2 P`. -/
def IsValidSimplePoissonTerm {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (lam : Measure (NonZeroEuclidean k)) (P : Measure Ω)
    (term : SimplePoissonTerm k Ω) : Prop :=
  term.tStart ≤ term.tEnd ∧ MeasurableSet term.setE ∧ lam term.setE < ⊤ ∧
    StronglyMeasurable[ℱ term.tStart] term.coeff ∧ MemLp term.coeff 2 P

/-- Characterization of `IsValidSimplePoissonTerm`. -/
@[simp, grind =]
theorem isValidSimplePoissonTerm_iff {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    {term : SimplePoissonTerm k Ω} :
    IsValidSimplePoissonTerm ℱ lam P term ↔
      term.tStart ≤ term.tEnd ∧ MeasurableSet term.setE ∧ lam term.setE < ⊤ ∧
        StronglyMeasurable[ℱ term.tStart] term.coeff ∧ MemLp term.coeff 2 P :=
  Iff.rfl

/-- Pointwise evaluation of a finite list of `SimplePoissonTerm`s. -/
def simplePoissonEval {k : ℕ} {Ω : Type*} (terms : List (SimplePoissonTerm k Ω))
    (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) : ℝ :=
  (terms.map fun term ↦
    (Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ term.coeff ω) (r, e)).sum

/-- Definitional unfolding of `simplePoissonEval`. -/
theorem simplePoissonEval_def {k : ℕ} {Ω : Type*} (terms : List (SimplePoissonTerm k Ω))
    (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) :
    simplePoissonEval terms r e ω =
      (terms.map fun term ↦
        (Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator
          (fun _ ↦ term.coeff ω) (r, e)).sum := by
  rfl

/-- Elementary compensated Poisson integral of a finite list of `SimplePoissonTerm`s up to `t`. -/
def simplePoissonGain {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (terms : List (SimplePoissonTerm k Ω)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (terms.map fun term ↦
    let a := min term.tStart t
    let b := min term.tEnd t
    term.coeff ω *
      ((N ω (Set.Ioc a b ×ˢ term.setE)).toReal - ((b : ℝ) - (a : ℝ)) * (lam term.setE).toReal)).sum

/-- Definitional unfolding of `simplePoissonGain`. -/
theorem simplePoissonGain_def {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (terms : List (SimplePoissonTerm k Ω)) (t : ℝ≥0) (ω : Ω) :
    simplePoissonGain N lam terms t ω =
      (terms.map fun term ↦
        let a := min term.tStart t
        let b := min term.tEnd t
        term.coeff ω *
          ((N ω (Set.Ioc a b ×ˢ term.setE)).toReal -
            ((b : ℝ) - (a : ℝ)) * (lam term.setE).toReal)).sum := by
  rfl

/-- Characterization of the $L^2$ compensated Poisson stochastic integral
$I_t = \int_0^t \int_E H(r, e)\,\tilde{N}(dr, de)$ as an adapted càdlàg $L^2$ martingale starting
at $0$ and realized as the $L^2$ limit of `simplePoissonGain` along every approximating sequence
of valid simple predictable integrands. -/
def IsCompensatedPoissonIntegral {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k))
    (lam : Measure (NonZeroEuclidean k)) (P : Measure Ω)
    (H : ℝ≥0 → NonZeroEuclidean k → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale I ℱ P ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ I t ω)) ∧
    (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧
    (∀ t : ℝ≥0, ∃ terms : ℕ → List (SimplePoissonTerm k Ω),
      (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0)) ∧
    ∀ (t : ℝ≥0) (terms : ℕ → List (SimplePoissonTerm k Ω)),
      (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) →
      Tendsto (fun m ↦ eLpNorm
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0) →
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω - I t ω) 2 P)
        atTop (𝓝 0)

/-- Characterization of `IsCompensatedPoissonIntegral`. -/
@[simp, grind =]
theorem isCompensatedPoissonIntegral_iff {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    {H : ℝ≥0 → NonZeroEuclidean k → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ} :
    IsCompensatedPoissonIntegral ℱ N lam P H I ↔
      Martingale I ℱ P ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ I t ω)) ∧
        (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧
        (∀ t : ℝ≥0, ∃ terms : ℕ → List (SimplePoissonTerm k Ω),
          (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) ∧
          Tendsto (fun m ↦ eLpNorm
            (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
              simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
            2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0)) ∧
        ∀ (t : ℝ≥0) (terms : ℕ → List (SimplePoissonTerm k Ω)),
          (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) →
          Tendsto (fun m ↦ eLpNorm
            (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
              simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
            2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0) →
          Tendsto (fun m ↦ eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω - I t ω) 2 P)
            atTop (𝓝 0) :=
  Iff.rfl

/-- Vector-valued compensated Poisson stochastic integral defined coordinatewise on
`EuclideanSpace ℝ (Fin d)`. -/
def IsVecCompensatedPoissonIntegral {d k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k))
    (lam : Measure (NonZeroEuclidean k)) (P : Measure Ω)
    (H : ℝ≥0 → NonZeroEuclidean k → Ω → EuclideanSpace ℝ (Fin d))
    (I : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d,
    IsCompensatedPoissonIntegral ℱ N lam P
      (fun r e ω ↦ (H r e ω).ofLp i) (fun t ω ↦ (I t ω).ofLp i)

/-- Characterization of `IsVecCompensatedPoissonIntegral`. -/
@[simp, grind =]
theorem isVecCompensatedPoissonIntegral_iff {d k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    {H : ℝ≥0 → NonZeroEuclidean k → Ω → EuclideanSpace ℝ (Fin d)}
    {I : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsVecCompensatedPoissonIntegral ℱ N lam P H I ↔
      ∀ i : Fin d,
        IsCompensatedPoissonIntegral ℱ N lam P
          (fun r e ω ↦ (H r e ω).ofLp i) (fun t ω ↦ (I t ω).ofLp i) :=
  Iff.rfl

end CompensatedPoissonIntegral

/-! ### 3. Domain Geometry, Boundary Conditions, and Coefficient Hypotheses -/

section DomainAndCoefficients

/-- Domain assumption of Section 2 (`arXiv:2606.18433`, lines 131–132):
$G \subset \mathbb{R}^d$ is open, connected, bounded, and nonempty, defined by
$\varphi \in C_b^2(\mathbb{R}^d)$ with $G = \{\varphi > 0\}$, $\partial G = \{\varphi = 0\}$, and
$|D\varphi(x)| = 1$ for $x \in \partial G$. -/
def IsSmoothDefiningDomain {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOpen G ∧ IsPreconnected G ∧ Bornology.IsBounded G ∧ G.Nonempty ∧
    ContDiff ℝ 2 φ ∧
    BddAbove (Set.range fun x ↦ |φ x|) ∧
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ φ x‖) ∧
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ (fderiv ℝ φ) x‖) ∧
    (∀ x, x ∈ G ↔ 0 < φ x) ∧
    (∀ x, x ∈ frontier G ↔ φ x = 0) ∧
    (∀ x ∈ frontier G, ‖gradient φ x‖ = 1)

/-- Characterization of `IsSmoothDefiningDomain`. -/
@[simp, grind =]
theorem isSmoothDefiningDomain_iff {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothDefiningDomain G φ ↔
      IsOpen G ∧ IsPreconnected G ∧ Bornology.IsBounded G ∧ G.Nonempty ∧
        ContDiff ℝ 2 φ ∧
        BddAbove (Set.range fun x ↦ |φ x|) ∧
        BddAbove (Set.range fun x ↦ ‖fderiv ℝ φ x‖) ∧
        BddAbove (Set.range fun x ↦ ‖fderiv ℝ (fderiv ℝ φ) x‖) ∧
        (∀ x, x ∈ G ↔ 0 < φ x) ∧
        (∀ x, x ∈ frontier G ↔ φ x = 0) ∧
        (∀ x ∈ frontier G, ‖gradient φ x‖ = 1) :=
  Iff.rfl

/-- Boundary condition `\eqref{boundary_conditions}`:
$\frac{1}{2 c_0} |x - x'|^2 + (x' - x) \cdot D\varphi(x) \ge 0$ for all $x \in \partial G$ and
$x' \in \overline{G}$. -/
def SatisfiesBoundaryCond {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ x ∈ frontier G, ∀ x' ∈ closure G,
    (1 / (2 * c₀)) * ‖x - x'‖ ^ 2 + ⟪x' - x, gradient φ x⟫_ℝ ≥ 0

/-- Characterization of `SatisfiesBoundaryCond`. -/
@[simp, grind =]
theorem satisfiesBoundaryCond_iff {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ : ℝ} :
    SatisfiesBoundaryCond G φ c₀ ↔
      0 < c₀ ∧ ∀ x ∈ frontier G, ∀ x' ∈ closure G,
        (1 / (2 * c₀)) * ‖x - x'‖ ^ 2 + ⟪x' - x, gradient φ x⟫_ℝ ≥ 0 :=
  Iff.rfl

/-- Convex boundary condition ($c_0 = +\infty$ limit in Remark 1):
$(x' - x) \cdot D\varphi(x) \ge 0$ for all $x \in \partial G$ and $x' \in \overline{G}$. -/
def SatisfiesConvexBoundaryCond {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ frontier G, ∀ x' ∈ closure G, ⟪x' - x, gradient φ x⟫_ℝ ≥ 0

/-- Characterization of `SatisfiesConvexBoundaryCond`. -/
@[simp, grind =]
theorem satisfiesConvexBoundaryCond_iff {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesConvexBoundaryCond G φ ↔
      ∀ x ∈ frontier G, ∀ x' ∈ closure G, ⟪x' - x, gradient φ x⟫_ℝ ≥ 0 :=
  Iff.rfl

/-- Assumption $(\mathcal{H}.1)$: joint measurability on the product space and continuity in
$t \in [0, T]$ for fixed $(x', x, e)$ and $(\omega', \omega)$. -/
def SatisfiesCoeffH1 {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      μ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      NonZeroEuclidean k ↦ γ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
    (∀ (ωp : Ω × Ω) (x' x : EuclideanSpace ℝ (Fin d)) (e : NonZeroEuclidean k),
      ContinuousOn (fun t ↦ μ ωp t x' x) (Set.Icc 0 (T : ℝ)) ∧
      ContinuousOn (fun t ↦ σ ωp t x' x) (Set.Icc 0 (T : ℝ)) ∧
      ContinuousOn (fun t ↦ γ ωp t x' x e) (Set.Icc 0 (T : ℝ)))

/-- Characterization of `SatisfiesCoeffH1`. -/
theorem satisfiesCoeffH1_iff {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {T : ℝ≥0}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)} :
    SatisfiesCoeffH1 T μ σ γ ↔
      Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          μ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        Measurable (fun p : (Ω × Ω) × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          NonZeroEuclidean k ↦ γ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
        (∀ (ωp : Ω × Ω) (x' x : EuclideanSpace ℝ (Fin d)) (e : NonZeroEuclidean k),
          ContinuousOn (fun t ↦ μ ωp t x' x) (Set.Icc 0 (T : ℝ)) ∧
          ContinuousOn (fun t ↦ σ ωp t x' x) (Set.Icc 0 (T : ℝ)) ∧
          ContinuousOn (fun t ↦ γ ωp t x' x e) (Set.Icc 0 (T : ℝ))) :=
  Iff.rfl

/-- Assumption $(\mathcal{H}.2)$: uniform Lipschitz continuity of $\mu$ and $\sigma$ in $(x', x)$
with constant $C > 0$. -/
def SatisfiesCoeffH2 {d : ℕ} {Ω : Type*} (T : ℝ≥0) (C : ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < C ∧ ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
    ∀ x₁ x₁' x₂ x₂' : EuclideanSpace ℝ (Fin d),
      ‖μ ωp t x₁' x₁ - μ ωp t x₂' x₂‖ + ‖σ ωp t x₁' x₁ - σ ωp t x₂' x₂‖ ≤
        C * ‖x₁' - x₂'‖ + C * ‖x₁ - x₂‖

/-- Characterization of `SatisfiesCoeffH2`. -/
theorem satisfiesCoeffH2_iff {d : ℕ} {Ω : Type*} {T : ℝ≥0} {C : ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ} :
    SatisfiesCoeffH2 T C μ σ ↔
      0 < C ∧ ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        ∀ x₁ x₁' x₂ x₂' : EuclideanSpace ℝ (Fin d),
          ‖μ ωp t x₁' x₁ - μ ωp t x₂' x₂‖ + ‖σ ωp t x₁' x₁ - σ ωp t x₂' x₂‖ ≤
            C * ‖x₁' - x₂'‖ + C * ‖x₁ - x₂‖ :=
  Iff.rfl

/-- Assumption $(\mathcal{H}.3)$: $\lambda$-square-integrable Lipschitz modulus $\rho(e) \ge 0$
for the jump coefficient $\gamma$. -/
def SatisfiesCoeffH3 {d k : ℕ} {Ω : Type*} (T : ℝ≥0)
    (lam : Measure (NonZeroEuclidean k)) (ρ : NonZeroEuclidean k → ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ e, 0 ≤ ρ e) ∧ Integrable (fun e ↦ ρ e ^ 2) lam ∧
    ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      ∀ x₁ x₁' x₂ x₂' : EuclideanSpace ℝ (Fin d), ∀ e : NonZeroEuclidean k,
        ‖γ ωp t x₁' x₁ e - γ ωp t x₂' x₂ e‖ ≤ ρ e * (‖x₁' - x₂'‖ + ‖x₁ - x₂‖)

/-- Characterization of `SatisfiesCoeffH3`. -/
theorem satisfiesCoeffH3_iff {d k : ℕ} {Ω : Type*} {T : ℝ≥0}
    {lam : Measure (NonZeroEuclidean k)} {ρ : NonZeroEuclidean k → ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)} :
    SatisfiesCoeffH3 T lam ρ γ ↔
      (∀ e, 0 ≤ ρ e) ∧ Integrable (fun e ↦ ρ e ^ 2) lam ∧
        ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
          ∀ x₁ x₁' x₂ x₂' : EuclideanSpace ℝ (Fin d), ∀ e : NonZeroEuclidean k,
            ‖γ ωp t x₁' x₁ e - γ ωp t x₂' x₂ e‖ ≤ ρ e * (‖x₁' - x₂'‖ + ‖x₁ - x₂‖) :=
  Iff.rfl

/-- Assumption $(\mathcal{H}.4)$: linear growth of $\mu$, $\sigma$, and $\gamma$ with constant
$C > 0$. -/
def SatisfiesCoeffH4 {d k : ℕ} {Ω : Type*} (T : ℝ≥0) (C : ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < C ∧ ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
    ∀ (x x' : EuclideanSpace ℝ (Fin d)) (e : NonZeroEuclidean k),
      ‖μ ωp t x' x‖ + ‖σ ωp t x' x‖ ≤ C * (1 + ‖x‖ + ‖x'‖) ∧
      ‖γ ωp t x' x e‖ ≤ C * (1 + ‖x‖ + ‖x'‖ + ‖e.1‖)

/-- Characterization of `SatisfiesCoeffH4`. -/
theorem satisfiesCoeffH4_iff {d k : ℕ} {Ω : Type*} {T : ℝ≥0} {C : ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)} :
    SatisfiesCoeffH4 T C μ σ γ ↔
      0 < C ∧ ∀ (ωp : Ω × Ω), ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        ∀ (x x' : EuclideanSpace ℝ (Fin d)) (e : NonZeroEuclidean k),
          ‖μ ωp t x' x‖ + ‖σ ωp t x' x‖ ≤ C * (1 + ‖x‖ + ‖x'‖) ∧
          ‖γ ωp t x' x e‖ ≤ C * (1 + ‖x‖ + ‖x'‖ + ‖e.1‖) :=
  Iff.rfl

end DomainAndCoefficients

/-! ### 4. Stieltjes Segments, Reflected MF-SDE Solutions, and Neumann IPDE -/

section ReflectedSolutions

/-- Right-continuous monotone extension of a segment `A : ℝ≥0 → ℝ` on `[t, T]` satisfying
`A t = 0`, clamped outside `[t, T]`, bundled as a `StieltjesFunction ℝ` (defaulting to `0` if the
segment hypotheses fail). -/
def stieltjesOfSegment (A : ℝ≥0 → ℝ) (t T : ℝ≥0) : StieltjesFunction ℝ := by
  classical
  exact if h : t ≤ T ∧ A t = 0 ∧ MonotoneOn A (Set.Icc t T) ∧
      ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s then
    { toFun := fun r ↦
        if r < (t : ℝ) then 0 else if r ≤ (T : ℝ) then A r.toNNReal else A T
      mono' := by
        intro r₁ r₂ hr
        by_cases h1t : r₁ < (t : ℝ)
        · by_cases h2t : r₂ < (t : ℝ)
          · simp [h1t, h2t]
          · have hr2_ge : (t : ℝ) ≤ r₂ := le_of_not_gt h2t
            by_cases h2T : r₂ ≤ (T : ℝ)
            · simp only [h1t, ↓reduceIte, h2t, h2T]
              rw [← h.2.1]
              exact h.2.2.1 ⟨le_rfl, h.1⟩
                ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr2_ge)).mpr hr2_ge,
                  Real.toNNReal_le_iff_le_coe.mpr h2T⟩
                ((Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr2_ge)).mpr hr2_ge)
            · simp only [h1t, ↓reduceIte, h2t, h2T]
              rw [← h.2.1]
              exact h.2.2.1 ⟨le_rfl, h.1⟩ ⟨h.1, le_rfl⟩ h.1
        · have hr1_ge : (t : ℝ) ≤ r₁ := le_of_not_gt h1t
          have hr2_ge : (t : ℝ) ≤ r₂ := hr1_ge.trans hr
          have h2t : ¬ r₂ < (t : ℝ) := not_lt.mpr hr2_ge
          by_cases h1T : r₁ ≤ (T : ℝ)
          · by_cases h2T : r₂ ≤ (T : ℝ)
            · simp only [h1t, ↓reduceIte, h1T, h2t, h2T]
              exact h.2.2.1
                ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr1_ge)).mpr hr1_ge,
                  Real.toNNReal_le_iff_le_coe.mpr h1T⟩
                ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr2_ge)).mpr hr2_ge,
                  Real.toNNReal_le_iff_le_coe.mpr h2T⟩
                (Real.toNNReal_le_toNNReal hr)
            · simp only [h1t, ↓reduceIte, h1T, h2t, h2T]
              exact h.2.2.1
                ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr1_ge)).mpr hr1_ge,
                  Real.toNNReal_le_iff_le_coe.mpr h1T⟩
                ⟨h.1, le_rfl⟩ (Real.toNNReal_le_iff_le_coe.mpr h1T)
          · have h2T : ¬ r₂ ≤ (T : ℝ) := fun h2 ↦ h1T (hr.trans h2)
            simp [h1t, h1T, h2t, h2T]
      right_continuous' := by
        intro r
        by_cases hrt : r < (t : ℝ)
        · have hmem : Set.Iio (t : ℝ) ∈ 𝓝 r := isOpen_Iio.mem_nhds hrt
          have hev : ∀ᶠ x in 𝓝[Set.Ici r] r,
              (if x < (t : ℝ) then 0 else if x ≤ (T : ℝ) then A x.toNNReal else A T) = 0 := by
            filter_upwards [nhdsWithin_le_nhds hmem] with x hx
            have hxt : x < (t : ℝ) := Set.mem_Iio.mp hx
            simp [hxt]
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hrt])
        · have hr_ge : (t : ℝ) ≤ r := le_of_not_gt hrt
          by_cases hrT : r < (T : ℝ)
          · have hmem_ico : r.toNNReal ∈ Set.Ico t T :=
              ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr_ge)).mpr hr_ge,
                NNReal.coe_lt_coe.mp
                  (by rw [Real.coe_toNNReal r (t.coe_nonneg.trans hr_ge)]; exact hrT)⟩
            have hrc := (h.2.2.2 r.toNNReal hmem_ico).comp
              (continuous_real_toNNReal.continuousWithinAt (s := Set.Ici r))
              (fun x (hx : r ≤ x) ↦ Real.toNNReal_le_toNNReal hx)
            have hmemT : Set.Iio (T : ℝ) ∈ 𝓝 r := isOpen_Iio.mem_nhds hrT
            have hev : ∀ᶠ x in 𝓝[Set.Ici r] r,
                (if x < (t : ℝ) then 0 else if x ≤ (T : ℝ) then A x.toNNReal else A T) =
                  A x.toNNReal := by
              filter_upwards [nhdsWithin_le_nhds hmemT, self_mem_nhdsWithin] with x hxT hxr
              have hxt : ¬ x < (t : ℝ) := not_lt.mpr (hr_ge.trans hxr)
              simp [hxt, hxT.le]
            exact hrc.congr_of_eventuallyEq hev (by simp [hrt, hrT.le])
          · have hr_geT : (T : ℝ) ≤ r := le_of_not_gt hrT
            have hTt : ¬ (T : ℝ) < (t : ℝ) := not_lt.mpr (NNReal.coe_le_coe.mpr h.1)
            have hev : ∀ᶠ x in 𝓝[Set.Ici r] r,
                (if x < (t : ℝ) then 0 else if x ≤ (T : ℝ) then A x.toNNReal else A T) =
                  A T := by
              filter_upwards [self_mem_nhdsWithin] with x hxr
              have hx_geT : (T : ℝ) ≤ x := hr_geT.trans hxr
              have hxt : ¬ x < (t : ℝ) := not_lt.mpr ((NNReal.coe_le_coe.mpr h.1).trans hx_geT)
              by_cases hxT : x ≤ (T : ℝ)
              · have hxeq : x = (T : ℝ) := le_antisymm hxT hx_geT
                simp [hxeq, hTt]
              · simp [hxt, hxT]
            have hval :
                (if r < (t : ℝ) then 0 else if r ≤ (T : ℝ) then A r.toNNReal else A T) = A T := by
              by_cases hle : r ≤ (T : ℝ)
              · have hreq : r = (T : ℝ) := le_antisymm hle hr_geT
                simp [hreq, hTt]
              · simp [hrt, hle]
            exact continuousWithinAt_const.congr_of_eventuallyEq hev hval }
  else 0

/-- Evaluation of `stieltjesOfSegment` on `[t, T]` under valid segment hypotheses. -/
theorem stieltjesOfSegment_apply {A : ℝ≥0 → ℝ} {t T : ℝ≥0} (htT : t ≤ T) (hAt : A t = 0)
    (hmono : MonotoneOn A (Set.Icc t T))
    (hrc : ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s)
    {s : ℝ≥0} (hs1 : t ≤ s) (hs2 : s ≤ T) :
    stieltjesOfSegment A t T (s : ℝ) = A s := by
  classical
  have h : t ≤ T ∧ A t = 0 ∧ MonotoneOn A (Set.Icc t T) ∧
      ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s := ⟨htT, hAt, hmono, hrc⟩
  rw [stieltjesOfSegment]
  split_ifs
  change (if (s : ℝ) < (t : ℝ) then 0 else
    if (s : ℝ) ≤ (T : ℝ) then A (s : ℝ).toNNReal else A T) = A s
  simp [not_lt.mpr (NNReal.coe_le_coe.mpr hs1), NNReal.coe_le_coe.mpr hs2]

/-- Measure of `Set.Ioc (t : ℝ) (s : ℝ)` under `(stieltjesOfSegment A t T).measure`. -/
theorem stieltjesOfSegment_measure_Ioc {A : ℝ≥0 → ℝ} {t T : ℝ≥0} (htT : t ≤ T) (hAt : A t = 0)
    (hmono : MonotoneOn A (Set.Icc t T))
    (hrc : ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s)
    {s : ℝ≥0} (hs1 : t ≤ s) (hs2 : s ≤ T) :
    (stieltjesOfSegment A t T).measure (Set.Ioc (t : ℝ) (s : ℝ)) = ENNReal.ofReal (A s) := by
  rw [StieltjesFunction.measure_Ioc, stieltjesOfSegment_apply htT hAt hmono hrc hs1 hs2,
    stieltjesOfSegment_apply htT hAt hmono hrc le_rfl htT, hAt, sub_zero]

/-- General càdlàg solution $(X^{t,\zeta}_s, A^{t,\zeta}_s)_{t \le s \le T}$ of the reflected
mean-field SDE with jumps `\eqref{eq.01}` (allowing $A$ to be right-continuous increasing with
jumps). -/
def IsCadlagReflectedMFSDEJumpSolution {d k : ℕ} {T : ℝ≥0} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    (G : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ζ : Ω → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  t ≤ T ∧ StronglyMeasurable[ℱ t] ζ ∧ MemLp ζ 2 P ∧ (∀ᵐ ω ∂P, ζ ω ∈ closure G) ∧
    StronglyAdapted ℱ X ∧ StronglyAdapted ℱ A ∧
    (∀ᵐ ω ∂P, IsCadlag (fun s ↦ X s ω)) ∧
    (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T, X s ω ∈ closure G) ∧
    MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc t T)) 4 P ∧
    (∀ᵐ ω ∂P, A t ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc t T) ∧
      IsCadlag (fun s ↦ A s ω)) ∧
    (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T,
      A s ω = ∫ r in Set.Ioc (t : ℝ) (s : ℝ),
        (frontier G).indicator (fun _ ↦ (1 : ℝ)) (X r.toNNReal ω)
        ∂(stieltjesOfSegment (fun u ↦ A u ω) t T).measure) ∧
    let μBar := fun (r : ℝ) (ω : Ω) ↦
      partialExpectation P (fun ω' ω₀ ↦ μ (ω', ω₀) r (X r.toNNReal ω') (X r.toNNReal ω₀)) ω
    let σBar := fun (r : ℝ) (ω : Ω) ↦
      partialExpectation P (fun ω' ω₀ ↦ σ (ω', ω₀) r (X r.toNNReal ω') (X r.toNNReal ω₀)) ω
    let γBar := fun (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) ↦
      partialExpectation P
        (fun ω' ω₀ ↦ γ (ω', ω₀) r (leftLimProcess X r ω') (leftLimProcess X r ω₀) e) ω
    ∃ (I_W I_N : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ i j : Fin d, BrownianIntegrable ℱ P
        (fun r ω ↦ if t < r ∧ r ≤ T then (σBar r ω) i j else 0) ∧
        ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (I_W s ω).ofLp i = ∑ l : Fin d,
          (hF.2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal l).itoIntegral
            (fun r ω' ↦ if t < r ∧ r ≤ T then (σBar r ω') i l else 0) s ω) ∧
      IsVecCompensatedPoissonIntegral ℱ N lam P
        (fun r e ω ↦ if t < r ∧ r ≤ T then γBar r e ω else 0) I_N ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T,
        IntegrableOn (fun r ↦ μBar r ω) (Set.Ioc (t : ℝ) (s : ℝ)) volume ∧
        IntegrableOn (fun r ↦ gradient φ (X r.toNNReal ω)) (Set.Ioc (t : ℝ) (s : ℝ))
          (stieltjesOfSegment (fun u ↦ A u ω) t T).measure ∧
        X s ω = ζ ω + (∫ r in Set.Ioc (t : ℝ) (s : ℝ), μBar r ω) +
          (I_W s ω - I_W t ω) + (I_N s ω - I_N t ω) +
          ∫ r in Set.Ioc (t : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
            ∂(stieltjesOfSegment (fun u ↦ A u ω) t T).measure)

/-- Characterization of `IsCadlagReflectedMFSDEJumpSolution`. -/
theorem isCadlagReflectedMFSDEJumpSolution_iff {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ} :
    IsCadlagReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A ↔
      t ≤ T ∧ StronglyMeasurable[ℱ t] ζ ∧ MemLp ζ 2 P ∧ (∀ᵐ ω ∂P, ζ ω ∈ closure G) ∧
        StronglyAdapted ℱ X ∧ StronglyAdapted ℱ A ∧
        (∀ᵐ ω ∂P, IsCadlag (fun s ↦ X s ω)) ∧
        (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T, X s ω ∈ closure G) ∧
        MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc t T)) 4 P ∧
        (∀ᵐ ω ∂P, A t ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc t T) ∧
          IsCadlag (fun s ↦ A s ω)) ∧
        (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T,
          A s ω = ∫ r in Set.Ioc (t : ℝ) (s : ℝ),
            (frontier G).indicator (fun _ ↦ (1 : ℝ)) (X r.toNNReal ω)
            ∂(stieltjesOfSegment (fun u ↦ A u ω) t T).measure) ∧
        let μBar := fun (r : ℝ) (ω : Ω) ↦
          partialExpectation P (fun ω' ω₀ ↦ μ (ω', ω₀) r (X r.toNNReal ω') (X r.toNNReal ω₀)) ω
        let σBar := fun (r : ℝ) (ω : Ω) ↦
          partialExpectation P (fun ω' ω₀ ↦ σ (ω', ω₀) r (X r.toNNReal ω') (X r.toNNReal ω₀)) ω
        let γBar := fun (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) ↦
          partialExpectation P
            (fun ω' ω₀ ↦ γ (ω', ω₀) r (leftLimProcess X r ω') (leftLimProcess X r ω₀) e) ω
        ∃ (I_W I_N : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          (∀ i j : Fin d, BrownianIntegrable ℱ P
            (fun r ω ↦ if t < r ∧ r ≤ T then (σBar r ω) i j else 0) ∧
            ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (I_W s ω).ofLp i = ∑ l : Fin d,
              ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
                l).itoIntegral
                (fun r ω' ↦ if t < r ∧ r ≤ T then (σBar r ω') i l else 0) s ω) ∧
          IsVecCompensatedPoissonIntegral ℱ N lam P
            (fun r e ω ↦ if t < r ∧ r ≤ T then γBar r e ω else 0) I_N ∧
          (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T,
            IntegrableOn (fun r ↦ μBar r ω) (Set.Ioc (t : ℝ) (s : ℝ)) volume ∧
            IntegrableOn (fun r ↦ gradient φ (X r.toNNReal ω)) (Set.Ioc (t : ℝ) (s : ℝ))
              (stieltjesOfSegment (fun u ↦ A u ω) t T).measure ∧
            X s ω = ζ ω + (∫ r in Set.Ioc (t : ℝ) (s : ℝ), μBar r ω) +
              (I_W s ω - I_W t ω) + (I_N s ω - I_N t ω) +
              ∫ r in Set.Ioc (t : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
                ∂(stieltjesOfSegment (fun u ↦ A u ω) t T).measure) := by
  unfold IsCadlagReflectedMFSDEJumpSolution IsReflectedMFSDEFrame
  exact Iff.rfl

/-- Continuous-$A$ solution predicate matching Section 5 (line 396) and Remark 2 (line 446),
requiring in addition that $s \mapsto A_s(\omega)$ is continuous on $[t, T]$. -/
def IsContReflectedMFSDEJumpSolution {d k : ℕ} {T : ℝ≥0} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    (G : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ζ : Ω → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCadlagReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun s ↦ A s ω) (Set.Icc t T))

/-- Characterization of `IsContReflectedMFSDEJumpSolution`. -/
theorem isContReflectedMFSDEJumpSolution_iff {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ} :
    IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A ↔
      IsCadlagReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun s ↦ A s ω) (Set.Icc t T)) :=
  Iff.rfl

/-- Solution predicate for the decoupled reflected SDE `\eqref{008}` driven by a fixed process
$X^{0, x_0}$. -/
def IsDecoupledReflectedSDESolution {d k : ℕ} {T : ℝ≥0} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    (G : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ζ : Ω → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  IsContReflectedMFSDEJumpSolution hF G φ
    (fun ωp r _ x ↦ μ ωp r (X₀ r.toNNReal ωp.1) x)
    (fun ωp r _ x ↦ σ ωp r (X₀ r.toNNReal ωp.1) x)
    (fun ωp r _ x e ↦ γ ωp r (X₀ r.toNNReal ωp.1) x e)
    t ζ X A

/-- Characterization of `IsDecoupledReflectedSDESolution`. -/
theorem isDecoupledReflectedSDESolution_iff {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
    {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0} {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ} :
    IsDecoupledReflectedSDESolution hF G φ μ σ γ X₀ t ζ X A ↔
      IsContReflectedMFSDEJumpSolution hF G φ
        (fun ωp r _ x ↦ μ ωp r (X₀ r.toNNReal ωp.1) x)
        (fun ωp r _ x ↦ σ ωp r (X₀ r.toNNReal ωp.1) x)
        (fun ωp r _ x e ↦ γ ωp r (X₀ r.toNNReal ωp.1) x e)
        t ζ X A :=
  Iff.rfl

/-- Local second-order differential operator $\mathcal{R}v(t, x)$ from Section 5, integrating
`(ω', ω) ↦ μ (ω', ω) t (X₀ t ω') x` and `σ (ω', ω) t (X₀ t ω') x` jointly over `P.prod P`. -/
def ipdeR {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let σbar : Matrix (Fin d) (Fin d) ℝ :=
    ∫ ωp : Ω × Ω, σ ωp t (X₀ t.toNNReal ωp.1) x ∂(P.prod P)
  let μbar : EuclideanSpace ℝ (Fin d) :=
    ∫ ωp : Ω × Ω, μ ωp t (X₀ t.toNNReal ωp.1) x ∂(P.prod P)
  (1 / 2 : ℝ) *
    (∑ i : Fin d, ∑ j : Fin d, (σbar * σbarᵀ) i j *
      fderiv ℝ (fun y ↦ fderiv ℝ (v t) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) +
    ⟪μbar, gradient (v t) x⟫_ℝ

/-- Definitional expansion of `ipdeR`. -/
theorem ipdeR_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ipdeR P μ σ X₀ v t x =
      let σbar : Matrix (Fin d) (Fin d) ℝ :=
        ∫ ωp : Ω × Ω, σ ωp t (X₀ t.toNNReal ωp.1) x ∂(P.prod P)
      let μbar : EuclideanSpace ℝ (Fin d) :=
        ∫ ωp : Ω × Ω, μ ωp t (X₀ t.toNNReal ωp.1) x ∂(P.prod P)
      (1 / 2 : ℝ) *
        (∑ i : Fin d, ∑ j : Fin d, (σbar * σbarᵀ) i j *
          fderiv ℝ (fun y ↦ fderiv ℝ (v t) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) +
        ⟪μbar, gradient (v t) x⟫_ℝ := by
  unfold ipdeR
  rfl

/-- Nonlocal jump integral operator $\mathcal{S}v(t, x)$ from Section 5, integrating
`(ω', ω) ↦ γ (ω', ω) t (X₀ t ω') x e` jointly over `P.prod P`. -/
def ipdeS {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : Measure (NonZeroEuclidean k))
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ e : NonZeroEuclidean k,
    let γbar : EuclideanSpace ℝ (Fin d) :=
      ∫ ωp : Ω × Ω, γ ωp t (X₀ t.toNNReal ωp.1) x e ∂(P.prod P)
    (v t (x + γbar) - v t x - ⟪gradient (v t) x, γbar⟫_ℝ) ∂lam

/-- Definitional expansion of `ipdeS`. -/
theorem ipdeS_def {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : Measure (NonZeroEuclidean k))
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ipdeS P lam γ X₀ v t x =
      ∫ e : NonZeroEuclidean k,
        let γbar : EuclideanSpace ℝ (Fin d) :=
          ∫ ωp : Ω × Ω, γ ωp t (X₀ t.toNNReal ωp.1) x e ∂(P.prod P)
        (v t (x + γbar) - v t x - ⟪gradient (v t) x, γbar⟫_ℝ) ∂lam := by
  unfold ipdeS
  rfl

/-- Combined integro-differential operator $\mathcal{L} = \mathcal{R} + \mathcal{S}$. -/
def ipdeL {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : Measure (NonZeroEuclidean k))
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ipdeR P μ σ X₀ v t x + ipdeS P lam γ X₀ v t x

/-- Definitional expansion of `ipdeL`. -/
theorem ipdeL_def {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : Measure (NonZeroEuclidean k))
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ipdeL P lam μ σ γ X₀ v t x = ipdeR P μ σ X₀ v t x + ipdeS P lam γ X₀ v t x := by
  unfold ipdeL
  rfl

/-- Classical $C_b^{1,2}([0, T] \times \mathbb{R}^d)$ solution predicate for the Neumann
integral-PDE `\eqref{ipde}`, including `P.prod P` and `lam` integrability guards for the
averaged operator coefficients. -/
def SolvesNeumannIPDE {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (P : Measure Ω)
    (lam : Measure (NonZeroEuclidean k))
    (G : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ)
    (γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d))
    (X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun t ↦ v t x)) ∧
    (∀ t, ContDiff ℝ 2 (v t)) ∧
    Continuous (Function.uncurry v) ∧
    BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦ |v p.1.1 p.2|) ∧
    BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      |deriv (fun s ↦ v s p.2) p.1.1|) ∧
    BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (v p.1.1) p.2‖) ∧
    BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fderiv ℝ (v p.1.1)) p.2‖) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ G,
      Integrable (fun ωp : Ω × Ω ↦ μ ωp t (X₀ t.toNNReal ωp.1) x) (P.prod P) ∧
      (∀ i j : Fin d,
        Integrable (fun ωp : Ω × Ω ↦ σ ωp t (X₀ t.toNNReal ωp.1) x i j) (P.prod P)) ∧
      (∀ e : NonZeroEuclidean k,
        Integrable (fun ωp : Ω × Ω ↦ γ ωp t (X₀ t.toNNReal ωp.1) x e) (P.prod P)) ∧
      Integrable (fun e : NonZeroEuclidean k ↦
        let γbar : EuclideanSpace ℝ (Fin d) :=
          ∫ ωp : Ω × Ω, γ ωp t (X₀ t.toNNReal ωp.1) x e ∂(P.prod P)
        v t (x + γbar) - v t x - ⟪gradient (v t) x, γbar⟫_ℝ) lam ∧
      deriv (fun s ↦ v s x) t + ipdeL P lam μ σ γ X₀ v t x = 0) ∧
    (∀ x ∈ closure G, v (T : ℝ) x = f x) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ frontier G,
      ⟪gradient (v t) x, gradient φ x⟫_ℝ = 0)

/-- Characterization of `SolvesNeumannIPDE`. -/
theorem solvesNeumannIPDE_iff {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {T : ℝ≥0}
    {P : Measure Ω} {lam : Measure (NonZeroEuclidean k)}
    {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ}
    {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
    {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesNeumannIPDE T P lam G φ μ σ γ X₀ f v ↔
      (∀ x, Differentiable ℝ (fun t ↦ v t x)) ∧
        (∀ t, ContDiff ℝ 2 (v t)) ∧
        Continuous (Function.uncurry v) ∧
        BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          |v p.1.1 p.2|) ∧
        BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          |deriv (fun s ↦ v s p.2) p.1.1|) ∧
        BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (v p.1.1) p.2‖) ∧
        BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (fderiv ℝ (v p.1.1)) p.2‖) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ G,
          Integrable (fun ωp : Ω × Ω ↦ μ ωp t (X₀ t.toNNReal ωp.1) x) (P.prod P) ∧
          (∀ i j : Fin d,
            Integrable (fun ωp : Ω × Ω ↦ σ ωp t (X₀ t.toNNReal ωp.1) x i j) (P.prod P)) ∧
          (∀ e : NonZeroEuclidean k,
            Integrable (fun ωp : Ω × Ω ↦ γ ωp t (X₀ t.toNNReal ωp.1) x e) (P.prod P)) ∧
          Integrable (fun e : NonZeroEuclidean k ↦
            let γbar : EuclideanSpace ℝ (Fin d) :=
              ∫ ωp : Ω × Ω, γ ωp t (X₀ t.toNNReal ωp.1) x e ∂(P.prod P)
            v t (x + γbar) - v t x - ⟪gradient (v t) x, γbar⟫_ℝ) lam ∧
          deriv (fun s ↦ v s x) t + ipdeL P lam μ σ γ X₀ v t x = 0) ∧
        (∀ x ∈ closure G, v (T : ℝ) x = f x) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ frontier G,
          ⟪gradient (v t) x, gradient φ x⟫_ℝ = 0) :=
  Iff.rfl

end ReflectedSolutions

end Papers.arxiv_2606_18433
