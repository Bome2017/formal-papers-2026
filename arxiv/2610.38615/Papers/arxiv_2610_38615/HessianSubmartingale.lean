module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Kurita, Hiroshi Kori, "Diagnosing
   parameter unidentifiability in stochastic dynamics with an application to flocking models",
   arXiv:2610.38615 (v1), https://arxiv.org/abs/2610.38615. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MatrixDoob
public import Papers.arxiv_2610_38615.QMLE
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Hessian Matrix Submartingale Property and Discrete Doob Decomposition

Stochastic-process measurability, integrability, one-step conditional expectations, matrix
submartingale structure, and discrete-time Doob decomposition of the QMLE raw and log-Hessians
from `main_arxiv.tex` (arXiv:2610.38615v1).

## Main declarations

* `IsSdeMeasurable`, `isSdeMeasurable_def`, `isSdeMeasurable_of_continuous`,
  `measurable_paramPart_of_measurable`, `measurable_paramPart2_of_measurable`,
  `stronglyMeasurable_paramPart_of_adapted`, `stronglyMeasurable_paramPart2_of_adapted`,
  `IsEulerMaruyamaTrajectory`:
  state measurability of drift/diffusion derivatives and discrete Euler--Maruyama trajectories.
* `IsQmleIntegrable`, `rawHessianCondInc`, `logHessianCondInc`, `integrable_contrastGradStep`,
  `integrable_rawHessianStep`, `integrable_logHessianStep`, `integrable_contrastGrad`,
  `integrable_rawHessian`, `integrable_logHessian`, `condExp_contrastGradStep_ae_eq_zero`,
  `condExp_rawHessianStep_ae_eq`, `condExp_logHessianStep_ae_eq`:
  integrability and one-step conditional expectations of the QMLE score and Hessians.
* `rawHessianPredictable`, `rawHessianMartingale`, `logHessianPredictable`, `logHessianMartingale`,
  `stronglyMeasurable_logHessianStep_succ`, `submartingale_rawHessian`, `submartingale_logHessian`,
  `martingale_logHessianMartingale`, `ae_eq_sum_logHessianCondInc`,
  `ae_posSemidef_logHessianPredictable`, `ae_isSymm_logHessianPredictable`,
  `ae_isSymm_logHessianMartingale`, `logHessian_eq_predictable_add_martingale`:
  matrix submartingale structure and discrete-time Doob decomposition of the Hessians.

## Source correspondence

From `main_arxiv.tex` (arXiv:2610.38615v1):
* Section 2.1 (`\label{sec:qmle}`, `\label{eq:discrete_sde}`): `IsSdeMeasurable`,
  `IsEulerMaruyamaTrajectory`.
* Section 3.2 (`\label{sec:theory}`, `\label{cond:continuous_sde_assumption}`(v), Eqs. (4)--(5)):
  `IsQmleIntegrable`, `rawHessianCondInc`, `logHessianCondInc`, one-step conditional expectations,
  matrix submartingale theorems, and Doob decomposition components.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_38615

private abbrev StatePair (N d_a : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a)
private abbrev Coeff (N d_a d_p : ℕ) := EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
  EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ
private abbrev Traj (Ω : Type*) (m : ℕ) := ℕ → Ω → EuclideanSpace ℝ (Fin m)

/-! ### 1. State Measurability and Discrete Euler--Maruyama Trajectories -/

section StateMeasurability

variable {N d_a d_p : ℕ}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)

/-- Joint measurability of `a` and `σ` in $(x, y) \in \mathbb{R}^N \times \mathbb{R}^{d_a}$. -/
def IsSdeMeasurable : Prop :=
  (∀ p i, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
    a z.1 z.2 p i)) ∧
  (∀ p i, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
    σ z.1 z.2 p i))

/-- Definitional characterization of `IsSdeMeasurable`. -/
theorem isSdeMeasurable_def :
    IsSdeMeasurable a σ ↔
      (∀ p i, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
        a z.1 z.2 p i)) ∧
      (∀ p i, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
        σ z.1 z.2 p i)) := Iff.rfl

/-- Continuous drift and diffusion functions in $(x, y)$ are jointly state-measurable. -/
theorem isSdeMeasurable_of_continuous {a σ : EuclideanSpace ℝ (Fin N) →
    EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
    (ha : ∀ p i, Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      a z.1 z.2 p i))
    (hσ : ∀ p i, Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      σ z.1 z.2 p i)) : IsSdeMeasurable a σ :=
  ⟨fun p i ↦ (ha p i).measurable, fun p i ↦ (hσ p i).measurable⟩

private lemma paramPart_eq_fderiv (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart f k p = fderiv ℝ f p (EuclideanSpace.single k 1) := by
  rw [paramPart_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma measurable_paramPart_shift {Z : Type*} [MeasurableSpace Z]
    {g : Z → EuclideanSpace ℝ (Fin d_p) → ℝ} {p : EuclideanSpace ℝ (Fin d_p)}
    (M : ℕ) (k : Fin d_p) (hg_diff : ∀ z, DifferentiableAt ℝ (g z) p)
    (hg_step : ∀ m : ℕ, Measurable
      (fun z ↦ g z (p + (((m + M : ℕ) : ℝ) + 1)⁻¹ • EuclideanSpace.single k 1)))
    (hg_base : Measurable (fun z ↦ g z p)) : Measurable (fun z ↦ paramPart (g z) k p) := by
  let u : ℕ → ℝ := fun m ↦ (((m + M : ℕ) : ℝ) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝[≠] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))))
    (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
  have hslice : ∀ z, HasDerivAt
      (fun t : ℝ ↦ g z (p + t • EuclideanSpace.single k 1)) (paramPart (g z) k p) 0 := fun z ↦ by
    rw [paramPart_eq_fderiv]; exact (hg_diff z).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k 1)).const_add p)
      (by simp)
  exact measurable_of_tendsto_metrizable
    (f := fun m z ↦ (u m)⁻¹ * (g z (p + u m • EuclideanSpace.single k 1) - g z p))
    (fun m ↦ measurable_const.mul ((hg_step m).sub hg_base))
    (tendsto_pi_nhds.mpr fun z ↦
      ((hslice z).tendsto_slope_zero.comp hu).congr fun m ↦ by simp [u])

private lemma measurable_paramPart2_aux {Z : Type*} [MeasurableSpace Z]
    {g : Z → EuclideanSpace ℝ (Fin d_p) → ℝ} {Pset : Set (EuclideanSpace ℝ (Fin d_p))}
    (hPset : IsOpen Pset) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ Pset)
    (hg_c2 : ∀ z, ContDiffOn ℝ 2 (g z) Pset)
    (hg_meas : ∀ p', Measurable (fun z ↦ g z p')) (k l : Fin d_p) :
    Measurable (fun z ↦ paramPart2 (g z) k l p) := by
  have hu0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((by simpa only [zero_smul, add_zero] using
    (hu0.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add p :
    Tendsto (fun m : ℕ ↦ p + ((m : ℝ) + 1)⁻¹ • EuclideanSpace.single k 1) atTop (𝓝 p)
    ).eventually (hPset.mem_nhds hp))
  have hpart_meas : ∀ p' ∈ Pset, Measurable (fun z ↦ paramPart (g z) l p') := fun p' hp' ↦
    measurable_paramPart_shift 0 l
      (fun z ↦ ((hg_c2 z).contDiffAt (hPset.mem_nhds hp')).differentiableAt two_ne_zero)
      (fun _ ↦ hg_meas _) (hg_meas p')
  rw [show (fun z ↦ paramPart2 (g z) k l p) =
      fun z ↦ paramPart (fun p' ↦ paramPart (g z) l p') k p from funext fun z ↦ by
    rw [paramPart2_def, TauCeti.coordinateDeriv_cons, paramPart_def, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil]; rfl]
  refine measurable_paramPart_shift M k (fun z ↦ ?_)
    (fun m ↦ hpart_meas _ (hM (m + M) (Nat.le_add_left M m))) (hpart_meas p hp)
  have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (g z) y (EuclideanSpace.single l 1)) p :=
    (((hg_c2 z).contDiffAt (hPset.mem_nhds hp)).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const
  exact (by simpa only [← paramPart_eq_fderiv] using h1 :
    ContDiffAt ℝ 1 (paramPart (g z) l) p).differentiableAt one_ne_zero

private lemma stronglyMeasurable_comp_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : Traj Ω N} {Y : Traj Ω d_a}
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    {f : StatePair N d_a → ℝ} (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ f (X n ω, Y n ω)) :=
  hf.stronglyMeasurable.comp_measurable ((hX n).prodMk (hY n)).measurable

section DerivMeasurability

variable {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ} {Pset : Set (EuclideanSpace ℝ (Fin d_p))}

/-- First-order parameter partial derivatives of regular, state-measurable drift and diffusion
coefficients are measurable functions of $(x, y)$ at every $p \in \mathcal{P}$. -/
theorem measurable_paramPart_of_measurable (hreg : IsSdeRegular a σ Pset)
    (hmeas : IsSdeMeasurable a σ) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ Pset) :
    (∀ i k, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      paramPart (fun p' ↦ a z.1 z.2 p' i) k p)) ∧
    (∀ i k, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      paramPart (fun p' ↦ σ z.1 z.2 p' i) k p)) :=
  ⟨fun i k ↦ measurable_paramPart_shift 0 k
      (fun z : StatePair N d_a ↦ (hreg.contDiffAt_a z.1 z.2 i hp).differentiableAt two_ne_zero)
      (fun _ ↦ hmeas.1 _ i) (hmeas.1 p i),
   fun i k ↦ measurable_paramPart_shift 0 k
      (fun z : StatePair N d_a ↦ (hreg.contDiffAt_sigma z.1 z.2 i hp).differentiableAt two_ne_zero)
      (fun _ ↦ hmeas.2 _ i) (hmeas.2 p i)⟩

/-- Second-order parameter partial derivatives of regular, state-measurable drift and diffusion
coefficients are measurable functions of $(x, y)$ at every $p \in \mathcal{P}$. -/
theorem measurable_paramPart2_of_measurable (hreg : IsSdeRegular a σ Pset)
    (hmeas : IsSdeMeasurable a σ) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ Pset) :
    (∀ i k l, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      paramPart2 (fun p' ↦ a z.1 z.2 p' i) k l p)) ∧
    (∀ i k l, Measurable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d_a) ↦
      paramPart2 (fun p' ↦ σ z.1 z.2 p' i) k l p)) :=
  ⟨fun i k l ↦ measurable_paramPart2_aux hreg.isOpen hp
      (fun z : StatePair N d_a ↦ hreg.contDiffOn_a z.1 z.2 i) (fun p' ↦ hmeas.1 p' i) k l,
   fun i k l ↦ measurable_paramPart2_aux hreg.isOpen hp
      (fun z : StatePair N d_a ↦ hreg.contDiffOn_sigma z.1 z.2 i) (fun p' ↦ hmeas.2 p' i) k l⟩

/-- First-order parameter partial derivatives along adapted state processes $(X_n, Y_n)$ are
strongly $\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_paramPart_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
    {ℱ : Filtration ℕ mΩ} (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ)
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ Pset) (n : ℕ) :
    (∀ i k, StronglyMeasurable[ℱ n]
      (fun ω ↦ paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p)) ∧
    (∀ i k, StronglyMeasurable[ℱ n]
      (fun ω ↦ paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p)) :=
  ⟨fun i k ↦ stronglyMeasurable_comp_state hX hY
      ((measurable_paramPart_of_measurable hreg hmeas hp).1 i k) n,
   fun i k ↦ stronglyMeasurable_comp_state hX hY
      ((measurable_paramPart_of_measurable hreg hmeas hp).2 i k) n⟩

/-- Second-order parameter partial derivatives along adapted state processes $(X_n, Y_n)$ are
strongly $\mathcal{F}_n$-measurable. -/
theorem stronglyMeasurable_paramPart2_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
    {ℱ : Filtration ℕ mΩ} (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ)
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ Pset) (n : ℕ) :
    (∀ i k l, StronglyMeasurable[ℱ n]
      (fun ω ↦ paramPart2 (fun p' ↦ a (X n ω) (Y n ω) p' i) k l p)) ∧
    (∀ i k l, StronglyMeasurable[ℱ n]
      (fun ω ↦ paramPart2 (fun p' ↦ σ (X n ω) (Y n ω) p' i) k l p)) :=
  ⟨fun i k l ↦ stronglyMeasurable_comp_state hX hY
      ((measurable_paramPart2_of_measurable hreg hmeas hp).1 i k l) n,
   fun i k l ↦ stronglyMeasurable_comp_state hX hY
      ((measurable_paramPart2_of_measurable hreg hmeas hp).2 i k l) n⟩

end DerivMeasurability

end StateMeasurability

section EulerMaruyama

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ) (Δt : ℝ) (hΔt : 0 < Δt)
  (X : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a))
  (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (p_star : EuclideanSpace ℝ (Fin d_p))

/-- Discrete-time Euler--Maruyama trajectory driven by independent Gaussian Wiener increments
$\Delta W_{i,n} \sim \mathcal{N}(0, \Delta t)$ independent of $\mathcal{F}_n$. -/
def IsEulerMaruyamaTrajectory : Prop :=
  StronglyAdapted ℱ X ∧ StronglyAdapted ℱ Y ∧
  ∃ ΔW : ℕ → Ω → Fin N → ℝ, (∀ n i, Measurable (fun ω ↦ ΔW n ω i)) ∧
    (∀ n i, ProbabilityTheory.HasLaw (fun ω ↦ ΔW n ω i)
      (ProbabilityTheory.gaussianReal 0 ⟨Δt, hΔt.le⟩) P) ∧
    (∀ n, ProbabilityTheory.iIndepFun (fun i ω ↦ ΔW n ω i) P) ∧
    (∀ n i, ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ ΔW n ω i) inferInstance) (ℱ n) P) ∧
    (∀ n ω i, X (n + 1) ω i - X n ω i =
      a (X n ω) (Y n ω) p_star i * Δt + σ (X n ω) (Y n ω) p_star i * ΔW n ω i)

/-- Definitional characterization of `IsEulerMaruyamaTrajectory`. -/
theorem isEulerMaruyamaTrajectory_def :
    IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star ↔
      StronglyAdapted ℱ X ∧ StronglyAdapted ℱ Y ∧
      ∃ ΔW : ℕ → Ω → Fin N → ℝ, (∀ n i, Measurable (fun ω ↦ ΔW n ω i)) ∧
        (∀ n i, ProbabilityTheory.HasLaw (fun ω ↦ ΔW n ω i)
          (ProbabilityTheory.gaussianReal 0 ⟨Δt, hΔt.le⟩) P) ∧
        (∀ n, ProbabilityTheory.iIndepFun (fun i ω ↦ ΔW n ω i) P) ∧
        (∀ n i, ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ ΔW n ω i) inferInstance) (ℱ n) P) ∧
        (∀ n ω i, X (n + 1) ω i - X n ω i =
          a (X n ω) (Y n ω) p_star i * Δt + σ (X n ω) (Y n ω) p_star i * ΔW n ω i) := Iff.rfl

section Projections

variable {a σ Δt hΔt X Y ℱ P p_star}

/-- Strong adaptedness of the primary state trajectory `X`. -/
theorem IsEulerMaruyamaTrajectory.adapted_X
    (h : IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star) : StronglyAdapted ℱ X := h.1

/-- Strong adaptedness of the auxiliary state trajectory `Y`. -/
theorem IsEulerMaruyamaTrajectory.adapted_Y
    (h : IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star) : StronglyAdapted ℱ Y := h.2.1

end Projections

end EulerMaruyama

/-! ### 2. Integrability and One-Step Conditional Expectations -/

section IntegrabilityAndCondIncDefs

variable {N d_a d_p : ℕ}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)

section QmleIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  (X : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a))
  (P : Measure Ω) (p : EuclideanSpace ℝ (Fin d_p))

/-- Integrability of the normalized parameter derivatives in the QMLE score and Hessian at `p`. -/
def IsQmleIntegrable : Prop :=
  (∀ n i k, Integrable (fun ω ↦
    paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p / σ (X n ω) (Y n ω) p i) P) ∧
  (∀ n i k, Integrable (fun ω ↦
    paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p / σ (X n ω) (Y n ω) p i) P) ∧
  (∀ n i k l, Integrable (fun ω ↦
    paramPart2 (fun p' ↦ σ (X n ω) (Y n ω) p' i) k l p / σ (X n ω) (Y n ω) p i) P) ∧
  (∀ n i k l, Integrable (fun ω ↦
    paramPart2 (fun p' ↦ a (X n ω) (Y n ω) p' i) k l p / σ (X n ω) (Y n ω) p i) P) ∧
  (∀ n i k l, Integrable (fun ω ↦
    (paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p *
      paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P) ∧
  (∀ n i k l, Integrable (fun ω ↦
    (paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p *
      paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P) ∧
  (∀ n i k l, Integrable (fun ω ↦
    (paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p *
      paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P)

/-- Definitional characterization of `IsQmleIntegrable`. -/
theorem isQmleIntegrable_def :
    IsQmleIntegrable a σ X Y P p ↔
      (∀ n i k, Integrable (fun ω ↦
        paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p / σ (X n ω) (Y n ω) p i) P) ∧
      (∀ n i k, Integrable (fun ω ↦
        paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p / σ (X n ω) (Y n ω) p i) P) ∧
      (∀ n i k l, Integrable (fun ω ↦
        paramPart2 (fun p' ↦ σ (X n ω) (Y n ω) p' i) k l p / σ (X n ω) (Y n ω) p i) P) ∧
      (∀ n i k l, Integrable (fun ω ↦
        paramPart2 (fun p' ↦ a (X n ω) (Y n ω) p' i) k l p / σ (X n ω) (Y n ω) p i) P) ∧
      (∀ n i k l, Integrable (fun ω ↦
        (paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p *
          paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P) ∧
      (∀ n i k l, Integrable (fun ω ↦
        (paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p *
          paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P) ∧
      (∀ n i k l, Integrable (fun ω ↦
        (paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p *
          paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) l p) / (σ (X n ω) (Y n ω) p i) ^ 2) P) :=
  Iff.rfl

end QmleIntegrable

section CondInc

variable (Δt : ℝ) (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a))

/-- One-step conditional expectation increment
$\sum_{i=1}^N \sigma_{i,n}^{-2} \bigl(2 (\nabla_{\boldsymbol{p}} \sigma_{i,n})
(\nabla_{\boldsymbol{p}} \sigma_{i,n})^\top + \Delta t (\nabla_{\boldsymbol{p}} a_{i,n})
(\nabla_{\boldsymbol{p}} a_{i,n})^\top\bigr)$ of the raw Hessian at $\boldsymbol{p}$. -/
noncomputable def rawHessianCondInc (p : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  Matrix.of fun k l ↦ ∑ i : Fin N, (1 / (σ x y p i) ^ 2) *
    (2 * (paramPart (fun p' ↦ σ x y p' i) k p * paramPart (fun p' ↦ σ x y p' i) l p) +
      Δt * (paramPart (fun p' ↦ a x y p' i) k p * paramPart (fun p' ↦ a x y p' i) l p))

/-- Definitional characterization of `rawHessianCondInc`. -/
theorem rawHessianCondInc_def (p : EuclideanSpace ℝ (Fin d_p)) :
    rawHessianCondInc a σ Δt x y p = Matrix.of fun k l ↦ ∑ i : Fin N, (1 / (σ x y p i) ^ 2) *
      (2 * (paramPart (fun p' ↦ σ x y p' i) k p * paramPart (fun p' ↦ σ x y p' i) l p) +
        Δt * (paramPart (fun p' ↦ a x y p' i) k p * paramPart (fun p' ↦ a x y p' i) l p)) := rfl

/-- One-step conditional expectation increment $D(\exp(\boldsymbol{q}))^\top
\mathbb{E}[\Delta\tilde{\mathcal{H}}_n(\exp(\boldsymbol{q})) \mid \mathcal{F}_n]
D(\exp(\boldsymbol{q}))$ of the log-Hessian. -/
noncomputable def logHessianCondInc (q : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  (paramDiag (paramExp q))ᵀ * rawHessianCondInc a σ Δt x y (paramExp q) * paramDiag (paramExp q)

/-- Definitional characterization of `logHessianCondInc`. -/
theorem logHessianCondInc_def (q : EuclideanSpace ℝ (Fin d_p)) :
    logHessianCondInc a σ Δt x y q =
      (paramDiag (paramExp q))ᵀ * rawHessianCondInc a σ Δt x y (paramExp q) *
        paramDiag (paramExp q) := rfl

/-- Symmetry of `rawHessianCondInc`. -/
theorem rawHessianCondInc_isSymm (p : EuclideanSpace ℝ (Fin d_p)) :
    (rawHessianCondInc a σ Δt x y p).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, rawHessianCondInc_def, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semidefiniteness of `rawHessianCondInc` for $\Delta t > 0$. -/
theorem rawHessianCondInc_posSemidef {Δt : ℝ} (hΔt : 0 < Δt)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a))
    (p : EuclideanSpace ℝ (Fin d_p)) : (rawHessianCondInc a σ Δt x y p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using rawHessianCondInc_isSymm a σ Δt x y p
  · have hquad : star v ⬝ᵥ (rawHessianCondInc a σ Δt x y p *ᵥ v) =
        ∑ i : Fin N, (1 / (σ x y p i) ^ 2) *
          (2 * (∑ k : Fin d_p, paramPart (fun p' ↦ σ x y p' i) k p * v k) ^ 2 +
            Δt * (∑ k : Fin d_p, paramPart (fun p' ↦ a x y p' i) k p * v k) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, rawHessianCondInc_def,
        Matrix.of_apply, sq, Fintype.sum_mul_sum]
      simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hquad]; exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Symmetry of `logHessianCondInc`. -/
theorem logHessianCondInc_isSymm (q : EuclideanSpace ℝ (Fin d_p)) :
    (logHessianCondInc a σ Δt x y q).IsSymm := by
  rw [logHessianCondInc_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (rawHessianCondInc_isSymm a σ Δt x y (paramExp q)).eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness of `logHessianCondInc` for $\Delta t > 0$. -/
theorem logHessianCondInc_posSemidef {Δt : ℝ} (hΔt : 0 < Δt)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a))
    (q : EuclideanSpace ℝ (Fin d_p)) : (logHessianCondInc a σ Δt x y q).PosSemidef := by
  rw [logHessianCondInc_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (rawHessianCondInc_posSemidef a σ hΔt x y (paramExp q)).conjTranspose_mul_mul_same
      (paramDiag (paramExp q))

end CondInc

end IntegrabilityAndCondIncDefs

section ConditionalExpectations

private noncomputable def contrastGradSummand {N d_a d_p : ℕ} (a σ : Coeff N d_a d_p)
    (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))
    (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) (i : Fin N) (k : Fin d_p) : ℝ :=
  let s := σ (X n) (Y n) p i; let res := qmleResidual a Δt X Y n i p
  (1 / s - res ^ 2 / (s ^ 3 * Δt)) * paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p -
    (res / s ^ 2) * paramPart (fun p' ↦ a (X n) (Y n) p' i) k p

private noncomputable def rawHessianSummand {N d_a d_p : ℕ} (a σ : Coeff N d_a d_p)
    (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))
    (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) (i : Fin N) (k l : Fin d_p) : ℝ :=
  let s := σ (X n) (Y n) p i; let res := qmleResidual a Δt X Y n i p
  let da_k := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
  let da_l := paramPart (fun p' ↦ a (X n) (Y n) p' i) l p
  let ds_k := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
  let ds_l := paramPart (fun p' ↦ σ (X n) (Y n) p' i) l p
  (-1 / s ^ 2 + 3 * res ^ 2 / (s ^ 4 * Δt)) * (ds_k * ds_l) +
    (2 * res / s ^ 3) * (da_k * ds_l + ds_k * da_l) +
    (1 / s - res ^ 2 / (s ^ 3 * Δt)) * paramPart2 (fun p' ↦ σ (X n) (Y n) p' i) k l p -
    (res / s ^ 2) * paramPart2 (fun p' ↦ a (X n) (Y n) p' i) k l p + (Δt / s ^ 2) * (da_k * da_l)

private noncomputable def logHessianChainL₁ {d_p : ℕ} (D : Matrix (Fin d_p) (Fin d_p) ℝ) :
    Matrix (Fin d_p) (Fin d_p) ℝ →L[ℝ] Matrix (Fin d_p) (Fin d_p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Dᵀ * A * D
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp }

private noncomputable def logHessianChainL₂ {d_p : ℕ} (D : Matrix (Fin d_p) (Fin d_p) ℝ) :
    EuclideanSpace ℝ (Fin d_p) →L[ℝ] Matrix (Fin d_p) (Fin d_p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Dᵀ * Matrix.diagonal (fun k ↦ v k)
      map_add' := fun u v ↦ by
        rw [show Matrix.diagonal (fun k ↦ (u + v) k) = Matrix.diagonal (fun k ↦ u k) +
          Matrix.diagonal (fun k ↦ v k) from by
            ext k l; simp [Matrix.diagonal_apply]; split_ifs <;> simp, Matrix.mul_add]
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply,
          show Matrix.diagonal (fun k ↦ (r • v) k) = r • Matrix.diagonal (fun k ↦ v k) from by
            ext k l; simp [Matrix.diagonal_apply],
          Matrix.mul_smul] }

private lemma gaussian_increment_facts {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Δt : ℝ} (hΔt : 0 < Δt) {w : Ω → ℝ} (hw_meas : Measurable w)
    (hw_law : ProbabilityTheory.HasLaw w (ProbabilityTheory.gaussianReal 0 ⟨Δt, hΔt.le⟩) P)
    {t : ℕ} (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap w inferInstance) (ℱ t) P)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable[ℱ t] f) (hf_int : Integrable f P) :
    Integrable (fun ω ↦ f ω * w ω) P ∧ P[fun ω ↦ f ω * w ω | ℱ t] =ᵐ[P] 0 ∧
    Integrable (fun ω ↦ f ω * (1 - w ω ^ 2 / Δt)) P ∧
      P[fun ω ↦ f ω * (1 - w ω ^ 2 / Δt) | ℱ t] =ᵐ[P] 0 ∧
    Integrable (fun ω ↦ f ω * (-1 + 3 * (w ω ^ 2 / Δt))) P ∧
      P[fun ω ↦ f ω * (-1 + 3 * (w ω ^ 2 / Δt)) | ℱ t] =ᵐ[P] fun ω ↦ 2 * f ω := by
  let mW : MeasurableSpace Ω := MeasurableSpace.comap w inferInstance
  have hmW : mW ≤ mΩ := hw_meas.comap_le; have hw_mW : Measurable[mW] w := comap_measurable w
  have hmul : ∀ {g : Ω → ℝ}, StronglyMeasurable[mW] g → Integrable g P →
      Integrable (fun ω ↦ f ω * g ω) P ∧ P[fun ω ↦ f ω * g ω | ℱ t] =ᵐ[P] fun ω ↦ f ω * P[g] := by
    intro g hg_sm hg_int
    have hfg : Integrable (fun ω ↦ f ω * g ω) P :=
      (((ProbabilityTheory.IndepFun_iff_Indep g f P).mpr (ProbabilityTheory.indep_of_indep_of_le
        hindep hg_sm.measurable.comap_le hf_sm.measurable.comap_le)).integrable_mul
        hg_int hf_int).congr (ae_of_all _ fun ω ↦ mul_comm (g ω) (f ω))
    refine ⟨hfg, ?_⟩
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) hf_sm hfg hg_int,
      condExp_indep_eq (μ := P) hmW (ℱ.le t) hg_sm hindep] with ω h1 h2
    change P[f * g | ℱ t] ω = f ω * P[g]; rw [h1, Pi.mul_apply, h2]
  have hw_L2 : MemLp w 2 P := hw_law.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hw_sq_int : Integrable (fun ω ↦ w ω ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm
      (hw_mW.stronglyMeasurable.mono hmW).aestronglyMeasurable).mp hw_L2).congr
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hw_sq_mean : P[fun ω ↦ w ω ^ 2] = Δt := by
    change P[(fun x : ℝ ↦ x ^ 2) ∘ w] = Δt
    have hvar := ProbabilityTheory.variance_of_integral_eq_zero (X := id)
      (μ := ProbabilityTheory.gaussianReal 0 ⟨Δt, hΔt.le⟩)
      aemeasurable_id ProbabilityTheory.integral_id_gaussianReal
    dsimp only [id] at hvar
    rw [hw_law.integral_comp (by fun_prop), ← hvar,
      ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := ⟨Δt, hΔt.le⟩)]; rfl
  have hlin : ∀ c₁ c₂ : ℝ, Integrable (fun ω ↦ f ω * (c₁ + c₂ * (w ω ^ 2 / Δt))) P ∧
      P[fun ω ↦ f ω * (c₁ + c₂ * (w ω ^ 2 / Δt)) | ℱ t] =ᵐ[P] fun ω ↦ (c₁ + c₂) * f ω := by
    intro c₁ c₂; let g : Ω → ℝ := fun ω ↦ c₁ + c₂ * (w ω ^ 2 / Δt)
    have hg_mean : P[g] = c₁ + c₂ := by
      dsimp only [g]
      rw [integral_add (integrable_const c₁) ((hw_sq_int.div_const Δt).const_mul c₂),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_div,
        hw_sq_mean, div_self hΔt.ne', mul_one]
    obtain ⟨hi, hce⟩ := hmul (g := g)
      (measurable_const.add (measurable_const.mul (hw_mW.pow_const 2 |>.div_const Δt))
        ).stronglyMeasurable ((integrable_const c₁).add ((hw_sq_int.div_const Δt).const_mul c₂))
    exact ⟨hi, hce.trans (ae_of_all _ fun ω ↦ by dsimp only; rw [hg_mean, mul_comm])⟩
  obtain ⟨h1_int, h1_ce⟩ := hmul hw_mW.stronglyMeasurable (hw_L2.integrable one_le_two)
  have hw_mean : P[w] = 0 := hw_law.integral_eq.trans
    (by simpa using ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := ⟨Δt, hΔt.le⟩))
  obtain ⟨h2_int, h2_ce⟩ := hlin 1 (-1); obtain ⟨h3_int, h3_ce⟩ := hlin (-1) 3
  refine ⟨h1_int, h1_ce.trans (ae_of_all _ fun ω ↦ by simp [hw_mean]),
    by simpa only [sub_eq_add_neg, neg_one_mul] using h2_int,
    (by simpa only [sub_eq_add_neg, neg_one_mul] using h2_ce :
      P[fun ω ↦ f ω * (1 - w ω ^ 2 / Δt) | ℱ t] =ᵐ[P] fun ω ↦ (1 + -1) * f ω).trans
      (ae_of_all _ fun ω ↦ by simp), h3_int, h3_ce.trans (ae_of_all _ fun ω ↦ by norm_num)⟩

private lemma condExp_add_ae_eq {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g hf_lim hg_lim : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hce_f : P[f | 𝒢] =ᵐ[P] hf_lim) (hce_g : P[g | 𝒢] =ᵐ[P] hg_lim) :
    P[fun ω ↦ f ω + g ω | 𝒢] =ᵐ[P] fun ω ↦ hf_lim ω + hg_lim ω := by
  filter_upwards [condExp_add (μ := P) hf hg 𝒢, hce_f, hce_g] with ω hadd h1 h2
  change P[f + g | 𝒢] ω = hf_lim ω + hg_lim ω; rw [hadd, Pi.add_apply, h1, h2]

private lemma condExp_sub_ae_eq {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g hf_lim hg_lim : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hce_f : P[f | 𝒢] =ᵐ[P] hf_lim) (hce_g : P[g | 𝒢] =ᵐ[P] hg_lim) :
    P[fun ω ↦ f ω - g ω | 𝒢] =ᵐ[P] fun ω ↦ hf_lim ω - hg_lim ω := by
  filter_upwards [condExp_sub (μ := P) hf hg 𝒢, hce_f, hce_g] with ω hsub h1 h2
  change P[f - g | 𝒢] ω = hf_lim ω - hg_lim ω; rw [hsub, Pi.sub_apply, h1, h2]

private lemma integrable_condExp_lincomb6 {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ f₆ g₁ g₆ : Ω → ℝ}
    (h₁ : Integrable f₁ P ∧ P[f₁ | 𝒢] =ᵐ[P] g₁) (h₂ : Integrable f₂ P ∧ P[f₂ | 𝒢] =ᵐ[P] 0)
    (h₃ : Integrable f₃ P ∧ P[f₃ | 𝒢] =ᵐ[P] 0) (h₄ : Integrable f₄ P ∧ P[f₄ | 𝒢] =ᵐ[P] 0)
    (h₅ : Integrable f₅ P ∧ P[f₅ | 𝒢] =ᵐ[P] 0) (h₆ : Integrable f₆ P ∧ P[f₆ | 𝒢] =ᵐ[P] g₆) :
    Integrable (fun ω ↦ f₁ ω + 2 * f₂ ω + 2 * f₃ ω + f₄ ω - f₅ ω + f₆ ω) P ∧
      P[fun ω ↦ f₁ ω + 2 * f₂ ω + 2 * f₃ ω + f₄ ω - f₅ ω + f₆ ω | 𝒢] =ᵐ[P]
        fun ω ↦ g₁ ω + g₆ ω := by
  have h2ce : ∀ g : Ω → ℝ, P[g | 𝒢] =ᵐ[P] 0 → P[fun ω ↦ 2 * g ω | 𝒢] =ᵐ[P] (0 : Ω → ℝ) := by
    intro g hg; rw [show (fun ω ↦ 2 * g ω) = (2 : ℝ) • g from rfl]
    filter_upwards [condExp_smul (μ := P) (2 : ℝ) g 𝒢, hg] with ω hc h0
    rw [hc, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
  have i12 := h₁.1.add (h₂.1.const_mul 2); have i123 := i12.add (h₃.1.const_mul 2)
  have i1234 := i123.add h₄.1; have i12345 := i1234.sub h₅.1
  exact ⟨i12345.add h₆.1, (condExp_add_ae_eq i12345 h₆.1
    (condExp_sub_ae_eq i1234 h₅.1 (condExp_add_ae_eq i123 h₄.1
      (condExp_add_ae_eq i12 (h₃.1.const_mul 2)
        (condExp_add_ae_eq h₁.1 (h₂.1.const_mul 2) h₁.2 (h2ce _ h₂.2))
        (h2ce _ h₃.2)) h₄.2) h₅.2) h₆.2).trans
    (ae_of_all _ fun ω ↦ by simp only [Pi.zero_apply, add_zero, sub_zero])⟩

private lemma integrable_and_condExp_sum_agents {N : ℕ} {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (f g : Fin N → Ω → ℝ)
    (h : ∀ i, Integrable (f i) P ∧ P[f i | 𝒢] =ᵐ[P] g i) :
    Integrable (fun ω ↦ ∑ i : Fin N, f i ω) P ∧
      P[fun ω ↦ ∑ i : Fin N, f i ω | 𝒢] =ᵐ[P] fun ω ↦ ∑ i : Fin N, g i ω := by
  refine ⟨integrable_finsetSum Finset.univ (fun i _ ↦ (h i).1), ?_⟩
  rw [show (fun ω ↦ ∑ i : Fin N, f i ω) = ∑ i : Fin N, f i from
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ f).symm]
  filter_upwards [condExp_finsetSum (μ := P) (fun i _ ↦ (h i).1) 𝒢,
    (ae_all_iff).mpr fun i ↦ (h i).2] with ω hsum hi
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hi i

private lemma matrix_eq_sum_single {d_p : ℕ} {Ω : Type*} (Z : Ω → Matrix (Fin d_p) (Fin d_p) ℝ) :
    Z = fun ω ↦ ∑ k : Fin d_p, ∑ l : Fin d_p, Z ω k l • Matrix.single k l (1 : ℝ) := by
  ext ω a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single a (fun k _ hka ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hka]) (by simp),
    Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb]) (by simp)]; simp

private lemma euclidean_eq_sum_single {d_p : ℕ} {Ω : Type*} (Z : Ω → EuclideanSpace ℝ (Fin d_p)) :
    Z = fun ω ↦ ∑ k : Fin d_p, Z ω k • EuclideanSpace.single k (1 : ℝ) := funext fun ω ↦ by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin d_p) ℝ).sum_repr (Z ω)).symm

private lemma stronglyMeasurable_matrix_of_entries {d_p : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {Z : Ω → Matrix (Fin d_p) (Fin d_p) ℝ}
    (h : ∀ k l, StronglyMeasurable[𝒢] (fun ω ↦ Z ω k l)) : StronglyMeasurable[𝒢] Z := by
  rw [matrix_eq_sum_single Z, show (fun ω ↦
      ∑ k : Fin d_p, ∑ l : Fin d_p, Z ω k l • Matrix.single k l (1 : ℝ)) =
      ∑ k : Fin d_p, ∑ l : Fin d_p, fun ω ↦ Z ω k l • Matrix.single k l (1 : ℝ) from by
    funext ω; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦
      (Finset.sum_apply ω Finset.univ (fun l ω' ↦ Z ω' k l • Matrix.single k l (1 : ℝ))).symm]
  exact Finset.stronglyMeasurable_sum _ fun k _ ↦ Finset.stronglyMeasurable_sum _ fun l _ ↦
    (h k l).smul_const (Matrix.single k l (1 : ℝ))

private lemma stronglyMeasurable_euclidean_of_coords {d_p : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin d_p)}
    (h : ∀ k, StronglyMeasurable[𝒢] (fun ω ↦ Z ω k)) : StronglyMeasurable[𝒢] Z := by
  rw [euclidean_eq_sum_single Z, show (fun ω ↦
      ∑ k : Fin d_p, Z ω k • EuclideanSpace.single k (1 : ℝ)) =
      ∑ k : Fin d_p, fun ω ↦ Z ω k • EuclideanSpace.single k (1 : ℝ) from
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ
      (fun k ω' ↦ Z ω' k • EuclideanSpace.single k (1 : ℝ))).symm]
  exact Finset.stronglyMeasurable_sum _ fun k _ ↦
    (h k).smul_const (EuclideanSpace.single k (1 : ℝ))

private lemma integrable_cumul_of_step {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] (F step : ℕ → Ω → E)
    (h0 : ∀ ω, F 0 ω = 0) (hsucc : ∀ n ω, F (n + 1) ω = F n ω + step n ω)
    (hstep : ∀ n, Integrable (step n) P) (t : ℕ) : Integrable (F t) P := by
  induction t with
  | zero => exact (integrable_zero Ω E P).congr (ae_of_all _ fun ω ↦ (h0 ω).symm)
  | succ n ih => exact (ih.add (hstep n)).congr (ae_of_all _ fun ω ↦ (hsucc n ω).symm)

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {Pset : Set (EuclideanSpace ℝ (Fin d_p))} {Δt : ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {p_star : EuclideanSpace ℝ (Fin d_p)}
  (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ) (hΔt : 0 < Δt)
  (hp_star : p_star ∈ Pset) (hEM : IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star)
  (hint : IsQmleIntegrable a σ X Y P p_star)
include hreg hmeas hΔt hp_star hEM hint

private lemma contrastGradStep_integrable_and_condExp (t : ℕ) :
    Integrable (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P ∧
      P[fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star | ℱ t] =ᵐ[P]
        0 := by
  obtain ⟨hX, hY, ΔW, hΔW_meas, hΔW_law, hΔW_indep, hΔW_filt, hEM_eq⟩ := hEM
  have hProb : IsProbabilityMeasure P := (hΔW_indep 0).isProbabilityMeasure
  have hpart_m := measurable_paramPart_of_measurable hreg hmeas hp_star
  have hcoord : ∀ k : Fin d_p,
      Integrable (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k) P ∧
      P[fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k | ℱ t] =ᵐ[P]
        0 := fun k ↦ by
    rw [show (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k) =
        fun ω ↦ ∑ i : Fin N,
          contrastGradSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k from
      funext fun ω ↦ by rw [contrastGradStep_def, PiLp.toLp_apply]; rfl]
    obtain ⟨hi, hce⟩ := integrable_and_condExp_sum_agents (𝒢 := ℱ t) (P := P)
      (fun i ω ↦ contrastGradSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k)
      (fun _ _ ↦ 0) fun i ↦ by
      obtain ⟨_, _, h1_int, h1_ce, _⟩ := gaussian_increment_facts hΔt (hΔW_meas t i) (hΔW_law t i)
        (hΔW_filt t i) (stronglyMeasurable_comp_state hX hY
          ((hpart_m.2 i k).div (hmeas.2 p_star i)) t) (hint.1 t i k)
      obtain ⟨h2_int, h2_ce, _⟩ := gaussian_increment_facts hΔt (hΔW_meas t i) (hΔW_law t i)
        (hΔW_filt t i) (stronglyMeasurable_comp_state hX hY
          ((hpart_m.1 i k).div (hmeas.2 p_star i)) t) (hint.2.1 t i k)
      rw [show (fun ω ↦
          contrastGradSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k) = fun ω ↦
            (paramPart (fun p' ↦ σ (X t ω) (Y t ω) p' i) k p_star /
              σ (X t ω) (Y t ω) p_star i) * (1 - ΔW t ω i ^ 2 / Δt) -
            (paramPart (fun p' ↦ a (X t ω) (Y t ω) p' i) k p_star /
              σ (X t ω) (Y t ω) p_star i) * ΔW t ω i from by
        ext ω; dsimp only [contrastGradSummand]
        rw [show qmleResidual a Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t i p_star =
          σ (X t ω) (Y t ω) p_star i * ΔW t ω i by rw [qmleResidual_def, hEM_eq t ω i]; ring]
        have hs_ne := (hreg.sigma_pos (X t ω) (Y t ω) hp_star i).ne'; have hΔt_ne := hΔt.ne'
        field_simp [hs_ne, hΔt_ne]]
      exact ⟨h1_int.sub h2_int, (condExp_sub_ae_eq h1_int h2_int h1_ce h2_ce).trans
        (ae_of_all _ fun ω ↦ by simp)⟩
    exact ⟨hi, hce.trans (ae_of_all _ fun ω ↦ by simp)⟩
  have hZ_int : Integrable (fun ω ↦
      contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P := by
    rw [euclidean_eq_sum_single (fun ω ↦
      contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star)]
    exact integrable_finsetSum _ fun k _ ↦ (hcoord k).1.smul_const (EuclideanSpace.single k (1 : ℝ))
  refine ⟨hZ_int, ?_⟩
  filter_upwards [(ae_all_iff).mpr fun k ↦ by
    let ψ : EuclideanSpace ℝ (Fin d_p) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d_p ↦ ℝ) k
    filter_upwards [ψ.comp_condExp_comm (m := ℱ t) hZ_int, (hcoord k).2] with ω h1 h2
    exact h1.trans h2] with ω hω
  exact PiLp.ext fun k ↦ hω k

private lemma rawHessianStep_integrable_and_condExp (t : ℕ) :
    Integrable (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P ∧
      P[fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star | ℱ t] =ᵐ[P]
        fun ω ↦ rawHessianCondInc a σ Δt (X t ω) (Y t ω) p_star := by
  obtain ⟨hX, hY, ΔW, hΔW_meas, hΔW_law, hΔW_indep, hΔW_filt, hEM_eq⟩ := hEM
  have hProb : IsProbabilityMeasure P := (hΔW_indep 0).isProbabilityMeasure
  have hpart_m := measurable_paramPart_of_measurable hreg hmeas hp_star
  have hpart2_m := measurable_paramPart2_of_measurable hreg hmeas hp_star
  have hentry : ∀ k l : Fin d_p,
      Integrable (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k l) P ∧
      P[fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k l | ℱ t] =ᵐ[P]
        fun ω ↦ rawHessianCondInc a σ Δt (X t ω) (Y t ω) p_star k l := fun k l ↦ by
    rw [show (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k l) =
        fun ω ↦ ∑ i : Fin N,
          rawHessianSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k l from
      funext fun ω ↦ by rw [rawHessianStep_def, Matrix.of_apply]; rfl]
    obtain ⟨hi, hce⟩ := integrable_and_condExp_sum_agents (𝒢 := ℱ t) (P := P)
      (fun i ω ↦ rawHessianSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k l)
      (fun i ω ↦ (1 / (σ (X t ω) (Y t ω) p_star i) ^ 2) *
        (2 * (paramPart (fun p' ↦ σ (X t ω) (Y t ω) p' i) k p_star *
            paramPart (fun p' ↦ σ (X t ω) (Y t ω) p' i) l p_star) +
          Δt * (paramPart (fun p' ↦ a (X t ω) (Y t ω) p' i) k p_star *
            paramPart (fun p' ↦ a (X t ω) (Y t ω) p' i) l p_star))) fun i ↦ by
      have hg := fun {g : StatePair N d_a → ℝ} (hm : Measurable g)
          (hi : Integrable (fun ω ↦ g (X t ω, Y t ω)) P) ↦
        gaussian_increment_facts hΔt (hΔW_meas t i) (hΔW_law t i) (hΔW_filt t i)
          (stronglyMeasurable_comp_state hX hY hm t) hi
      let g_ss : StatePair N d_a → ℝ := fun z ↦
        (paramPart (fun p' ↦ σ z.1 z.2 p' i) k p_star *
          paramPart (fun p' ↦ σ z.1 z.2 p' i) l p_star) / (σ z.1 z.2 p_star i) ^ 2
      let g_as1 : StatePair N d_a → ℝ := fun z ↦
        (paramPart (fun p' ↦ a z.1 z.2 p' i) k p_star *
          paramPart (fun p' ↦ σ z.1 z.2 p' i) l p_star) / (σ z.1 z.2 p_star i) ^ 2
      let g_as2 : StatePair N d_a → ℝ := fun z ↦
        (paramPart (fun p' ↦ a z.1 z.2 p' i) l p_star *
          paramPart (fun p' ↦ σ z.1 z.2 p' i) k p_star) / (σ z.1 z.2 p_star i) ^ 2
      let g_d2s : StatePair N d_a → ℝ := fun z ↦
        paramPart2 (fun p' ↦ σ z.1 z.2 p' i) k l p_star / σ z.1 z.2 p_star i
      let g_d2a : StatePair N d_a → ℝ := fun z ↦
        paramPart2 (fun p' ↦ a z.1 z.2 p' i) k l p_star / σ z.1 z.2 p_star i
      let g_aa : StatePair N d_a → ℝ := fun z ↦
        (paramPart (fun p' ↦ a z.1 z.2 p' i) k p_star *
          paramPart (fun p' ↦ a z.1 z.2 p' i) l p_star) / (σ z.1 z.2 p_star i) ^ 2
      obtain ⟨_, _, _, _, h_ss_int, h_ss_ce⟩ := hg (((hpart_m.2 i k).mul (hpart_m.2 i l)).div
        ((hmeas.2 p_star i).pow_const 2)) (hint.2.2.2.2.1 t i k l)
      obtain ⟨h_as1_int, h_as1_ce, _⟩ := hg (((hpart_m.1 i k).mul (hpart_m.2 i l)).div
        ((hmeas.2 p_star i).pow_const 2)) (hint.2.2.2.2.2.1 t i k l)
      obtain ⟨h_as2_int, h_as2_ce, _⟩ := hg (((hpart_m.1 i l).mul (hpart_m.2 i k)).div
        ((hmeas.2 p_star i).pow_const 2)) (hint.2.2.2.2.2.1 t i l k)
      obtain ⟨_, _, h_d2s_int, h_d2s_ce, _⟩ := hg ((hpart2_m.2 i k l).div (hmeas.2 p_star i))
        (hint.2.2.1 t i k l)
      obtain ⟨h_d2a_int, h_d2a_ce, _⟩ := hg ((hpart2_m.1 i k l).div (hmeas.2 p_star i))
        (hint.2.2.2.1 t i k l)
      have h_aa_int : Integrable (fun ω ↦ Δt * g_aa (X t ω, Y t ω)) P :=
        (hint.2.2.2.2.2.2 t i k l).const_mul Δt
      have h_aa_ce : P[fun ω ↦ Δt * g_aa (X t ω, Y t ω) | ℱ t] =ᵐ[P]
          fun ω ↦ Δt * g_aa (X t ω, Y t ω) :=
        ae_of_all _ (congrFun (condExp_of_stronglyMeasurable (ℱ.le t)
          ((stronglyMeasurable_comp_state hX hY (((hpart_m.1 i k).mul (hpart_m.1 i l)).div
            ((hmeas.2 p_star i).pow_const 2)) t).const_mul Δt) h_aa_int))
      rw [show (fun ω ↦ rawHessianSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k l) =
          fun ω ↦ g_ss (X t ω, Y t ω) * (-1 + 3 * (ΔW t ω i ^ 2 / Δt)) +
            2 * (g_as1 (X t ω, Y t ω) * ΔW t ω i) + 2 * (g_as2 (X t ω, Y t ω) * ΔW t ω i) +
            g_d2s (X t ω, Y t ω) * (1 - ΔW t ω i ^ 2 / Δt) -
            g_d2a (X t ω, Y t ω) * ΔW t ω i + Δt * g_aa (X t ω, Y t ω) from by
        ext ω; dsimp only [rawHessianSummand, g_ss, g_as1, g_as2, g_d2s, g_d2a, g_aa]
        rw [show qmleResidual a Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t i p_star =
          σ (X t ω) (Y t ω) p_star i * ΔW t ω i by rw [qmleResidual_def, hEM_eq t ω i]; ring]
        have hs_ne := (hreg.sigma_pos (X t ω) (Y t ω) hp_star i).ne'; have hΔt_ne := hΔt.ne'
        field_simp [hs_ne, hΔt_ne]; ring]
      obtain ⟨hint6, hce6⟩ := integrable_condExp_lincomb6 ⟨h_ss_int, h_ss_ce⟩
        ⟨h_as1_int, h_as1_ce⟩ ⟨h_as2_int, h_as2_ce⟩ ⟨h_d2s_int, h_d2s_ce⟩
        ⟨h_d2a_int, h_d2a_ce⟩ ⟨h_aa_int, h_aa_ce⟩
      refine ⟨hint6, hce6.trans (ae_of_all _ fun ω ↦ ?_)⟩
      simp only [Pi.mul_apply, Pi.div_apply]; dsimp only [g_ss, g_aa]; ring
    exact ⟨hi, hce.trans (ae_of_all _ fun ω ↦ rfl)⟩
  have hZ_int : Integrable (fun ω ↦
      rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P := by
    rw [matrix_eq_sum_single (fun ω ↦
      rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star)]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (hentry k l).1.smul_const (Matrix.single k l (1 : ℝ))
  refine ⟨hZ_int, ?_⟩
  filter_upwards [(ae_all_iff).mpr fun k ↦ (ae_all_iff).mpr fun l ↦ by
    let φ : Matrix (Fin d_p) (Fin d_p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A k l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    filter_upwards [φ.comp_condExp_comm (m := ℱ t) hZ_int, (hentry k l).2] with ω h1 h2
    exact h1.trans h2] with ω hω
  ext k l; exact hω k l

private lemma logHessianStep_integrable_and_condExp (t : ℕ) :
    Integrable
        (fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) P ∧
      P[fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star) |
          ℱ t] =ᵐ[P]
        fun ω ↦ logHessianCondInc a σ Δt (X t ω) (Y t ω) (paramLog p_star) := by
  have hProb : IsProbabilityMeasure P := (hEM.2.2.choose_spec.2.2.1 0).isProbabilityMeasure
  have hexp : paramExp (paramLog p_star) = p_star :=
    paramExp_paramLog (hreg.subset_positiveOrthant hp_star)
  have hq : paramExp (paramLog p_star) ∈ Pset := by rwa [hexp]
  let D := paramDiag (paramExp (paramLog p_star))
  let L₁ := logHessianChainL₁ D; let L₂ := logHessianChainL₂ D
  obtain ⟨hraw_int, hraw_ce⟩ :=
    rawHessianStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t
  obtain ⟨hgrad_int, hgrad_ce⟩ :=
    contrastGradStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t
  rw [show (fun ω ↦
      logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) =
      fun ω ↦ L₁ (rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) +
        L₂ (contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) from by
    ext ω k l; rw [logHessianStep_eq_chain_rule hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) t hq]
    simp [L₁, L₂, logHessianChainL₁, logHessianChainL₂, D, hexp]]
  have h1_int := L₁.integrable_comp hraw_int; have h2_int := L₂.integrable_comp hgrad_int
  refine ⟨h1_int.add h2_int, ?_⟩
  have hc1 := L₁.comp_condExp_comm (m := ℱ t) hraw_int
  have hc2 := L₂.comp_condExp_comm (m := ℱ t) hgrad_int
  dsimp only [Function.comp_def] at hc1 hc2
  filter_upwards [condExp_add (μ := P) h1_int h2_int (ℱ t), hc1, hc2, hraw_ce, hgrad_ce]
    with ω hadd h1 h2 hr hg
  change P[(fun ω' ↦ L₁ (rawHessianStep a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') t p_star)) +
    (fun ω' ↦ L₂ (contrastGradStep a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') t p_star)) |
    ℱ t] ω = _
  rw [hadd, Pi.add_apply, ← h1, ← h2, hr, hg, Pi.zero_apply, map_zero, add_zero]
  simp [L₁, logHessianChainL₁, D, hexp, logHessianCondInc_def]

/-- Integrability of the one-step contrast-loss gradient at `p_star`. -/
theorem integrable_contrastGradStep (t : ℕ) :
    Integrable (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P :=
  (contrastGradStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).1

/-- Integrability of the one-step raw Hessian at `p_star`. -/
theorem integrable_rawHessianStep (t : ℕ) :
    Integrable (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P :=
  (rawHessianStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).1

/-- Integrability of the one-step log-Hessian at `paramLog p_star`. -/
theorem integrable_logHessianStep (t : ℕ) :
    Integrable
      (fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) P :=
  (logHessianStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).1

/-- Integrability of the accumulated contrast-loss gradient at `p_star`. -/
theorem integrable_contrastGrad (t : ℕ) :
    Integrable (fun ω ↦ contrastGrad a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P :=
  integrable_cumul_of_step
    (fun n ω ↦ contrastGrad a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (fun n ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (fun ω ↦ contrastGrad_zero a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) p_star)
    (fun n ω ↦ contrastGrad_succ a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (integrable_contrastGradStep hreg hmeas hΔt hp_star hEM hint) t

/-- Integrability of the accumulated raw Hessian at `p_star`. -/
theorem integrable_rawHessian (t : ℕ) :
    Integrable (fun ω ↦ rawHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) P :=
  integrable_cumul_of_step
    (fun n ω ↦ rawHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (fun n ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (fun ω ↦ rawHessian_zero a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) p_star)
    (fun n ω ↦ rawHessian_succ a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (integrable_rawHessianStep hreg hmeas hΔt hp_star hEM hint) t

/-- Integrability of the accumulated log-Hessian at `paramLog p_star`. -/
theorem integrable_logHessian (t : ℕ) :
    Integrable
      (fun ω ↦ logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) P := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  exact integrable_cumul_of_step
    (fun n ω ↦ logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n (paramLog p_star))
    (fun n ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n (paramLog p_star))
    (fun ω ↦ logHessian_zero a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) _)
    (fun n ω ↦ logHessian_succ hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) n hq)
    (integrable_logHessianStep hreg hmeas hΔt hp_star hEM hint) t

/-- Almost-sure vanishing of the conditional contrast-loss gradient increment given
$\mathcal{F}_t$. -/
theorem condExp_contrastGradStep_ae_eq_zero (t : ℕ) :
    P[fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star | ℱ t] =ᵐ[P] 0 :=
  (contrastGradStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).2

/-- Almost-sure identity $\mathbb{E}[\Delta\tilde{\mathcal{H}}_t(p^*) \mid \mathcal{F}_t] =
\mathrm{rawHessianCondInc}_t(p^*)$. -/
theorem condExp_rawHessianStep_ae_eq (t : ℕ) :
    P[fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star | ℱ t] =ᵐ[P]
      fun ω ↦ rawHessianCondInc a σ Δt (X t ω) (Y t ω) p_star :=
  (rawHessianStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).2

/-- Almost-sure identity $\mathbb{E}[\Delta\mathcal{H}_t(\log p^*) \mid \mathcal{F}_t] =
\mathrm{logHessianCondInc}_t(\log p^*)$. -/
theorem condExp_logHessianStep_ae_eq (t : ℕ) :
    P[fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star) |
        ℱ t] =ᵐ[P]
      fun ω ↦ logHessianCondInc a σ Δt (X t ω) (Y t ω) (paramLog p_star) :=
  (logHessianStep_integrable_and_condExp hreg hmeas hΔt hp_star hEM hint t).2

end ConditionalExpectations

/-! ### 3. Matrix Submartingale Structure and Doob Decomposition -/

section DoobDefs

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ) (Δt : ℝ)
  (X : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a))
  (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (p : EuclideanSpace ℝ (Fin d_p)) (t : ℕ) (ω : Ω)

/-- Predictable compensator $\tilde{\mathcal{A}}_t(\boldsymbol{p})$ in the Doob decomposition of
$\tilde{\mathcal{H}}_t(\boldsymbol{p})$. -/
noncomputable def rawHessianPredictable : Matrix (Fin d_p) (Fin d_p) ℝ :=
  MeasureTheory.matrixDoobPredictable
    (fun n ω' ↦ rawHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n p) ℱ P t ω

/-- Definitional characterization of `rawHessianPredictable`. -/
theorem rawHessianPredictable_def :
    rawHessianPredictable a σ Δt X Y ℱ P p t ω = MeasureTheory.matrixDoobPredictable
      (fun n ω' ↦ rawHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n p) ℱ P t ω := rfl

/-- Martingale component $\tilde{\mathcal{M}}_t(\boldsymbol{p})$ in the Doob decomposition of
$\tilde{\mathcal{H}}_t(\boldsymbol{p})$. -/
noncomputable def rawHessianMartingale : Matrix (Fin d_p) (Fin d_p) ℝ :=
  MeasureTheory.matrixDoobMartingale
    (fun n ω' ↦ rawHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n p) ℱ P t ω

/-- Definitional characterization of `rawHessianMartingale`. -/
theorem rawHessianMartingale_def :
    rawHessianMartingale a σ Δt X Y ℱ P p t ω = MeasureTheory.matrixDoobMartingale
      (fun n ω' ↦ rawHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n p) ℱ P t ω := rfl

/-- Predictable compensator $\mathcal{A}_t(\log \boldsymbol{p})$ in the Doob decomposition of
$\mathcal{H}_t(\log \boldsymbol{p})$. -/
noncomputable def logHessianPredictable : Matrix (Fin d_p) (Fin d_p) ℝ :=
  MeasureTheory.matrixDoobPredictable
    (fun n ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n (paramLog p)) ℱ P t ω

/-- Definitional characterization of `logHessianPredictable`. -/
theorem logHessianPredictable_def :
    logHessianPredictable a σ Δt X Y ℱ P p t ω = MeasureTheory.matrixDoobPredictable
      (fun n ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n (paramLog p))
      ℱ P t ω := rfl

/-- Martingale component $\mathcal{M}_t(\log \boldsymbol{p})$ in the Doob decomposition of
$\mathcal{H}_t(\log \boldsymbol{p})$. -/
noncomputable def logHessianMartingale : Matrix (Fin d_p) (Fin d_p) ℝ :=
  MeasureTheory.matrixDoobMartingale
    (fun n ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n (paramLog p)) ℱ P t ω

/-- Definitional characterization of `logHessianMartingale`. -/
theorem logHessianMartingale_def :
    logHessianMartingale a σ Δt X Y ℱ P p t ω = MeasureTheory.matrixDoobMartingale
      (fun n ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n (paramLog p))
      ℱ P t ω := rfl

/-- Exact pathwise Doob decomposition $\mathcal{H}_t(\log \boldsymbol{p}) =
\mathcal{A}_t(\log \boldsymbol{p}) + \mathcal{M}_t(\log \boldsymbol{p})$. -/
theorem logHessian_eq_predictable_add_martingale :
    logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p) =
      logHessianPredictable a σ Δt X Y ℱ P p t ω +
        logHessianMartingale a σ Δt X Y ℱ P p t ω :=
  (MeasureTheory.matrixDoobPredictable_add_martingale
    (fun n ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n (paramLog p))
    ℱ P t ω).symm

end DoobDefs

section SubmartingaleAndDoob

private lemma stronglyAdapted_cumul_of_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] {F step : ℕ → Ω → E}
    (h0 : ∀ ω, F 0 ω = 0) (hsucc : ∀ n ω, F (n + 1) ω = F n ω + step n ω)
    (hstep : ∀ n, StronglyMeasurable[ℱ (n + 1)] (step n)) : StronglyAdapted ℱ F
  | 0 => by rw [show F 0 = fun _ ↦ 0 from funext h0]; exact stronglyMeasurable_const
  | n + 1 => by
      rw [show F (n + 1) = F n + step n from funext (hsucc n)]
      exact ((stronglyAdapted_cumul_of_step h0 hsucc hstep n).mono (ℱ.mono (Nat.le_succ n))).add
        (hstep n)

private lemma submartingale_of_step_condInc {d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F step inc : ℕ → Ω → Matrix (Fin d_p) (Fin d_p) ℝ}
    (hadapt : StronglyAdapted ℱ F) (hint : ∀ n, Integrable (F n) P)
    (hsucc : ∀ n ω, F (n + 1) ω = F n ω + step n ω)
    (hce : ∀ n, P[step n | ℱ n] =ᵐ[P] inc n) (hpsd : ∀ n ω, (inc n ω).PosSemidef) :
    Submartingale F ℱ P := by
  refine submartingale_of_condExp_sub_nonneg_nat hadapt hint fun t ↦ ?_
  rw [show F (t + 1) - F t = step t from
    funext fun ω ↦ by rw [Pi.sub_apply, hsucc t ω, add_sub_cancel_left]]
  filter_upwards [hce t] with ω hω
  rw [Pi.zero_apply, hω, Matrix.nonneg_iff_posSemidef]; exact hpsd t ω

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {Pset : Set (EuclideanSpace ℝ (Fin d_p))} {Δt : ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {p_star : EuclideanSpace ℝ (Fin d_p)}
  (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ) (hΔt : 0 < Δt)
  (hp_star : p_star ∈ Pset) (hEM : IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star)
  (hint : IsQmleIntegrable a σ X Y P p_star)

private lemma stronglyMeasurable_steps_succ (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ) (hΔt : 0 < Δt)
    (hp_star : p_star ∈ Pset) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) ∧
      StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) := by
  have hle := ℱ.mono (Nat.le_succ t)
  have hpart := stronglyMeasurable_paramPart_of_adapted hreg hmeas hX hY hp_star t
  have hpart2 := stronglyMeasurable_paramPart2_of_adapted hreg hmeas hX hY hp_star t
  have hres : ∀ i, Measurable[ℱ (t + 1)]
      (fun ω ↦ qmleResidual a Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t i p_star) := fun i ↦ by
    have hX1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp_stronglyMeasurable
      (hX (t + 1))
    have hX0 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp_stronglyMeasurable
      (hX t)).mono hle
    have ha0 := (stronglyMeasurable_comp_state hX hY (hmeas.1 p_star i) t).mono hle
    rw [show (fun ω ↦ qmleResidual a Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t i p_star) =
        fun ω ↦ X (t + 1) ω i - X t ω i - a (X t ω) (Y t ω) p_star i * Δt from
      funext fun ω ↦ qmleResidual_def a Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t i p_star]
    exact (hX1.measurable.sub hX0.measurable).sub (ha0.measurable.mul_const Δt)
  have hs : ∀ i, Measurable[ℱ (t + 1)] (fun ω ↦ σ (X t ω) (Y t ω) p_star i) := fun i ↦
    ((stronglyMeasurable_comp_state hX hY (hmeas.2 p_star i) t).mono hle).measurable
  have hgrad : StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) := by
    refine stronglyMeasurable_euclidean_of_coords fun k ↦ ?_
    rw [show (fun ω ↦ contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k) =
        fun ω ↦ ∑ i : Fin N, contrastGradSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k
      from funext fun ω ↦ by rw [contrastGradStep_def, PiLp.toLp_apply]; rfl]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_const.div (hs i)).sub
        (((hres i).pow_const 2).div (((hs i).pow_const 3).mul_const Δt))).mul
        ((hpart.2 i k).mono hle).measurable).sub
        (((hres i).div ((hs i).pow_const 2)).mul ((hpart.1 i k).mono hle).measurable)
      ).stronglyMeasurable
  have hraw : StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) := by
    refine stronglyMeasurable_matrix_of_entries fun k l ↦ ?_
    rw [show (fun ω ↦ rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star k l) =
        fun ω ↦ ∑ i : Fin N, rawHessianSummand a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star i k l
      from funext fun ω ↦ by rw [rawHessianStep_def, Matrix.of_apply]; rfl]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).stronglyMeasurable
    have hda1 := ((hpart.1 i k).mono hle).measurable
    have hda2 := ((hpart.1 i l).mono hle).measurable
    have hds1 := ((hpart.2 i k).mono hle).measurable
    have hds2 := ((hpart.2 i l).mono hle).measurable
    exact (((((measurable_const.div ((hs i).pow_const 2)).add
      ((measurable_const.mul ((hres i).pow_const 2)).div (((hs i).pow_const 4).mul_const Δt))).mul
      (hds1.mul hds2)).add (((measurable_const.mul (hres i)).div ((hs i).pow_const 3)).mul
        ((hda1.mul hds2).add (hds1.mul hda2)))).add
      (((measurable_const.div (hs i)).sub
        (((hres i).pow_const 2).div (((hs i).pow_const 3).mul_const Δt))).mul
        ((hpart2.2 i k l).mono hle).measurable)).sub
      (((hres i).div ((hs i).pow_const 2)).mul ((hpart2.1 i k l).mono hle).measurable) |>.add
      ((measurable_const.div ((hs i).pow_const 2)).mul (hda1.mul hda2))
  have hexp : paramExp (paramLog p_star) = p_star :=
    paramExp_paramLog (hreg.subset_positiveOrthant hp_star)
  have hq : paramExp (paramLog p_star) ∈ Pset := by rwa [hexp]
  let D := paramDiag (paramExp (paramLog p_star))
  let L₁ := logHessianChainL₁ D; let L₂ := logHessianChainL₂ D
  refine ⟨hraw, ?_⟩
  rw [show (fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) =
      fun ω ↦ L₁ (rawHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) +
        L₂ (contrastGradStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) from by
    ext ω k l; rw [logHessianStep_eq_chain_rule hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) t hq]
    simp [L₁, L₂, logHessianChainL₁, logHessianChainL₂, D, hexp]]
  exact (L₁.continuous.comp_stronglyMeasurable hraw).add
    (L₂.continuous.comp_stronglyMeasurable hgrad)

/-- Strong $\mathcal{F}_{t+1}$-measurability of the one-step log-Hessian increment
`logHessianStep` at `paramLog p_star`. -/
theorem stronglyMeasurable_logHessianStep_succ
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ) (hΔt : 0 < Δt)
    (hp_star : p_star ∈ Pset) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) :=
  (stronglyMeasurable_steps_succ hX hY hreg hmeas hΔt hp_star t).2

include hreg hmeas hΔt hp_star hEM hint

section ProbTheorems

variable [IsProbabilityMeasure P]

/-- The raw Hessian process $t \mapsto \tilde{\mathcal{H}}_t(\boldsymbol{p}^*)$ at `p_star` is a
matrix-valued submartingale. -/
theorem submartingale_rawHessian :
    Submartingale (fun t ω ↦
      rawHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t p_star) ℱ P :=
  submartingale_of_step_condInc
    (stronglyAdapted_cumul_of_step
      (fun ω ↦ rawHessian_zero a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) p_star)
      (fun n ω ↦ rawHessian_succ a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
      fun n ↦
        (stronglyMeasurable_steps_succ hEM.adapted_X hEM.adapted_Y hreg hmeas hΔt hp_star n).1)
    (integrable_rawHessian hreg hmeas hΔt hp_star hEM hint)
    (fun n ω ↦ rawHessian_succ a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) n p_star)
    (condExp_rawHessianStep_ae_eq hreg hmeas hΔt hp_star hEM hint)
    (fun n ω ↦ rawHessianCondInc_posSemidef a σ hΔt (X n ω) (Y n ω) p_star)

/-- The log-Hessian process $t \mapsto \mathcal{H}_t(\boldsymbol{q}^*)$ at
$\boldsymbol{q}^* = \log \boldsymbol{p}^*$ is a matrix-valued submartingale. -/
theorem submartingale_logHessian :
    Submartingale
      (fun t ω ↦ logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)) ℱ P := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  exact submartingale_of_step_condInc
    (stronglyAdapted_cumul_of_step
      (fun ω ↦ logHessian_zero a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) _)
      (fun n ω ↦ logHessian_succ hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) n hq)
      fun n ↦ stronglyMeasurable_logHessianStep_succ hEM.adapted_X hEM.adapted_Y
        hreg hmeas hΔt hp_star n)
    (integrable_logHessian hreg hmeas hΔt hp_star hEM hint)
    (fun n ω ↦ logHessian_succ hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) n hq)
    (condExp_logHessianStep_ae_eq hreg hmeas hΔt hp_star hEM hint)
    (fun n ω ↦ logHessianCondInc_posSemidef a σ hΔt (X n ω) (Y n ω) (paramLog p_star))

/-- The martingale component `logHessianMartingale` at `p_star` is a matrix-valued martingale. -/
theorem martingale_logHessianMartingale :
    Martingale (logHessianMartingale a σ Δt X Y ℱ P p_star) ℱ P :=
  MeasureTheory.martingale_matrixDoobMartingale
    (submartingale_logHessian hreg hmeas hΔt hp_star hEM hint)

end ProbTheorems

/-- Almost-sure representation of `logHessianPredictable` at `p_star` as the sum of one-step
conditional log-Hessian increments. -/
theorem ae_eq_sum_logHessianCondInc (t : ℕ) :
    ∀ᵐ ω ∂P, logHessianPredictable a σ Δt X Y ℱ P p_star t ω =
      ∑ k ∈ Finset.range t, logHessianCondInc a σ Δt (X k ω) (Y k ω) (paramLog p_star) := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  induction t with
  | zero =>
      exact ae_of_all _ fun ω ↦ by
        simp [logHessianPredictable_def, MeasureTheory.matrixDoobPredictable_zero]
  | succ n ih =>
      have hdiff : (fun ω' ↦ logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') (n + 1)
          (paramLog p_star) - logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n
          (paramLog p_star)) = fun ω' ↦ logHessianStep a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') n
          (paramLog p_star) := funext fun ω' ↦ by
        rw [logHessian_succ hreg hΔt (fun m ↦ X m ω') (fun m ↦ Y m ω') n hq, add_sub_cancel_left]
      filter_upwards [ih, condExp_logHessianStep_ae_eq hreg hmeas hΔt hp_star hEM hint n]
        with ω h1 h2
      rw [logHessianPredictable_def, MeasureTheory.matrixDoobPredictable_succ,
        ← logHessianPredictable_def, h1, hdiff, h2, Finset.sum_range_succ]

/-- Almost-sure positive semidefiniteness of `logHessianPredictable` at `p_star`. -/
theorem ae_posSemidef_logHessianPredictable (t : ℕ) :
    ∀ᵐ ω ∂P, (logHessianPredictable a σ Δt X Y ℱ P p_star t ω).PosSemidef := by
  filter_upwards [ae_eq_sum_logHessianCondInc hreg hmeas hΔt hp_star hEM hint t] with ω hω
  rw [hω, ← Matrix.nonneg_iff_posSemidef]; refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.nonneg_iff_posSemidef]
  exact logHessianCondInc_posSemidef a σ hΔt (X k ω) (Y k ω) (paramLog p_star)

/-- Almost-sure symmetry of `logHessianPredictable` at `p_star`. -/
theorem ae_isSymm_logHessianPredictable (t : ℕ) :
    ∀ᵐ ω ∂P, (logHessianPredictable a σ Δt X Y ℱ P p_star t ω).IsSymm := by
  filter_upwards [ae_posSemidef_logHessianPredictable hreg hmeas hΔt hp_star hEM hint t]
    with ω hω
  exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian

/-- Almost-sure symmetry of `logHessianMartingale` at `p_star`. -/
theorem ae_isSymm_logHessianMartingale (t : ℕ) :
    ∀ᵐ ω ∂P, (logHessianMartingale a σ Δt X Y ℱ P p_star t ω).IsSymm := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  exact MeasureTheory.ae_isSymm_matrixDoobMartingale
    (integrable_logHessian hreg hmeas hΔt hp_star hEM hint)
    (fun n ↦ ae_of_all _ fun ω ↦
      logHessian_isSymm hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) n hq) t

end SubmartingaleAndDoob

end Papers.arxiv_2610_38615
