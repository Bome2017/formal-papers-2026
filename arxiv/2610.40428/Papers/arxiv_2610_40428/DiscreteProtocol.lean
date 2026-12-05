module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Discrete-Time Teleported Protocol and Exact Work Identities

This module formalizes the finite-step discrete-time teleported free energy protocol and its
exact nonequilibrium work and marginal identities for arbitrary step counts $K \in \mathbb{N}$
from `paper.tex` (Appendix A, Eqs. (28)–(29) / ,
). The Euclidean $C^1$ Jacobian bridge, Dirac-plus-density Radon–Nikodym
teleport factors, shifted-harmonic witness, and infinitesimal continuum expansions live in
`Papers.arxiv_2610_40428.DiscreteProtocolKernels`.

## Main declarations

* `Papers.arxiv_2610_40428.boltzmannDensity`, `Papers.arxiv_2610_40428.boltzmannMeasure`,
  `Papers.arxiv_2610_40428.partitionFun`, `Papers.arxiv_2610_40428.partitionFunReal`,
  `Papers.arxiv_2610_40428.eqMeasure`, `Papers.arxiv_2610_40428.freeEnergyDiff`: unnormalized
  Boltzmann weights, partition functions, normalized equilibrium measures via
  `ProbabilityTheory.normalizedDensityMeasure`, and free energy differences.
* `Papers.arxiv_2610_40428.Path`, `Papers.arxiv_2610_40428.lastPos`,
  `Papers.arxiv_2610_40428.teleportFactor`, `Papers.arxiv_2610_40428.stepKernel`,
  `Papers.arxiv_2610_40428.pathMeasure`, `Papers.arxiv_2610_40428.stepFactor₁`,
  `Papers.arxiv_2610_40428.stepWeight`, `Papers.arxiv_2610_40428.pathWeight`: discrete
  $K$-step trajectory space, canonical Radon–Nikodym teleport factor, path measure, and weights.
* `Papers.arxiv_2610_40428.path_expectation_identity`,
  `Papers.arxiv_2610_40428.discrete_jarzynski_ennreal`,
  `Papers.arxiv_2610_40428.integrable_pathWeight_toReal`,
  `Papers.arxiv_2610_40428.discrete_jarzynski_real`,
  `Papers.arxiv_2610_40428.discrete_marginal_identity`,
  `Papers.arxiv_2610_40428.discrete_marginal_identity_real`: exact inductive expectation,
  Jarzynski work identity, and final marginal identity for arbitrary $K \in \mathbb{N}$ under
  standard Lean axioms.

## Source correspondence

* `paper.tex`:
  * : Appendix A discrete-time derivation of the trajectory work functional.
  * : `stepFactor₁`, `teleportFactor`, `stepWeight`, `pathWeight`.
  * : `path_expectation_identity`, `discrete_jarzynski_ennreal`,
    `discrete_jarzynski_real`, `discrete_marginal_identity`, `discrete_marginal_identity_real`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_40428

noncomputable section

section BoltzmannWeights

variable {E : Type*} [MeasurableSpace E]

/-- Unnormalized Boltzmann weight $\gamma(z) = \exp(-\beta H(z))$ lifted to $\mathbb{R}_{\ge
0}^\infty$. -/
def boltzmannDensity (β : ℝ) (H : E → ℝ) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * H z))

omit [MeasurableSpace E] in
/-- Definitional unfolding of `boltzmannDensity`. -/
theorem boltzmannDensity_def (β : ℝ) (H : E → ℝ) (z : E) :
    boltzmannDensity β H z = ENNReal.ofReal (Real.exp (-β * H z)) := rfl

omit [MeasurableSpace E] in
/-- The Boltzmann density is strictly positive everywhere. -/
theorem boltzmannDensity_pos (β : ℝ) (H : E → ℝ) (z : E) : 0 < boltzmannDensity β H z :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

omit [MeasurableSpace E] in
/-- The Boltzmann density is nonzero everywhere. -/
theorem boltzmannDensity_ne_zero (β : ℝ) (H : E → ℝ) (z : E) : boltzmannDensity β H z ≠ 0 :=
  (boltzmannDensity_pos β H z).ne'

omit [MeasurableSpace E] in
/-- The Boltzmann density is finite everywhere. -/
theorem boltzmannDensity_ne_top (β : ℝ) (H : E → ℝ) (z : E) : boltzmannDensity β H z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

omit [MeasurableSpace E] in
/-- Converting `boltzmannDensity` back to $\mathbb{R}$ recovers $\exp(-\beta H(z))$. -/
@[simp]
theorem toReal_boltzmannDensity (β : ℝ) (H : E → ℝ) (z : E) :
    (boltzmannDensity β H z).toReal = Real.exp (-β * H z) :=
  ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Measurability of `boltzmannDensity` when the Hamiltonian $H$ is measurable. -/
theorem measurable_boltzmannDensity (β : ℝ) {H : E → ℝ} (hH : Measurable H) :
    Measurable (boltzmannDensity β H) :=
  ((hH.const_mul (-β)).exp).ennreal_ofReal

/-- Unnormalized Boltzmann measure $\nu.\mathrm{withDensity}(\exp(-\beta H))$. -/
def boltzmannMeasure (ν : Measure E) (β : ℝ) (H : E → ℝ) : Measure E :=
  ν.withDensity (boltzmannDensity β H)

/-- Definitional unfolding of `boltzmannMeasure`. -/
theorem boltzmannMeasure_def (ν : Measure E) (β : ℝ) (H : E → ℝ) :
    boltzmannMeasure ν β H = ν.withDensity (boltzmannDensity β H) := rfl

/-- Partition function $Z(\beta, H) = \int \exp(-\beta H(z))\,\mathrm{d}\nu(z)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def partitionFun (ν : Measure E) (β : ℝ) (H : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, boltzmannDensity β H z ∂ν

/-- Definitional unfolding of `partitionFun`. -/
theorem partitionFun_def (ν : Measure E) (β : ℝ) (H : E → ℝ) :
    partitionFun ν β H = ∫⁻ z, boltzmannDensity β H z ∂ν := rfl

/-- Real-valued partition function $Z(\beta, H)$ obtained by `ENNReal.toReal`. -/
def partitionFunReal (ν : Measure E) (β : ℝ) (H : E → ℝ) : ℝ :=
  (partitionFun ν β H).toReal

/-- Definitional unfolding of `partitionFunReal`. -/
theorem partitionFunReal_def (ν : Measure E) (β : ℝ) (H : E → ℝ) :
    partitionFunReal ν β H = (partitionFun ν β H).toReal := rfl

/-- The partition function equals the total mass of `boltzmannMeasure`. -/
theorem partitionFun_eq_boltzmannMeasure_univ (ν : Measure E) (β : ℝ) (H : E → ℝ) :
    partitionFun ν β H = boltzmannMeasure ν β H Set.univ := by
  rw [boltzmannMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    partitionFun_def]

/-- When `partitionFun ν β H ≠ ⊤`, `boltzmannMeasure ν β H` is a finite measure. -/
theorem isFiniteMeasure_boltzmannMeasure {ν : Measure E} {β : ℝ} {H : E → ℝ}
    (hZ : partitionFun ν β H ≠ ⊤) : IsFiniteMeasure (boltzmannMeasure ν β H) :=
  ⟨by rw [← partitionFun_eq_boltzmannMeasure_univ]; exact hZ.lt_top⟩

/-- Positivity of `partitionFun` transfers across any pair of measurable Hamiltonians over the
same reference measure $\nu$. -/
theorem partitionFun_pos_of_pos {ν : Measure E} {β : ℝ} {H₀ H₁ : E → ℝ}
    (hH₁ : Measurable H₁) (hZ₀ : 0 < partitionFun ν β H₀) :
    0 < partitionFun ν β H₁ := by
  rw [partitionFun_def, pos_iff_ne_zero]
  intro hzero
  have hae : boltzmannDensity β H₁ =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff (measurable_boltzmannDensity β hH₁)).mp hzero
  have hν0 : ν = 0 := by
    by_contra hnu
    have hne : (ae ν).NeBot := ae_neBot.mpr hnu
    obtain ⟨z, hz⟩ := hae.exists
    exact boltzmannDensity_ne_zero β H₁ z hz
  simp [partitionFun_def, hν0] at hZ₀

/-- Whenever `0 < partitionFun ν β H < ⊤`, the real-valued partition function is strictly
positive. -/
theorem partitionFunReal_pos {ν : Measure E} {β : ℝ} {H : E → ℝ}
    (hpos : 0 < partitionFun ν β H) (htop : partitionFun ν β H ≠ ⊤) :
    0 < partitionFunReal ν β H :=
  ENNReal.toReal_pos hpos.ne' htop

/-- Normalized Boltzmann equilibrium measure $p_{\mathrm{eq}} = Z^{-1} \nu.\mathrm{withDensity}(
\exp(-\beta H))$, defined via `ProbabilityTheory.normalizedDensityMeasure`. -/
def eqMeasure (ν : Measure E) (β : ℝ) (H : E → ℝ) : Measure E :=
  ProbabilityTheory.normalizedDensityMeasure ν (boltzmannDensity β H)

/-- Definitional unfolding of `eqMeasure`. -/
theorem eqMeasure_def (ν : Measure E) (β : ℝ) (H : E → ℝ) :
    eqMeasure ν β H = ProbabilityTheory.normalizedDensityMeasure ν (boltzmannDensity β H) := rfl

/-- When $0 < Z < \infty$, `eqMeasure` is a probability measure. -/
theorem isProbabilityMeasure_eqMeasure {ν : Measure E} {β : ℝ} {H : E → ℝ}
    (hpos : 0 < partitionFun ν β H) (htop : partitionFun ν β H ≠ ⊤) :
    IsProbabilityMeasure (eqMeasure ν β H) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- Free energy difference $\Delta F = -\beta^{-1} \ln(Z_K / Z_0)$. -/
def freeEnergyDiff (β Z₀ Z_K : ℝ) : ℝ :=
  -β⁻¹ * Real.log (Z_K / Z₀)

/-- Definitional unfolding of `freeEnergyDiff`. -/
theorem freeEnergyDiff_def (β Z₀ Z_K : ℝ) :
    freeEnergyDiff β Z₀ Z_K = -β⁻¹ * Real.log (Z_K / Z₀) := rfl

/-- Exact exponential identity $\exp(-\beta \Delta F) = Z_K / Z_0$ when $\beta \ne 0$ and
$Z_0, Z_K > 0$. -/
theorem exp_neg_mul_freeEnergyDiff {β Z₀ Z_K : ℝ} (hβ : β ≠ 0) (h₀ : 0 < Z₀) (hK : 0 < Z_K) :
    Real.exp (-β * freeEnergyDiff β Z₀ Z_K) = Z_K / Z₀ := by
  rw [freeEnergyDiff_def]
  have harg : -β * (-β⁻¹ * Real.log (Z_K / Z₀)) = Real.log (Z_K / Z₀) := by
    field_simp [hβ]
  rw [harg, Real.exp_log (div_pos hK h₀)]

end BoltzmannWeights

section DiscreteProtocol

variable {E : Type*} [MeasurableSpace E]

/-- Trajectory space after `k` discrete steps: initial state `z₀ : E` together with `k` step
triples `(y_i, x_i, z_{i+1})`. -/
@[reducible]
def Path (E : Type*) : ℕ → Type _
  | 0 => E
  | k + 1 => Path E k × (E × E × E)

omit [MeasurableSpace E] in
/-- Product measurable space on `Path E k` induced recursively from `[MeasurableSpace E]`. -/
@[instance_reducible]
def measurableSpacePathAux (mE : MeasurableSpace E) : ∀ k : ℕ, MeasurableSpace (Path E k)
  | 0 => mE
  | k + 1 => @Prod.instMeasurableSpace (Path E k) (E × E × E) (measurableSpacePathAux mE k)
      (@Prod.instMeasurableSpace E (E × E) mE (@Prod.instMeasurableSpace E E mE mE))

/-- Product measurable space instance on `Path E k`. -/
@[instance_reducible]
instance instMeasurableSpacePath (k : ℕ) : MeasurableSpace (Path E k) :=
  measurableSpacePathAux ‹MeasurableSpace E› k

private lemma measurableSpacePath_zero :
    (instMeasurableSpacePath (E := E) 0) = ‹MeasurableSpace E› := rfl

private lemma measurableSpacePath_succ (k : ℕ) :
    (instMeasurableSpacePath (E := E) (k + 1)) =
      @Prod.instMeasurableSpace (Path E k) (E × E × E)
        (instMeasurableSpacePath (E := E) k) inferInstance := rfl

/-- Final physical state `z_k : E` along a length-`k` path. -/
def lastPos : ∀ k : ℕ, Path E k → E
  | 0, z => z
  | _ + 1, p => p.2.2.2

omit [MeasurableSpace E] in
/-- Definitional unfolding of `lastPos` at step `0`. -/
@[simp]
theorem lastPos_zero (z : E) : lastPos 0 z = z := rfl

omit [MeasurableSpace E] in
/-- Definitional unfolding of `lastPos` at step `k + 1`. -/
@[simp]
theorem lastPos_succ (k : ℕ) (p : Path E k) (s : E × E × E) :
    lastPos (k + 1) (p, s) = s.2.2 := rfl

/-- `lastPos k` is measurable for every `k : ℕ`. -/
@[fun_prop]
theorem measurable_lastPos : ∀ k : ℕ, Measurable (lastPos (E := E) k)
  | 0 => by rw [measurableSpacePath_zero]; exact fun _ hs ↦ hs
  | k + 1 => by
      rw [measurableSpacePath_succ k]
      exact fun _ hs ↦ measurable_snd (measurable_snd (measurable_snd hs))

/-- Canonical Radon–Nikodym teleport factor comparing the swapped backward joint law
`(μ_{k+1} ⊗ₘ B_step).map Prod.swap` against the forward joint law `μ_{k+1} ⊗ₘ K_step`, where
`μ_{k+1} = boltzmannMeasure ν β H_next`. -/
def teleportFactor (ν : Measure E) (β : ℝ) (H_next : E → ℝ) (K_step B_step : Kernel E E) :
    E × E → ℝ≥0∞ :=
  ((boltzmannMeasure ν β H_next ⊗ₘ B_step).map Prod.swap).rnDeriv
    (boltzmannMeasure ν β H_next ⊗ₘ K_step)

/-- Definitional unfolding of `teleportFactor`. -/
theorem teleportFactor_def (ν : Measure E) (β : ℝ) (H_next : E → ℝ)
    (K_step B_step : Kernel E E) :
    teleportFactor ν β H_next K_step B_step =
      ((boltzmannMeasure ν β H_next ⊗ₘ B_step).map Prod.swap).rnDeriv
        (boltzmannMeasure ν β H_next ⊗ₘ K_step) := rfl

/-- Joint measurability of `teleportFactor` on `E × E`. -/
@[fun_prop]
theorem measurable_teleportFactor (ν : Measure E) (β : ℝ) (H_next : E → ℝ)
    (K_step B_step : Kernel E E) :
    Measurable (teleportFactor ν β H_next K_step B_step) :=
  Measure.measurable_rnDeriv _ _

/-- Key teleport change-of-measure identity: under the support condition
`((μ_{k+1} ⊗ₘ B_step).map Prod.swap) ≪ (μ_{k+1} ⊗ₘ K_step)` and finiteness `Z_{k+1} < ∞`,
integrating `teleportFactor(y, x) * g(x)` against `(K_step y)(dx) μ_{k+1}(dy)` recovers
`∫ g(x) dμ_{k+1}(x)` for every measurable `g : E → ℝ≥0∞`. -/
theorem lintegral_teleportFactor_mul {ν : Measure E} {β : ℝ} {H_next : E → ℝ}
    {K_step B_step : Kernel E E} [IsMarkovKernel K_step] [IsMarkovKernel B_step]
    (hZ : partitionFun ν β H_next ≠ ⊤)
    (hAC : ((boltzmannMeasure ν β H_next ⊗ₘ B_step).map Prod.swap) ≪
      (boltzmannMeasure ν β H_next ⊗ₘ K_step))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ x, teleportFactor ν β H_next K_step B_step (y, x) * g x ∂(K_step y)
        ∂(boltzmannMeasure ν β H_next) =
      ∫⁻ x, g x ∂(boltzmannMeasure ν β H_next) := by
  let μ := boltzmannMeasure ν β H_next
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_boltzmannMeasure hZ
  have hwd : (μ ⊗ₘ K_step).withDensity (teleportFactor ν β H_next K_step B_step) =
      (μ ⊗ₘ B_step).map Prod.swap :=
    Measure.withDensity_rnDeriv_eq _ _ hAC
  have hfg_meas : Measurable (fun p : E × E ↦
      teleportFactor ν β H_next K_step B_step p * g p.2) :=
    (measurable_teleportFactor ν β H_next K_step B_step).mul (hg.comp measurable_snd)
  calc
    ∫⁻ y, ∫⁻ x, teleportFactor ν β H_next K_step B_step (y, x) * g x ∂(K_step y) ∂μ
        = ∫⁻ p, teleportFactor ν β H_next K_step B_step p * g p.2 ∂(μ ⊗ₘ K_step) :=
          (Measure.lintegral_compProd hfg_meas).symm
    _ = ∫⁻ p, g p.2 ∂((μ ⊗ₘ K_step).withDensity (teleportFactor ν β H_next K_step B_step)) :=
          (lintegral_withDensity_eq_lintegral_mul (μ ⊗ₘ K_step)
            (measurable_teleportFactor ν β H_next K_step B_step) (hg.comp measurable_snd)).symm
    _ = ∫⁻ p, g p.2 ∂((μ ⊗ₘ B_step).map Prod.swap) := by rw [hwd]
    _ = ∫⁻ q, g q.1 ∂(μ ⊗ₘ B_step) :=
          lintegral_map (hg.comp measurable_snd) measurable_swap
    _ = ∫⁻ x, ∫⁻ _y, g x ∂(B_step x) ∂μ :=
          Measure.lintegral_compProd (hg.comp measurable_fst)
    _ = ∫⁻ x, g x ∂μ := by simp

/-- Single-step Markov kernel producing `(y, x, z')` from `z` via deterministic escort `y = M z`,
teleport `x ~ K_step y`, and physical dynamics `z' ~ P_step x`. -/
def stepKernel (M : E ≃ᵐ E) (K_step P_step : Kernel E E) : Kernel E (E × E × E) :=
  Kernel.deterministic (M : E → E) M.measurable ⊗ₖ
    Kernel.prodMkLeft E (K_step ⊗ₖ Kernel.prodMkLeft E P_step)

/-- `stepKernel` is a Markov kernel whenever `K_step` and `P_step` are Markov kernels. -/
instance instIsMarkovKernelStepKernel (M : E ≃ᵐ E) (K_step P_step : Kernel E E)
    [IsMarkovKernel K_step] [IsMarkovKernel P_step] :
    IsMarkovKernel (stepKernel M K_step P_step) := by
  unfold stepKernel
  have : IsMarkovKernel (Kernel.deterministic (M : E → E) M.measurable) :=
    Kernel.isMarkovKernel_deterministic M.measurable
  infer_instance

/-- Integration against `stepKernel M K_step P_step z`. -/
theorem lintegral_stepKernel (M : E ≃ᵐ E) (K_step P_step : Kernel E E)
    [IsMarkovKernel K_step] [IsMarkovKernel P_step] {φ : E × E × E → ℝ≥0∞} (hφ : Measurable φ)
    (z : E) :
    ∫⁻ t, φ t ∂(stepKernel M K_step P_step z) =
      ∫⁻ x, ∫⁻ z', φ (M z, x, z') ∂(P_step x) ∂(K_step (M z)) := by
  unfold stepKernel
  have : IsMarkovKernel (Kernel.deterministic (M : E → E) M.measurable) :=
    Kernel.isMarkovKernel_deterministic M.measurable
  rw [Kernel.lintegral_compProd _ _ _ hφ]
  have h_inner_meas : Measurable (fun b : E ↦
      ∫⁻ c : E × E, φ (b, c) ∂((K_step ⊗ₖ Kernel.prodMkLeft E P_step) b)) :=
    hφ.lintegral_kernel_prod_right'
  simp only [Kernel.deterministic_apply, lintegral_dirac' _ h_inner_meas,
    Kernel.prodMkLeft_apply]
  have hKP : Measurable (fun p : E × E ↦ φ (M z, p)) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.lintegral_compProd K_step (Kernel.prodMkLeft E P_step) (M z) hKP]
  simp [Kernel.prodMkLeft_apply]

/-- Step kernel at stage `k` on `Path E k`. -/
def pathStepKernel (K : ℕ) (M : Fin K → E ≃ᵐ E) (K_step P_step : Fin K → Kernel E E)
    (k : ℕ) : Kernel (Path E k) (E × E × E) :=
  if hk : k < K then
    (stepKernel (M ⟨k, hk⟩) (K_step ⟨k, hk⟩) (P_step ⟨k, hk⟩)).comap
      (lastPos k) (measurable_lastPos k)
  else
    Kernel.deterministic (fun p ↦ (lastPos k p, lastPos k p, lastPos k p)) (by fun_prop)

/-- `pathStepKernel` is a Markov kernel at every stage `k : ℕ`. -/
instance instIsMarkovKernelPathStepKernel (K : ℕ) (M : Fin K → E ≃ᵐ E)
    (K_step P_step : Fin K → Kernel E E) [∀ i, IsMarkovKernel (K_step i)]
    [∀ i, IsMarkovKernel (P_step i)] (k : ℕ) :
    IsMarkovKernel (pathStepKernel K M K_step P_step k) := by
  unfold pathStepKernel
  split_ifs
  · infer_instance
  · exact Kernel.isMarkovKernel_deterministic (by fun_prop)

/-- Trajectory measure on `Path E k` starting from `eqMeasure ν β (H 0)` and advancing step by
step via `stepKernel`. -/
def pathMeasure (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ) (M : Fin K → E ≃ᵐ E)
    (K_step P_step : Fin K → Kernel E E) : ∀ k : ℕ, Measure (Path E k)
  | 0 => eqMeasure ν β (H 0)
  | k + 1 => pathMeasure ν β K H M K_step P_step k ⊗ₘ pathStepKernel K M K_step P_step k

/-- Definitional unfolding of `pathMeasure` at `0`. -/
@[simp]
theorem pathMeasure_zero (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ)
    (M : Fin K → E ≃ᵐ E) (K_step P_step : Fin K → Kernel E E) :
    pathMeasure ν β K H M K_step P_step 0 = eqMeasure ν β (H 0) := rfl

/-- Unfolding of `pathMeasure` at `k + 1` for `k < K`. -/
theorem pathMeasure_succ (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ)
    (M : Fin K → E ≃ᵐ E) (K_step P_step : Fin K → Kernel E E) {k : ℕ} (hk : k < K) :
    pathMeasure ν β K H M K_step P_step (k + 1) =
      pathMeasure ν β K H M K_step P_step k ⊗ₘ
        ((stepKernel (M ⟨k, hk⟩) (K_step ⟨k, hk⟩) (P_step ⟨k, hk⟩)).comap
          (lastPos k) (measurable_lastPos k)) := by
  have hstep : pathStepKernel K M K_step P_step k =
      (stepKernel (M ⟨k, hk⟩) (K_step ⟨k, hk⟩) (P_step ⟨k, hk⟩)).comap
        (lastPos k) (measurable_lastPos k) := by
    change (if hk : k < K then _ else _) = _
    rw [dite_eq_left hk]
  dsimp only [pathMeasure]
  rw [hstep]

/-- When `0 < Z₀ < ∞` and all step kernels are Markov, `pathMeasure k` is a probability measure
for every `k : ℕ`. -/
theorem isProbabilityMeasure_pathMeasure {ν : Measure E} {β : ℝ} {K : ℕ}
    {H : Fin (K + 1) → E → ℝ} {M : Fin K → E ≃ᵐ E} {K_step P_step : Fin K → Kernel E E}
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (P_step i)]
    (hZ0_pos : 0 < partitionFun ν β (H 0)) (hZ0_top : partitionFun ν β (H 0) ≠ ⊤) :
    ∀ k : ℕ, IsProbabilityMeasure (pathMeasure ν β K H M K_step P_step k)
  | 0 => by rw [pathMeasure_zero]; exact isProbabilityMeasure_eqMeasure hZ0_pos hZ0_top
  | k + 1 => by
      have hprob_k : IsProbabilityMeasure (pathMeasure ν β K H M K_step P_step k) :=
        isProbabilityMeasure_pathMeasure hZ0_pos hZ0_top k
      have hmark_k := instIsMarkovKernelPathStepKernel K M K_step P_step k
      rw [pathMeasure.eq_def]
      infer_instance

/-- First-stage escort and Hamiltonian ratio factor
$\gamma_{k+1}(M_k(z)) J_k(z) / \gamma_k(z)$. -/
def stepFactor₁ (β : ℝ) (H_cur H_next : E → ℝ) (M : E → E) (J : E → ℝ≥0∞) (z : E) : ℝ≥0∞ :=
  (boltzmannDensity β H_next (M z) * J z) / boltzmannDensity β H_cur z

omit [MeasurableSpace E] in
/-- Definitional unfolding of `stepFactor₁`. -/
theorem stepFactor₁_def (β : ℝ) (H_cur H_next : E → ℝ) (M : E → E) (J : E → ℝ≥0∞) (z : E) :
    stepFactor₁ β H_cur H_next M J z =
      (boltzmannDensity β H_next (M z) * J z) / boltzmannDensity β H_cur z := rfl

omit [MeasurableSpace E] in
/-- Canceling the denominator $\gamma_k(z)$ against `stepFactor₁` recovers
$\gamma_{k+1}(M_k(z)) J_k(z)$. -/
theorem boltzmannDensity_mul_stepFactor₁ (β : ℝ) (H_cur H_next : E → ℝ) (M : E → E)
    (J : E → ℝ≥0∞) (z : E) :
    boltzmannDensity β H_cur z * stepFactor₁ β H_cur H_next M J z =
      boltzmannDensity β H_next (M z) * J z := by
  rw [stepFactor₁_def, ENNReal.mul_div_cancel (boltzmannDensity_ne_zero β H_cur z)
    (boltzmannDensity_ne_top β H_cur z)]

/-- Measurability of `stepFactor₁`. -/
@[fun_prop]
theorem measurable_stepFactor₁ (β : ℝ) {H_cur H_next : E → ℝ} (hcur : Measurable H_cur)
    (hnext : Measurable H_next) {M : E → E} (hM : Measurable M) {J : E → ℝ≥0∞}
    (hJ : Measurable J) :
    Measurable (stepFactor₁ β H_cur H_next M J) :=
  (((measurable_boltzmannDensity β hnext).comp hM).mul hJ).div
    (measurable_boltzmannDensity β hcur)

/-- Combined single-step importance weight in the discrete Jarzynski factor. -/
def stepWeight (ν : Measure E) (β : ℝ) (H_cur H_next : E → ℝ) (M : E → E)
    (J : E → ℝ≥0∞) (K_step B_step : Kernel E E) : E × (E × E × E) → ℝ≥0∞ :=
  fun (z, (y, x, _)) ↦
    stepFactor₁ β H_cur H_next M J z * teleportFactor ν β H_next K_step B_step (y, x)

/-- Definitional unfolding of `stepWeight`. -/
theorem stepWeight_def (ν : Measure E) (β : ℝ) (H_cur H_next : E → ℝ) (M : E → E)
    (J : E → ℝ≥0∞) (K_step B_step : Kernel E E) (z y x z' : E) :
    stepWeight ν β H_cur H_next M J K_step B_step (z, (y, x, z')) =
      stepFactor₁ β H_cur H_next M J z * teleportFactor ν β H_next K_step B_step (y, x) := rfl

/-- Joint measurability of `stepWeight`. -/
@[fun_prop]
theorem measurable_stepWeight (ν : Measure E) (β : ℝ) {H_cur H_next : E → ℝ}
    (hcur : Measurable H_cur) (hnext : Measurable H_next) {M : E → E} (hM : Measurable M)
    {J : E → ℝ≥0∞} (hJ : Measurable J) (K_step B_step : Kernel E E) :
    Measurable (stepWeight ν β H_cur H_next M J K_step B_step) :=
  ((measurable_stepFactor₁ β hcur hnext hM hJ).comp measurable_fst).mul
    ((measurable_teleportFactor ν β H_next K_step B_step).comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))

/-- Cumulative path weight `w_k` defined as the product of the first `k` step weights. -/
def pathWeight (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ) (M : Fin K → E ≃ᵐ E)
    (J : Fin K → E → ℝ≥0∞) (K_step B_step : Fin K → Kernel E E) : ∀ k : ℕ, Path E k → ℝ≥0∞
  | 0, _ => 1
  | k + 1, (p, s) =>
      pathWeight ν β K H M J K_step B_step k p *
        if hk : k < K then
          let i : Fin K := ⟨k, hk⟩
          stepWeight ν β (H i.castSucc) (H i.succ) (M i) (J i) (K_step i) (B_step i)
            (lastPos k p, s)
        else 1

/-- Definitional unfolding of `pathWeight` at step `0`. -/
@[simp]
theorem pathWeight_zero (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (K_step B_step : Fin K → Kernel E E)
    (z : E) :
    pathWeight ν β K H M J K_step B_step 0 z = 1 := rfl

/-- Unfolding of `pathWeight` at step `k + 1` for `k < K`. -/
theorem pathWeight_succ (ν : Measure E) (β : ℝ) (K : ℕ) (H : Fin (K + 1) → E → ℝ)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (K_step B_step : Fin K → Kernel E E)
    {k : ℕ} (hk : k < K) (p : Path E k) (s : E × E × E) :
    pathWeight ν β K H M J K_step B_step (k + 1) (p, s) =
      pathWeight ν β K H M J K_step B_step k p *
        stepWeight ν β (H (Fin.castSucc ⟨k, hk⟩)) (H (Fin.succ ⟨k, hk⟩)) (M ⟨k, hk⟩) (J ⟨k, hk⟩)
          (K_step ⟨k, hk⟩) (B_step ⟨k, hk⟩) (lastPos k p, s) := by
  change pathWeight ν β K H M J K_step B_step k p * (if hk : k < K then _ else 1) = _
  rw [dite_eq_left hk]

/-- Measurability of `pathWeight k` for every `k : ℕ`. -/
@[fun_prop]
theorem measurable_pathWeight (ν : Measure E) (β : ℝ) (K : ℕ) {H : Fin (K + 1) → E → ℝ}
    (hH : ∀ i, Measurable (H i)) (M : Fin K → E ≃ᵐ E) {J : Fin K → E → ℝ≥0∞}
    (hJ : ∀ i, Measurable (J i)) (K_step B_step : Fin K → Kernel E E) :
    ∀ k : ℕ, Measurable (pathWeight ν β K H M J K_step B_step k)
  | 0 => measurable_const
  | k + 1 => by
      have hrec : Measurable (fun p : Path E k ↦
          pathWeight ν β K H M J K_step B_step k p) :=
        measurable_pathWeight ν β K hH M hJ K_step B_step k
      rw [measurableSpacePath_succ k]
      by_cases hk : k < K
      · have heq : pathWeight ν β K H M J K_step B_step (k + 1) =
            fun ps : Path E k × (E × E × E) ↦
              pathWeight ν β K H M J K_step B_step k ps.1 *
                stepWeight ν β (H (Fin.castSucc ⟨k, hk⟩)) (H (Fin.succ ⟨k, hk⟩)) (M ⟨k, hk⟩)
                  (J ⟨k, hk⟩) (K_step ⟨k, hk⟩) (B_step ⟨k, hk⟩) (lastPos k ps.1, ps.2) := by
          ext ⟨p, s⟩
          exact pathWeight_succ ν β K H M J K_step B_step hk p s
        rw [heq]
        refine (hrec.comp measurable_fst).mul ?_
        exact (measurable_stepWeight ν β (hH _) (hH _) (M ⟨k, hk⟩).measurable (hJ _) _ _).comp
          (((measurable_lastPos k).comp measurable_fst).prodMk measurable_snd)
      · have heq : pathWeight ν β K H M J K_step B_step (k + 1) =
            fun ps : Path E k × (E × E × E) ↦
              pathWeight ν β K H M J K_step B_step k ps.1 * 1 := by
          ext ⟨p, s⟩
          simp [pathWeight, hk]
        rw [heq]
        exact (hrec.comp measurable_fst).mul measurable_const

/-- Exact inductive expectation identity for the discrete-time teleported protocol:
for every `k ≤ K` and measurable test function `f : E → ℝ≥0∞`,
`E[w_k * f(z_k)] = Z_0⁻¹ * ∫ exp(-β H_k(z)) f(z) dν(z)`. -/
theorem path_expectation_identity (ν : Measure E) [SigmaFinite ν] (β : ℝ) (K : ℕ)
    (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ))) :
    ∀ (k : ℕ) (hk : k ≤ K) {f : E → ℝ≥0∞}, Measurable f →
      ∫⁻ ω, pathWeight ν β K H M J K_step B_step k ω * f (lastPos k ω)
          ∂(pathMeasure ν β K H M K_step P_step k) =
        (partitionFun ν β (H 0))⁻¹ *
          ∫⁻ z, boltzmannDensity β (H ⟨k, Nat.lt_succ_of_le hk⟩) z * f z ∂ν
  | 0, _, f, hf => by
      rw [pathMeasure_zero]
      simp only [pathWeight_zero, lastPos_zero, one_mul, eqMeasure_def]
      rw [ProbabilityTheory.lintegral_normalizedDensityMeasure ν
        (measurable_boltzmannDensity β (hH 0)) hf, partitionFun_def]
      rfl
  | k + 1, hk, f, hf => by
      have hk_lt : k < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      let i : Fin K := ⟨k, hk_lt⟩
      let μ₁ := boltzmannMeasure ν β (H i.succ)
      have hSFin_step : SFinite (pathMeasure ν β K H M K_step P_step k) := by
        have hfin0 : IsFiniteMeasure (eqMeasure ν β (H 0)) := by
          refine ⟨?_⟩
          rw [eqMeasure_def,
            ProbabilityTheory.normalizedDensityMeasure_apply ν _ MeasurableSet.univ,
            Measure.restrict_univ, ← partitionFun_def]
          by_cases h0 : partitionFun ν β (H 0) = 0
          · simp [h0]
          · rw [ENNReal.inv_mul_cancel h0 (hZ 0)]; exact ENNReal.one_lt_top
        have hrec : ∀ m : ℕ, IsFiniteMeasure (pathMeasure ν β K H M K_step P_step m) := fun m ↦ by
          induction m with
          | zero => rw [pathMeasure_zero]; exact hfin0
          | succ n ihn =>
              refine ⟨?_⟩
              rw [pathMeasure.eq_def, Measure.compProd_apply MeasurableSet.univ]
              have hmark_n := instIsMarkovKernelPathStepKernel K M K_step P_step n
              have hle : ∀ p : Path E n,
                  pathStepKernel K M K_step P_step n p (Prod.mk p ⁻¹' Set.univ) ≤ 1 :=
                fun _ ↦ prob_le_one
              exact lt_of_le_of_lt (lintegral_mono hle)
                (by simp [ihn.measure_univ_lt_top])
        have := hrec k
        infer_instance
      let Pf : E → ℝ≥0∞ := fun x ↦ ∫⁻ z', f z' ∂(P_step i x)
      have hPf_meas : Measurable Pf := hf.lintegral_kernel
      let h_tel : E → ℝ≥0∞ := fun y ↦
        ∫⁻ x, teleportFactor ν β (H i.succ) (K_step i) (B_step i) (y, x) * Pf x ∂(K_step i y)
      have hh_meas : Measurable h_tel :=
        ((measurable_teleportFactor ν β (H i.succ) (K_step i) (B_step i)).mul
          (hPf_meas.comp measurable_snd)).lintegral_kernel_prod_right'
      let g : E → ℝ≥0∞ := fun z ↦
        stepFactor₁ β (H i.castSucc) (H i.succ) (M i) (J i) z * h_tel (M i z)
      have hg_meas : Measurable g :=
        (measurable_stepFactor₁ β (hH i.castSucc) (hH i.succ) (M i).measurable
          (hJ_meas i)).mul (hh_meas.comp (M i).measurable)
      have h_step_eval : ∀ z : E,
          ∫⁻ s, stepWeight ν β (H i.castSucc) (H i.succ) (M i) (J i)
              (K_step i) (B_step i) (z, s) * f s.2.2
            ∂(stepKernel (M i) (K_step i) (P_step i) z) = g z := fun z ↦ by
        have hφ_meas : Measurable (fun s : E × E × E ↦
            stepWeight ν β (H i.castSucc) (H i.succ) (M i) (J i)
              (K_step i) (B_step i) (z, s) * f s.2.2) :=
          ((measurable_stepWeight ν β (hH i.castSucc) (hH i.succ) (M i).measurable
            (hJ_meas i) (K_step i) (B_step i)).comp (measurable_const.prodMk measurable_id)).mul
              (hf.comp (measurable_snd.comp measurable_snd))
        rw [lintegral_stepKernel (M i) (K_step i) (P_step i) hφ_meas z]
        simp only [stepWeight_def, mul_assoc]
        have hpull1 : ∀ x : E,
            ∫⁻ z', stepFactor₁ β (H i.castSucc) (H i.succ) (M i) (J i) z *
              (teleportFactor ν β (H i.succ) (K_step i) (B_step i) (M i z, x) * f z')
              ∂(P_step i x) =
            stepFactor₁ β (H i.castSucc) (H i.succ) (M i) (J i) z *
              (teleportFactor ν β (H i.succ) (K_step i) (B_step i) (M i z, x) * Pf x) :=
          fun x ↦ by simp_rw [← mul_assoc]; rw [lintegral_const_mul _ hf]
        simp_rw [hpull1]
        have htel_x : Measurable (fun x : E ↦
            teleportFactor ν β (H i.succ) (K_step i) (B_step i) (M i z, x) * Pf x) :=
          ((measurable_teleportFactor ν β (H i.succ) (K_step i) (B_step i)).comp
            (measurable_const.prodMk measurable_id)).mul hPf_meas
        rw [lintegral_const_mul _ htel_x]
      have h_integrand_meas : Measurable (fun ps : Path E k × (E × E × E) ↦
          pathWeight ν β K H M J K_step B_step (k + 1) ps * f (lastPos (k + 1) ps)) := by
        have hm := (measurable_pathWeight ν β K hH M hJ_meas K_step B_step (k + 1)).mul
          (hf.comp (measurable_lastPos (k + 1)))
        rwa [measurableSpacePath_succ k] at hm
      have h_lhs :
          ∫⁻ ω, pathWeight ν β K H M J K_step B_step (k + 1) ω * f (lastPos (k + 1) ω)
              ∂(pathMeasure ν β K H M K_step P_step (k + 1)) =
            ∫⁻ p, pathWeight ν β K H M J K_step B_step k p * g (lastPos k p)
              ∂(pathMeasure ν β K H M K_step P_step k) := by
        rw [pathMeasure_succ ν β K H M K_step P_step hk_lt,
          Measure.lintegral_compProd h_integrand_meas]
        refine lintegral_congr fun p ↦ ?_
        simp only [Kernel.comap_apply, pathWeight_succ ν β K H M J K_step B_step hk_lt p,
          lastPos_succ, mul_assoc]
        have hstep_meas : Measurable (fun s : E × E × E ↦
            stepWeight ν β (H i.castSucc) (H i.succ) (M i) (J i) (K_step i) (B_step i)
              (lastPos k p, s) * f s.2.2) :=
          ((measurable_stepWeight ν β (hH i.castSucc) (hH i.succ) (M i).measurable
            (hJ_meas i) (K_step i) (B_step i)).comp (measurable_const.prodMk measurable_id)).mul
              (hf.comp (measurable_snd.comp measurable_snd))
        rw [lintegral_const_mul _ hstep_meas, h_step_eval (lastPos k p)]
      rw [h_lhs, path_expectation_identity ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step
        hAC hP k (Nat.le_of_lt hk_lt) hg_meas]
      congr 1
      have h_step1 :
          ∫⁻ z, boltzmannDensity β (H i.castSucc) z * g z ∂ν =
            ∫⁻ y, boltzmannDensity β (H i.succ) y * h_tel y ∂ν := by
        calc
          ∫⁻ z, boltzmannDensity β (H i.castSucc) z * g z ∂ν
              = ∫⁻ z, (boltzmannDensity β (H i.castSucc) z *
                  stepFactor₁ β (H i.castSucc) (H i.succ) (M i) (J i) z) *
                    h_tel (M i z) ∂ν := lintegral_congr fun z ↦ by simp only [g, mul_assoc]
          _ = ∫⁻ z, J i z * (boltzmannDensity β (H i.succ) (M i z) * h_tel (M i z)) ∂ν :=
                lintegral_congr fun z ↦ by rw [boltzmannDensity_mul_stepFactor₁]; ring
          _ = ∫⁻ z, boltzmannDensity β (H i.succ) (M i z) * h_tel (M i z)
                ∂(ν.withDensity (J i)) := by
                  change ∫⁻ z, (J i * ((boltzmannDensity β (H i.succ) * h_tel) ∘ M i)) z ∂ν = _
                  rw [← lintegral_withDensity_eq_lintegral_mul ν (hJ_meas i)
                    (((measurable_boltzmannDensity β (hH i.succ)).mul hh_meas).comp
                      (M i).measurable)]
                  rfl
          _ = ∫⁻ y, boltzmannDensity β (H i.succ) y * h_tel y
                ∂((ν.withDensity (J i)).map (M i)) :=
                  (lintegral_map ((measurable_boltzmannDensity β (hH i.succ)).mul hh_meas)
                    (M i).measurable).symm
          _ = ∫⁻ y, boltzmannDensity β (H i.succ) y * h_tel y ∂ν := by rw [hJ i]
      have h_step2 : ∫⁻ y, boltzmannDensity β (H i.succ) y * h_tel y ∂ν = ∫⁻ y, h_tel y ∂μ₁ := by
        change ∫⁻ y, (boltzmannDensity β (H i.succ) * h_tel) y ∂ν = _
        rw [← lintegral_withDensity_eq_lintegral_mul ν
          (measurable_boltzmannDensity β (hH i.succ)) hh_meas]; rfl
      have h_step3 : ∫⁻ y, h_tel y ∂μ₁ = ∫⁻ x, Pf x ∂μ₁ :=
        lintegral_teleportFactor_mul (hZ i.succ) (hAC i) hPf_meas
      have h_step4 : ∫⁻ x, Pf x ∂μ₁ = ∫⁻ z, f z ∂μ₁ := by
        rw [← Measure.lintegral_bind (P_step i).aemeasurable hf.aemeasurable, (hP i).def]
      have h_step5 : ∫⁻ z, f z ∂μ₁ = ∫⁻ z, boltzmannDensity β (H i.succ) z * f z ∂ν := by
        change _ = ∫⁻ z, (boltzmannDensity β (H i.succ) * f) z ∂ν
        rw [← lintegral_withDensity_eq_lintegral_mul ν
          (measurable_boltzmannDensity β (hH i.succ)) hf]; rfl
      exact h_step1.trans (h_step2.trans (h_step3.trans (h_step4.trans h_step5)))

/-- Exact finite-step discrete Jarzynski identity in $\mathbb{R}_{\ge 0}^\infty$:
$\mathbb{E}[w_K] = Z_K / Z_0$. -/
theorem discrete_jarzynski_ennreal (ν : Measure E) [SigmaFinite ν] (β : ℝ) (K : ℕ)
    (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ))) :
    ∫⁻ ω, pathWeight ν β K H M J K_step B_step K ω ∂(pathMeasure ν β K H M K_step P_step K) =
      partitionFun ν β (H (Fin.last K)) / partitionFun ν β (H 0) := by
  have h := path_expectation_identity ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP
    K le_rfl (f := fun _ ↦ 1) measurable_const
  simp only [mul_one] at h
  rw [h, ENNReal.div_eq_inv_mul, partitionFun_def]
  rfl

/-- Integrability of the real-valued path weight `(pathWeight ... K ω).toReal` under
`pathMeasure K`. -/
theorem integrable_pathWeight_toReal (ν : Measure E) [SigmaFinite ν] (β : ℝ) (K : ℕ)
    (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ0_pos : 0 < partitionFun ν β (H 0)) (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ))) :
    Integrable (fun ω ↦ (pathWeight ν β K H M J K_step B_step K ω).toReal)
      (pathMeasure ν β K H M K_step P_step K) := by
  refine integrable_toReal_of_lintegral_ne_top
    (measurable_pathWeight ν β K hH M hJ_meas K_step B_step K).aemeasurable ?_
  rw [discrete_jarzynski_ennreal ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP]
  exact (ENNReal.div_lt_top (hZ (Fin.last K)) hZ0_pos.ne').ne

/-- Exact finite-step discrete Jarzynski identity in $\mathbb{R}$:
$\mathbb{E}[w_K] = \exp(-\beta \Delta F)$. -/
theorem discrete_jarzynski_real (ν : Measure E) [SigmaFinite ν] {β : ℝ} (hβ : β ≠ 0) (K : ℕ)
    (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ0_pos : 0 < partitionFun ν β (H 0)) (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ))) :
    ∫ ω, (pathWeight ν β K H M J K_step B_step K ω).toReal
        ∂(pathMeasure ν β K H M K_step P_step K) =
      Real.exp (-β * freeEnergyDiff β (partitionFunReal ν β (H 0))
        (partitionFunReal ν β (H (Fin.last K)))) := by
  have htop :
      ∫⁻ ω, pathWeight ν β K H M J K_step B_step K ω
          ∂(pathMeasure ν β K H M K_step P_step K) ≠ ⊤ := by
    rw [discrete_jarzynski_ennreal ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP]
    exact (ENNReal.div_lt_top (hZ (Fin.last K)) hZ0_pos.ne').ne
  have hae : ∀ᵐ ω ∂(pathMeasure ν β K H M K_step P_step K),
      pathWeight ν β K H M J K_step B_step K ω < ⊤ :=
    ae_lt_top (measurable_pathWeight ν β K hH M hJ_meas K_step B_step K) htop
  rw [integral_toReal
    (measurable_pathWeight ν β K hH M hJ_meas K_step B_step K).aemeasurable hae,
    discrete_jarzynski_ennreal ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP,
    ENNReal.toReal_div, ← partitionFunReal_def, ← partitionFunReal_def]
  have hZK_pos : 0 < partitionFun ν β (H (Fin.last K)) :=
    partitionFun_pos_of_pos (hH (Fin.last K)) hZ0_pos
  rw [exp_neg_mul_freeEnergyDiff hβ
    (partitionFunReal_pos hZ0_pos (hZ 0)) (partitionFunReal_pos hZK_pos (hZ (Fin.last K)))]

/-- Exact finite-step marginal identity in $\mathbb{R}_{\ge 0}^\infty$: for every measurable
set $s \subseteq E$,
$\mathbb{E}[w_K \mathbf{1}_{\{z_K \in s\}}] = (Z_K / Z_0)\,p_{\mathrm{eq}}(s; H_K)$. -/
theorem discrete_marginal_identity (ν : Measure E) [SigmaFinite ν] (β : ℝ) (K : ℕ)
    (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ0_pos : 0 < partitionFun ν β (H 0)) (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ)))
    {s : Set E} (hs : MeasurableSet s) :
    ∫⁻ ω in {ω | lastPos K ω ∈ s}, pathWeight ν β K H M J K_step B_step K ω
        ∂(pathMeasure ν β K H M K_step P_step K) =
      (partitionFun ν β (H (Fin.last K)) / partitionFun ν β (H 0)) *
        eqMeasure ν β (H (Fin.last K)) s := by
  have hpre : MeasurableSet {ω : Path E K | lastPos K ω ∈ s} := (measurable_lastPos K) hs
  have hbind := path_expectation_identity ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP
    K le_rfl (f := s.indicator 1) (measurable_const.indicator hs)
  have h_lhs :
      ∫⁻ ω in {ω | lastPos K ω ∈ s}, pathWeight ν β K H M J K_step B_step K ω
          ∂(pathMeasure ν β K H M K_step P_step K) =
        ∫⁻ ω, pathWeight ν β K H M J K_step B_step K ω * s.indicator 1 (lastPos K ω)
          ∂(pathMeasure ν β K H M K_step P_step K) := by
    rw [← lintegral_indicator hpre]
    exact lintegral_congr fun ω ↦ by by_cases hω : lastPos K ω ∈ s <;> simp [hω]
  have h_rhs :
      (partitionFun ν β (H 0))⁻¹ *
          ∫⁻ z, boltzmannDensity β (H ⟨K, Nat.lt_succ_self K⟩) z * s.indicator 1 z ∂ν =
        (partitionFun ν β (H (Fin.last K)) / partitionFun ν β (H 0)) *
          eqMeasure ν β (H (Fin.last K)) s := by
    have hZK_pos : 0 < partitionFun ν β (H (Fin.last K)) :=
      partitionFun_pos_of_pos (hH (Fin.last K)) hZ0_pos
    have h_ind :
        ∫⁻ z, boltzmannDensity β (H (Fin.last K)) z * s.indicator 1 z ∂ν =
          ∫⁻ z in s, boltzmannDensity β (H (Fin.last K)) z ∂ν := by
      rw [← lintegral_indicator hs]
      exact lintegral_congr fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]
    have hZ_cancel :
        partitionFun ν β (H ⟨K, Nat.lt_succ_self K⟩) *
          (partitionFun ν β (H ⟨K, Nat.lt_succ_self K⟩))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hZK_pos.ne' (hZ (Fin.last K))
    rw [Fin.last] at h_ind ⊢
    rw [h_ind, eqMeasure_def, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hs,
      ← partitionFun_def, ← partitionFun_def, ENNReal.div_eq_inv_mul, mul_assoc,
      ← mul_assoc (partitionFun ν β (H ⟨K, _⟩)), hZ_cancel, one_mul]
  rw [h_lhs, hbind, h_rhs]

/-- Exact finite-step marginal identity in $\mathbb{R}$: for every measurable set $s \subseteq E$,
$\mathbb{E}[w_K \mathbf{1}_{\{z_K \in s\}}] =
\exp(-\beta \Delta F)\,\mathrm{eqMeasure}_{\mathrm{real}}(s; H_K)$. -/
theorem discrete_marginal_identity_real (ν : Measure E) [SigmaFinite ν] {β : ℝ} (hβ : β ≠ 0)
    (K : ℕ) (H : Fin (K + 1) → E → ℝ) (hH : ∀ i, Measurable (H i))
    (hZ0_pos : 0 < partitionFun ν β (H 0)) (hZ : ∀ i, partitionFun ν β (H i) ≠ ⊤)
    (M : Fin K → E ≃ᵐ E) (J : Fin K → E → ℝ≥0∞) (hJ_meas : ∀ i, Measurable (J i))
    (hJ : ∀ i, (ν.withDensity (J i)).map (M i) = ν)
    (K_step B_step P_step : Fin K → Kernel E E)
    [∀ i, IsMarkovKernel (K_step i)] [∀ i, IsMarkovKernel (B_step i)]
    [∀ i, IsMarkovKernel (P_step i)]
    (hAC : ∀ i, ((boltzmannMeasure ν β (H i.succ) ⊗ₘ B_step i).map Prod.swap) ≪
      (boltzmannMeasure ν β (H i.succ) ⊗ₘ K_step i))
    (hP : ∀ i, (P_step i).Invariant (boltzmannMeasure ν β (H i.succ)))
    {s : Set E} (hs : MeasurableSet s) :
    ∫ ω in {ω | lastPos K ω ∈ s}, (pathWeight ν β K H M J K_step B_step K ω).toReal
        ∂(pathMeasure ν β K H M K_step P_step K) =
      Real.exp (-β * freeEnergyDiff β (partitionFunReal ν β (H 0))
        (partitionFunReal ν β (H (Fin.last K)))) *
        (eqMeasure ν β (H (Fin.last K))).real s := by
  have htop_full :
      ∫⁻ ω, pathWeight ν β K H M J K_step B_step K ω
          ∂(pathMeasure ν β K H M K_step P_step K) ≠ ⊤ := by
    rw [discrete_jarzynski_ennreal ν β K H hH hZ M J hJ_meas hJ K_step B_step P_step hAC hP]
    exact (ENNReal.div_lt_top (hZ (Fin.last K)) hZ0_pos.ne').ne
  have htop_set :
      ∫⁻ ω in {ω | lastPos K ω ∈ s}, pathWeight ν β K H M J K_step B_step K ω
          ∂(pathMeasure ν β K H M K_step P_step K) ≠ ⊤ :=
    ne_top_of_le_ne_top htop_full (setLIntegral_le_lintegral _ _)
  have hae : ∀ᵐ ω ∂((pathMeasure ν β K H M K_step P_step K).restrict {ω | lastPos K ω ∈ s}),
      pathWeight ν β K H M J K_step B_step K ω < ⊤ :=
    ae_lt_top (measurable_pathWeight ν β K hH M hJ_meas K_step B_step K) htop_set
  rw [integral_toReal
    (measurable_pathWeight ν β K hH M hJ_meas K_step B_step K).aemeasurable hae,
    discrete_marginal_identity ν β K H hH hZ0_pos hZ M J hJ_meas hJ K_step B_step P_step hAC hP hs]
  have hZK_pos : 0 < partitionFun ν β (H (Fin.last K)) :=
    partitionFun_pos_of_pos (hH (Fin.last K)) hZ0_pos
  have : IsProbabilityMeasure (eqMeasure ν β (H (Fin.last K))) :=
    isProbabilityMeasure_eqMeasure hZK_pos (hZ (Fin.last K))
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ← partitionFunReal_def, ← partitionFunReal_def,
    Measure.real_def, exp_neg_mul_freeEnergyDiff hβ
      (partitionFunReal_pos hZ0_pos (hZ 0)) (partitionFunReal_pos hZK_pos (hZ (Fin.last K)))]

end DiscreteProtocol

end

end Papers.arxiv_2610_40428
