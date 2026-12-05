module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_31088.CoalescenceMaps
public import Papers.arxiv_2605_31088.OBABOScheme
public import Papers.arxiv_2605_31088.OptimizedControl
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.Comp
import Papers.arxiv_2605_31088.IteratedOneShot
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Explicit Non-Markovian Rejection-Sampling Coupling for the OBABO Scheme

Formalization of Section 3.4 of `arXiv:2605.31088` (*On couplings for kinetic Langevin diffusions*
by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under standard Lean axioms.

## Main declarations

* `stdGaussianNoiseDensity`, `stdGaussian_noiseSpace_eq_withDensity`,
  `coalescencePushforwardDensity`, `map_trajectoryCoalescenceMap_stdGaussian_eq_withDensity`:
  explicit Lebesgue densities $\varphi_{2dn}$ and $\psi^n_{z, \tilde z}$ of the standard Gaussian
  noise law and its pushforward under a trajectory-based coalescence map.
* `rejectionAcceptEvent`, `rejectionTrialEvent`, `rejectionTrialIndex`, `rejectionCoupledNoise`:
  rejection-sampling acceptance event $A$, per-trial events $B_j$, stopping index $N$, and coupled
  noise $\tilde\xi$.
* `obaboLaw_singleton_eq_zero`: non-atomicity of the $n$-step OBABO law for $d > 0$ and $n > 0$.
* `hasLaw_rejectionCoupledNoise`, `dTV_eq_prob_rejectionCoupledNoise_ne`,
  `dTV_eq_prob_obaboMultiStep_ne`, `proposition_rejectionCoupling_marginals_and_optimal`,
  `proposition_optimizedRejectionCoupling`: marginal correctness and maximal-coupling optimality
  (Proposition 3.21).
* `CanonicalNonMarkovianSpace`, `canonicalNonMarkovianMeasure`,
  `exists_nonMarkovianOBABOCoupling`: canonical product-space realization of the non-Markovian
  coupling inducing an explicit `TauCeti.IsCoupling` of the $n$-step OBABO laws.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_31088

/-! ### 1. Standard Gaussian and Coalescence Pushforward Densities -/

section Densities

/-- Standard Gaussian Lebesgue density $\varphi_{2dn}(t) = (2\pi)^{-dn} \exp(-\|t\|^2 / 2)$ on
`NoiseSpace d n`. -/
def stdGaussianNoiseDensity (d n : ℕ) (t : NoiseSpace d n) : ℝ :=
  (2 * π) ^ (-(d * n : ℝ)) * Real.exp (-‖t‖ ^ 2 / 2)

theorem stdGaussianNoiseDensity_def (d n : ℕ) (t : NoiseSpace d n) :
    stdGaussianNoiseDensity d n t =
      (2 * π) ^ (-(d * n : ℝ)) * Real.exp (-‖t‖ ^ 2 / 2) := by rfl

theorem stdGaussianNoiseDensity_pos (d n : ℕ) (t : NoiseSpace d n) :
    0 < stdGaussianNoiseDensity d n t := by
  rw [stdGaussianNoiseDensity_def]; positivity

theorem stdGaussianNoiseDensity_nonneg (d n : ℕ) (t : NoiseSpace d n) :
    0 ≤ stdGaussianNoiseDensity d n t := (stdGaussianNoiseDensity_pos d n t).le

@[fun_prop] theorem continuous_stdGaussianNoiseDensity (d n : ℕ) :
    Continuous (stdGaussianNoiseDensity d n) := by
  have heq : stdGaussianNoiseDensity d n =
      fun t ↦ (2 * π) ^ (-(d * n : ℝ)) * Real.exp (-‖t‖ ^ 2 / 2) :=
    funext (stdGaussianNoiseDensity_def d n)
  rw [heq]; fun_prop

@[fun_prop] theorem measurable_stdGaussianNoiseDensity (d n : ℕ) :
    Measurable (stdGaussianNoiseDensity d n) :=
  (continuous_stdGaussianNoiseDensity d n).measurable

/-- The standard Gaussian measure on `NoiseSpace d n` has Lebesgue density
`stdGaussianNoiseDensity d n`. -/
theorem stdGaussian_noiseSpace_eq_withDensity (d n : ℕ) :
    stdGaussian (NoiseSpace d n) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (stdGaussianNoiseDensity d n t)) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  congr 1; funext t; congr 1
  rw [stdGaussianNoiseDensity_def]
  have hcard : -(Fintype.card (Fin n × (Fin d ⊕ Fin d)) : ℝ) / 2 = -(d * n : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
    ring
  rw [hcard]

/-- Pushforward density $\psi^n_{z, \tilde z}(t) = \varphi_{2dn}((\Psi^n_{z, \tilde z})^{-1}(t))$
of the standard Gaussian noise law under a trajectory-based coalescence map. -/
def coalescencePushforwardDensity {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (t : NoiseSpace d n) : ℝ :=
  stdGaussianNoiseDensity d n (trajectoryCoalescenceMap gradU γ h n zTilde z (-y) t)

theorem coalescencePushforwardDensity_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (t : NoiseSpace d n) :
    coalescencePushforwardDensity gradU γ h n z zTilde y t =
      stdGaussianNoiseDensity d n (trajectoryCoalescenceMap gradU γ h n zTilde z (-y) t) := by rfl

theorem coalescencePushforwardDensity_pos {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (t : NoiseSpace d n) :
    0 < coalescencePushforwardDensity gradU γ h n z zTilde y t :=
  stdGaussianNoiseDensity_pos d n _

theorem coalescencePushforwardDensity_nonneg {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ h : ℝ) (n : ℕ) (z zTilde : PhaseSpace d) (y : Fin (n + 1) → PhaseSpace d)
    (t : NoiseSpace d n) :
    0 ≤ coalescencePushforwardDensity gradU γ h n z zTilde y t :=
  (coalescencePushforwardDensity_pos gradU γ h n z zTilde y t).le

/-- Continuity of `coalescencePushforwardDensity` for $U \in C^2$, $\gamma, h > 0$, and
$y_0 = \tilde z - z$. -/
theorem continuous_coalescencePushforwardDensity {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z) :
    Continuous (coalescencePushforwardDensity (gradient U) γ h n z zTilde y) :=
  (continuous_stdGaussianNoiseDensity d n).comp
    (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).2.2.1.continuous

/-- Pushforward of `stdGaussian (NoiseSpace d n)` under `trajectoryCoalescenceMap` has Lebesgue
density `coalescencePushforwardDensity`. -/
theorem map_trajectoryCoalescenceMap_stdGaussian_eq_withDensity {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z) :
    (stdGaussian (NoiseSpace d n)).map
        (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal
          (coalescencePushforwardDensity (gradient U) γ h n z zTilde y t)) := by
  obtain ⟨hΦ_diff, hΦ_bij, _, _, _, _, _, hΦ_abs_det⟩ :=
    trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0
  have hleft := (trajectoryCoalescenceMap_inv (gradient U) hγ hh n z zTilde y hy0).1
  ext s hs
  rw [Measure.map_apply hΦ_diff.continuous.measurable hs,
    stdGaussian_noiseSpace_eq_withDensity d n,
    withDensity_apply _ (hΦ_diff.continuous.measurable hs), withDensity_apply _ hs]
  have himg := Set.image_preimage_eq s hΦ_bij.surjective
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (NoiseSpace d n))
    (hΦ_diff.continuous.measurable hs)
    (fun x _ ↦ (hΦ_diff.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    hΦ_bij.injective.injOn
    (fun t ↦ ENNReal.ofReal (coalescencePushforwardDensity (gradient U) γ h n z zTilde y t))
  rw [himg] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun (hΦ_diff.continuous.measurable hs) fun x _ ↦ ?_
  rw [hΦ_abs_det x, ENNReal.ofReal_one, one_mul, coalescencePushforwardDensity_def, hleft x]

private lemma integrable_and_integral_one_of_withDensity {X : Type*} [MeasurableSpace X]
    {ρ μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hμ : μ = ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable f ρ ∧ ∫ x, f x ∂ρ = 1 := by
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ < ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ]
    exact measure_lt_top μ Set.univ
  have hfi : Integrable f ρ := ⟨hf.aestronglyMeasurable, by
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 _)] using hlt⟩
  refine ⟨hfi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) zero_le_one).mp ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)
  rwa [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ,
    ← ENNReal.ofReal_one] at h

end Densities

/-! ### 2. Rejection-Sampling Construction and Measure-Theoretic Helpers -/

section RejectionConstruction

variable {Ω E : Type*}

/-- Acceptance event $A = \{U \le \varphi(\Phi(\xi)) / \psi(\Phi(\xi))\}$ of the rejection
coupling (`\eqref{eq: acceptance criterion}`). -/
def rejectionAcceptEvent (φ ψ : E → ℝ) (Φ : E → E) (ξ : Ω → E) (u : Ω → ℝ) : Set Ω :=
  {ω | u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω))}

theorem rejectionAcceptEvent_def (φ ψ : E → ℝ) (Φ : E → E) (ξ : Ω → E) (u : Ω → ℝ) :
    rejectionAcceptEvent φ ψ Φ ξ u = {ω | u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω))} := by rfl

@[simp] theorem mem_rejectionAcceptEvent_iff (φ ψ : E → ℝ) (Φ : E → E) (ξ : Ω → E) (u : Ω → ℝ)
    (ω : Ω) :
    ω ∈ rejectionAcceptEvent φ ψ Φ ξ u ↔ u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω)) := by rfl

/-- Per-trial rejection-sampling acceptance event
$B_j = \{V_j \le 1 - \psi(\eta_j) / \varphi(\eta_j)\}$ (0-indexed in $j \in \mathbb{N}$). -/
def rejectionTrialEvent (φ ψ : E → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (j : ℕ) : Set Ω :=
  {ω | v j ω ≤ 1 - ψ (η j ω) / φ (η j ω)}

theorem rejectionTrialEvent_def (φ ψ : E → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (j : ℕ) :
    rejectionTrialEvent φ ψ η v j = {ω | v j ω ≤ 1 - ψ (η j ω) / φ (η j ω)} := by rfl

@[simp] theorem mem_rejectionTrialEvent_iff (φ ψ : E → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) :
    ω ∈ rejectionTrialEvent φ ψ η v j ↔ v j ω ≤ 1 - ψ (η j ω) / φ (η j ω) := by rfl

/-- Rejection-trial stopping index $N = \inf \{j \in \mathbb{N} : \omega \in B_j\}$
(`\eqref{eq: rejection criterion}`, 0-indexed). -/
def rejectionTrialIndex (φ ψ : E → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  sInf {j : ℕ | ω ∈ rejectionTrialEvent φ ψ η v j}

theorem rejectionTrialIndex_def (φ ψ : E → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (ω : Ω) :
    rejectionTrialIndex φ ψ η v ω = sInf {j : ℕ | ω ∈ rejectionTrialEvent φ ψ η v j} := by rfl

/-- Rejection-sampling coupled noise
$\tilde\xi = \Phi(\xi)\,\mathbf{1}_A + \eta_N\,\mathbf{1}_{A^c}$
(`\eqref{eq: coupling definition}`). -/
def rejectionCoupledNoise (φ ψ : E → ℝ) (Φ : E → E)
    (ξ : Ω → E) (u : Ω → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (ω : Ω) : E :=
  if u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω)) then Φ (ξ ω)
  else η (rejectionTrialIndex φ ψ η v ω) ω

theorem rejectionCoupledNoise_def (φ ψ : E → ℝ) (Φ : E → E)
    (ξ : Ω → E) (u : Ω → ℝ) (η : ℕ → Ω → E) (v : ℕ → Ω → ℝ) (ω : Ω) :
    rejectionCoupledNoise φ ψ Φ ξ u η v ω =
      if u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω)) then Φ (ξ ω)
      else η (rejectionTrialIndex φ ψ η v ω) ω := by rfl

theorem rejectionCoupledNoise_of_mem_accept {φ ψ : E → ℝ} {Φ : E → E}
    {ξ : Ω → E} {u : Ω → ℝ} {η : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ rejectionAcceptEvent φ ψ Φ ξ u) :
    rejectionCoupledNoise φ ψ Φ ξ u η v ω = Φ (ξ ω) := by
  rw [rejectionCoupledNoise_def, ite_eq_left_iff]; intro h; exact absurd hω h

theorem rejectionCoupledNoise_of_not_mem_accept {φ ψ : E → ℝ} {Φ : E → E}
    {ξ : Ω → E} {u : Ω → ℝ} {η : ℕ → Ω → E} {v : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ω ∉ rejectionAcceptEvent φ ψ Φ ξ u) :
    rejectionCoupledNoise φ ψ Φ ξ u η v ω = η (rejectionTrialIndex φ ψ η v ω) ω := by
  rw [rejectionCoupledNoise_def, ite_eq_right_iff]; intro h; exact absurd h hω

private def rejectionSample (φ ψ : E → ℝ) (p : (ℕ → E) × (ℕ → ℝ)) : E :=
  p.1 (sInf {j : ℕ | p.2 j ≤ 1 - ψ (p.1 j) / φ (p.1 j)})

private lemma firstHit_sInf_eq {P : ℕ → Prop} {k : ℕ} (hk : P k) (hprev : ∀ i < k, ¬ P i) :
    sInf {j : ℕ | P j} = k :=
  le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k, hk⟩ fun j hj ↦ not_lt.mp fun hlt ↦ hprev j hlt hj)

private lemma sInf_eq_iff_firstHit {P : ℕ → Prop} (k : ℕ) :
    sInf {j : ℕ | P j} = k ↔ (P k ∧ ∀ i < k, ¬ P i) ∨ (k = 0 ∧ ∀ j, ¬ P j) := by
  constructor
  · intro h
    by_cases hne : {j : ℕ | P j}.Nonempty
    · exact Or.inl ⟨h ▸ Nat.sInf_mem hne, fun i hi hPi ↦ by
        have hle := Nat.sInf_le hPi; rw [h] at hle; omega⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at h
      exact Or.inr ⟨h.symm, fun j hj ↦ hne ⟨j, hj⟩⟩
  · rintro (⟨hk, hprev⟩ | ⟨rfl, hnone⟩)
    · exact firstHit_sInf_eq hk hprev
    · rw [Set.eq_empty_of_forall_notMem hnone, Nat.sInf_empty]

private lemma measurable_firstHitIndex {α : Type*} [MeasurableSpace α]
    {B : ℕ → Set α} (hB : ∀ j, MeasurableSet (B j)) :
    Measurable (fun a : α ↦ sInf {j : ℕ | a ∈ B j}) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : (fun a : α ↦ sInf {j : ℕ | a ∈ B j}) ⁻¹' {k} =
      (B k ∩ ⋂ i ∈ Finset.range k, (B i)ᶜ) ∪ ({_a : α | k = 0} ∩ ⋂ j : ℕ, (B j)ᶜ) := by
    ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact sInf_eq_iff_firstHit k
  rw [hpre]
  exact ((hB k).inter (Finset.measurableSet_biInter (Finset.range k) fun i _ ↦ (hB i).compl)).union
    ((MeasurableSet.const (k = 0)).inter (MeasurableSet.iInter fun j ↦ (hB j).compl))

private lemma measurable_rejectionSample [MeasurableSpace E] {φ ψ : E → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) : Measurable (rejectionSample φ ψ) := by
  let B : ℕ → Set ((ℕ → E) × (ℕ → ℝ)) := fun j ↦ {p | p.2 j ≤ 1 - ψ (p.1 j) / φ (p.1 j)}
  have hB : ∀ j, MeasurableSet (B j) := fun j ↦
    measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
      (measurable_const.sub ((hψ.comp ((measurable_pi_apply j).comp measurable_fst)).div
        (hφ.comp ((measurable_pi_apply j).comp measurable_fst))))
  let idx : (ℕ → E) × (ℕ → ℝ) → ℕ := fun p ↦ sInf {j : ℕ | p ∈ B j}
  have hidx : Measurable idx := measurable_firstHitIndex hB
  intro s hs
  have hpre : rejectionSample φ ψ ⁻¹' s =
      ⋃ k : ℕ, (idx ⁻¹' {k} ∩ ((fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k) ⁻¹' s)) := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨idx p, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ by change p.1 (idx p) ∈ s; rwa [hk]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (hidx (measurableSet_singleton k)).inter (((measurable_pi_apply k).comp measurable_fst) hs)

private lemma measurableSet_rejectionAcceptEvent [MeasurableSpace Ω] [MeasurableSpace E]
    {φ ψ : E → ℝ} {Φ : E → E} {ξ : Ω → E} {u : Ω → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hξ : Measurable ξ) (hu : Measurable u) :
    MeasurableSet (rejectionAcceptEvent φ ψ Φ ξ u) :=
  measurableSet_le hu ((hφ.comp (hΦ.comp hξ)).div (hψ.comp (hΦ.comp hξ)))

private lemma measurable_rejectionCoupledNoise [MeasurableSpace Ω] [MeasurableSpace E]
    {φ ψ : E → ℝ} {Φ : E → E} {ξ : Ω → E} {u : Ω → ℝ}
    {η : ℕ → Ω → E} {v : ℕ → Ω → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hξ : Measurable ξ) (hu : Measurable u)
    (hη : ∀ j, Measurable (η j)) (hv : ∀ j, Measurable (v j)) :
    Measurable (rejectionCoupledNoise φ ψ Φ ξ u η v) := by
  have heq : rejectionCoupledNoise φ ψ Φ ξ u η v =
      fun ω ↦ if u ω ≤ φ (Φ (ξ ω)) / ψ (Φ (ξ ω)) then Φ (ξ ω)
        else rejectionSample φ ψ (fun j ↦ η j ω, fun j ↦ v j ω) :=
    funext fun ω ↦ rejectionCoupledNoise_def φ ψ Φ ξ u η v ω
  rw [heq]
  exact Measurable.ite (measurableSet_rejectionAcceptEvent hφ hψ hΦ hξ hu) (hΦ.comp hξ)
    ((measurable_rejectionSample hφ hψ).comp
      ((measurable_pi_iff.mpr hη).prodMk (measurable_pi_iff.mpr hv)))

private lemma uniformMeasure_zero_one_Iic_any (p : ℝ) :
    uniformMeasure 0 1 (Set.Iic p) = ENNReal.ofReal (max 0 (min 1 p)) := by
  by_cases hp : 0 ≤ p
  · rw [max_eq_right (le_min zero_le_one hp)]; exact uniformMeasure_zero_one_Iic hp
  · push Not at hp
    rw [max_eq_left ((min_le_right 1 p).trans hp.le), ENNReal.ofReal_zero,
      uniformMeasure_zero_one_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic]
    have hemp : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hxp h0 _; linarith
    rw [hemp, measure_empty]

private lemma map_pair_infinitePi_prod.{u} {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
        (fun p : (ℕ → α) × (ℕ → β) ↦ fun j : ℕ ↦ (p.1 j, p.2 j)) =
      Measure.infinitePi fun _ : ℕ ↦ μ.prod ν := by
  let Y : Bool → Type u := fun b ↦ match b with | true => α | false => β
  let instM : ∀ b : Bool, MeasurableSpace (Y b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let P : ∀ b : Bool, Measure (Y b) := fun b ↦
    match b with | true => μ | false => ν
  have instP : ∀ b : Bool, IsProbabilityMeasure (P b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let eBool : (∀ b : Bool, Y b) ≃ᵐ α × β :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p b ↦ match b with | true => p.1 | false => p.2
      left_inv := fun f ↦ by funext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
      measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
        cases b
        · exact measurable_snd
        · exact measurable_fst }
  have hBool_map : (Measure.infinitePi P).map eBool = μ.prod ν := by
    symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply eBool.measurable (hs.prod ht)]
    let u : ∀ b : Bool, Set (Y b) := fun b ↦ match b with | true => s | false => t
    have hpre : eBool ⁻¹' (s ×ˢ t) = Set.pi (Finset.univ : Finset Bool) u := by
      ext f; simp [eBool, u]
    rw [hpre, Measure.infinitePi_pi _ fun b _ ↦ by cases b <;> assumption]; simp [P, u]
  let eOuter : (∀ b : Bool, ℕ → Y b) ≃ᵐ (ℕ → α) × (ℕ → β) :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p b ↦ match b with | true => p.1 | false => p.2
      left_inv := fun f ↦ by funext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
      measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
        cases b
        · exact measurable_snd
        · exact measurable_fst }
  have hOuter_map :
      (Measure.infinitePi fun b : Bool ↦ Measure.infinitePi fun _ : ℕ ↦ P b).map eOuter =
        (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply eOuter.measurable (hs.prod ht)]
    let u : ∀ b : Bool, Set (ℕ → Y b) := fun b ↦ match b with | true => s | false => t
    have hpre : eOuter ⁻¹' (s ×ˢ t) = Set.pi (Finset.univ : Finset Bool) u := by
      ext f; simp [eOuter, u]
    rw [hpre, Measure.infinitePi_pi _ fun b _ ↦ by cases b <;> assumption]; simp [P, u]
  let swap : (n : ℕ) × Bool ≃ (b : Bool) × ℕ :=
    ⟨fun ⟨n, b⟩ ↦ ⟨b, n⟩, fun ⟨b, n⟩ ↦ ⟨n, b⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcomp :
      ((fun p : (ℕ → α) × (ℕ → β) ↦ fun j : ℕ ↦ (p.1 j, p.2 j)) ∘ eOuter) =
        (fun f (n : ℕ) ↦ eBool (f n)) ∘
          (MeasurableEquiv.piCurry (fun (_ : ℕ) (b : Bool) ↦ Y b)) ∘
          (MeasurableEquiv.piCongrLeft (fun q : (n : ℕ) × Bool ↦ Y q.2) swap.symm) ∘
          (MeasurableEquiv.piCurry (fun (b : Bool) (_ : ℕ) ↦ Y b)).symm := funext fun _ ↦ rfl
  have hm_pair : Measurable (fun p : (ℕ → α) × (ℕ → β) ↦ fun j : ℕ ↦ (p.1 j, p.2 j)) :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  have hm4 : Measurable (fun (f : ℕ → ∀ b : Bool, Y b) (n : ℕ) ↦ eBool (f n)) :=
    measurable_pi_iff.mpr fun j ↦ eBool.measurable.comp (measurable_pi_apply j)
  rw [← hOuter_map, Measure.map_map hm_pair eOuter.measurable, hcomp,
    ← Measure.map_map hm4
      (((MeasurableEquiv.piCurry _).measurable.comp
        ((MeasurableEquiv.piCongrLeft _ swap.symm).measurable.comp
          (MeasurableEquiv.piCurry _).symm.measurable))),
    ← Measure.map_map (MeasurableEquiv.piCurry _).measurable
      ((MeasurableEquiv.piCongrLeft _ swap.symm).measurable.comp
        (MeasurableEquiv.piCurry _).symm.measurable),
    ← Measure.map_map (MeasurableEquiv.piCongrLeft _ swap.symm).measurable
      (MeasurableEquiv.piCurry _).symm.measurable,
    Measure.infinitePi_map_piCurry_symm]
  have hstep2 :
      (Measure.infinitePi fun p : (b : Bool) × ℕ ↦ P p.1).map
          (MeasurableEquiv.piCongrLeft (fun q : (n : ℕ) × Bool ↦ Y q.2) swap.symm) =
        Measure.infinitePi fun q : (n : ℕ) × Bool ↦ P q.2 := by
    simpa [swap] using Measure.infinitePi_map_piCongrLeft
      (X := fun q : (n : ℕ) × Bool ↦ Y q.2) (μ := fun q : (n : ℕ) × Bool ↦ P q.2) swap.symm
  have hstep3 :
      (Measure.infinitePi fun q : (n : ℕ) × Bool ↦ P q.2).map
          (MeasurableEquiv.piCurry (fun (_ : ℕ) (b : Bool) ↦ Y b)) =
        Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi P :=
    Measure.infinitePi_map_piCurry (μ := fun (_ : ℕ) (b : Bool) ↦ P b)
  rw [hstep2, hstep3, Measure.infinitePi_map_pi _ (fun _ ↦ eBool.measurable)]
  simp_rw [hBool_map]

end RejectionConstruction

/-! ### 3. Non-Atomicity of the Multi-Step OBABO Law -/

section NonAtomicity

/-- For $d > 0$, $n > 0$, $U \in C^2$, and $\gamma, h > 0$, the $n$-step OBABO distribution
`obaboLaw (gradient U) γ h n z` is non-atomic (assigns measure $0$ to every singleton). -/
theorem obaboLaw_singleton_eq_zero {d : ℕ} (hd : 0 < d)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (z p : PhaseSpace d) :
    obaboLaw (gradient U) γ h n z {p} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hgrad : Measurable (gradient U) :=
    (contDiff_gradient_of_contDiff_two hU).continuous.measurable
  let κ := obaboKernel (gradient U) γ h hgrad
  have hstep : obaboLaw (gradient U) γ h (m + 1) z = ((κ ^ m) z).bind κ := by
    rw [obaboLaw_eq_obaboKernel_pow hgrad γ h (m + 1) z, add_comm m 1,
      ProbabilityTheory.Kernel.pow_add, pow_one, ProbabilityTheory.Kernel.comp_apply]
  rw [hstep, Measure.bind_apply (measurableSet_singleton p) κ.measurable.aemeasurable]
  have : Nontrivial (PhaseSpace d) :=
    ⟨EuclideanSpace.single (Sum.inl ⟨0, hd⟩) (1 : ℝ), 0, fun heq ↦ by
      have h0 := congrArg (fun v : PhaseSpace d ↦ v (Sum.inl ⟨0, hd⟩)) heq; simp at h0⟩
  have : NullSingletonClass (volume : Measure (PhaseSpace d)) := inferInstance
  have hκ_zero : ∀ w : PhaseSpace d, κ w {p} = 0 := fun w ↦ by
    have hbij := (obaboStep_diffeo hU hγ hh w).2.1
    have hmw := (obaboStep_diffeo hU hγ hh w).1.continuous.measurable
    obtain ⟨ζ₀, hζ₀⟩ := hbij.surjective p
    have hpre : obaboStep (gradient U) γ h w ⁻¹' {p} = {ζ₀} := by
      ext ζ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ hbij.injective (h.trans hζ₀.symm), fun h ↦ h ▸ hζ₀⟩
    rw [obaboKernel_apply, Measure.map_apply hmw (measurableSet_singleton p), hpre,
      TauCeti.Probability.stdGaussian_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton ζ₀), setLIntegral_measure_zero _ _ (by simp)]
  simp [hκ_zero]

end NonAtomicity

/-! ### 4. Proposition 3.21: Correct Marginals and Maximal Optimality -/

section Proposition321

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma prob_accept_inter_eq {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hξu : IndepFun ξ u P)
    {S : Set (NoiseSpace d n)} (hS : MeasurableSet S) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    P ({ω | Φ (ξ ω) ∈ S} ∩ rejectionAcceptEvent φ ψ Φ ξ u) =
      ∫⁻ t in S, ENNReal.ofReal (min (φ t) (ψ t)) ∂volume := by
  intro φ ψ Φ
  have hΦ_m : Measurable Φ :=
    (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have hφ_m : Measurable φ := measurable_stdGaussianNoiseDensity d n
  have hψ_m : Measurable ψ :=
    (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  let ν : Measure (NoiseSpace d n) := (stdGaussian (NoiseSpace d n)).map Φ
  have hν_law : HasLaw (Φ ∘ ξ) ν P :=
    ⟨hΦ_m.comp_aemeasurable hξ.aemeasurable, by
      rw [← AEMeasurable.map_map_of_aemeasurable hΦ_m.aemeasurable hξ.aemeasurable, hξ.map_eq]⟩
  have hprod_law := (hξu.comp hΦ_m measurable_id).hasLaw_prod hν_law hu
  let M : Set (NoiseSpace d n × ℝ) := {p | p.1 ∈ S ∧ p.2 ≤ φ p.1 / ψ p.1}
  have hM : MeasurableSet M :=
    (measurable_fst hS).inter
      (measurableSet_le measurable_snd ((hφ_m.comp measurable_fst).div (hψ_m.comp measurable_fst)))
  have hpair_m : Measurable (fun ω ↦ ((Φ ∘ ξ) ω, u ω)) := (hΦ_m.comp hξ_m).prodMk hu_m
  have hpre : {ω | Φ (ξ ω) ∈ S} ∩ rejectionAcceptEvent φ ψ Φ ξ u =
      (fun ω ↦ ((Φ ∘ ξ) ω, u ω)) ⁻¹' M := rfl
  rw [hpre, ← Measure.map_apply hpair_m hM, hprod_law.map_eq, Measure.prod_apply hM]
  have hsec : ∀ t : NoiseSpace d n,
      uniformMeasure 0 1 (Prod.mk t ⁻¹' M) =
        S.indicator (fun t ↦ ENNReal.ofReal (min 1 (φ t / ψ t))) t := fun t ↦ by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht,
        show Prod.mk t ⁻¹' M = Set.Iic (φ t / ψ t) by ext r; simp [M, ht]]
      exact uniformMeasure_zero_one_Iic
        (div_nonneg (stdGaussianNoiseDensity_nonneg d n t)
          (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y t))
    · rw [Set.indicator_of_notMem ht,
        show Prod.mk t ⁻¹' M = ∅ by ext r; simp [M, ht], measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator hS]
  dsimp only [ν]
  have hg_m : Measurable (fun t ↦ ENNReal.ofReal (min 1 (φ t / ψ t))) :=
    (measurable_const.min (hφ_m.div hψ_m)).ennreal_ofReal
  rw [map_trajectoryCoalescenceMap_stdGaussian_eq_withDensity hU hγ hh n z zTilde y hy0,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hψ_m.ennreal_ofReal hg_m hS]
  refine setLIntegral_congr_fun hS fun t _ ↦ ?_
  have hψ_pos := coalescencePushforwardDensity_pos (gradient U) γ h n z zTilde y t
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hψ_pos.le, mul_min_of_nonneg _ _ hψ_pos.le, mul_one,
    mul_div_cancel₀ _ hψ_pos.ne', min_comm]

private lemma prob_trial_inter_eq {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hηv_j : ∀ j, IndepFun (η j) (v j) P)
    (j : ℕ) {S : Set (NoiseSpace d n)} (hS : MeasurableSet S) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    P ({ω | η j ω ∈ S} ∩ rejectionTrialEvent φ ψ η v j) =
      ∫⁻ t in S, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume := by
  intro φ ψ
  have hφ_m : Measurable φ := measurable_stdGaussianNoiseDensity d n
  have hψ_m : Measurable ψ :=
    (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  have hprod_law := (hηv_j j).hasLaw_prod (hη j) (hv j)
  let M : Set (NoiseSpace d n × ℝ) := {p | p.1 ∈ S ∧ p.2 ≤ 1 - ψ p.1 / φ p.1}
  have hM : MeasurableSet M :=
    (measurable_fst hS).inter
      (measurableSet_le measurable_snd
        (measurable_const.sub ((hψ_m.comp measurable_fst).div (hφ_m.comp measurable_fst))))
  have hpre : {ω | η j ω ∈ S} ∩ rejectionTrialEvent φ ψ η v j =
      (fun ω ↦ (η j ω, v j ω)) ⁻¹' M := rfl
  rw [hpre, ← Measure.map_apply ((hη_m j).prodMk (hv_m j)) hM, hprod_law.map_eq,
    Measure.prod_apply hM]
  have hsec : ∀ t : NoiseSpace d n,
      uniformMeasure 0 1 (Prod.mk t ⁻¹' M) =
        S.indicator (fun t ↦ ENNReal.ofReal (max 0 (min 1 (1 - ψ t / φ t)))) t := fun t ↦ by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht,
        show Prod.mk t ⁻¹' M = Set.Iic (1 - ψ t / φ t) by ext r; simp [M, ht]]
      exact uniformMeasure_zero_one_Iic_any (1 - ψ t / φ t)
    · rw [Set.indicator_of_notMem ht,
        show Prod.mk t ⁻¹' M = ∅ by ext r; simp [M, ht], measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator hS, stdGaussian_noiseSpace_eq_withDensity d n]
  have hg_m : Measurable (fun t ↦ ENNReal.ofReal (max 0 (min 1 (1 - ψ t / φ t)))) :=
    (measurable_const.max
      (measurable_const.min (measurable_const.sub (hψ_m.div hφ_m)))).ennreal_ofReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hφ_m.ennreal_ofReal hg_m hS]
  refine setLIntegral_congr_fun hS fun t _ ↦ ?_
  have hφ_pos := stdGaussianNoiseDensity_pos d n t
  have hψ_pos := coalescencePushforwardDensity_pos (gradient U) γ h n z zTilde y t
  simp only [Pi.mul_apply]
  rw [min_eq_right (by linarith [div_pos hψ_pos hφ_pos] : 1 - ψ t / φ t ≤ 1),
    ← ENNReal.ofReal_mul hφ_pos.le, mul_max_of_nonneg _ _ hφ_pos.le, mul_zero,
    mul_sub, mul_one, mul_div_cancel₀ _ hφ_pos.ne']
  congr 1
  rcases le_or_gt (ψ t) (φ t) with hle | hlt
  · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]
  · rw [min_eq_left hlt.le, sub_self, max_eq_left (sub_nonpos.mpr hlt.le)]

private lemma prob_accept_compl_eq_lintegral {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hξu : IndepFun ξ u P) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    P (rejectionAcceptEvent φ ψ Φ ξ u)ᶜ =
      ∫⁻ t, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume := by
  intro φ ψ Φ
  have hΦ_m := (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have hφ_m := measurable_stdGaussianNoiseDensity d n
  have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  have hA_m := measurableSet_rejectionAcceptEvent hφ_m hψ_m hΦ_m hξ_m hu_m
  have hPA : P (rejectionAcceptEvent φ ψ Φ ξ u) =
      ∫⁻ t, ENNReal.ofReal (min (φ t) (ψ t)) ∂volume := by
    simpa [setLIntegral_univ] using
      prob_accept_inter_eq hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu MeasurableSet.univ
  have hsum : (∫⁻ t, ENNReal.ofReal (min (φ t) (ψ t)) ∂volume) +
      (∫⁻ t, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume) = 1 := by
    rw [← lintegral_add_left (hφ_m.min hψ_m).ennreal_ofReal]
    have hfun : (fun t ↦ ENNReal.ofReal (min (φ t) (ψ t)) +
        ENNReal.ofReal (φ t - min (φ t) (ψ t))) = fun t ↦ ENNReal.ofReal (φ t) := by
      funext t
      rw [← ENNReal.ofReal_add (le_min (stdGaussianNoiseDensity_nonneg d n t)
          (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y t))
        (sub_nonneg.mpr (min_le_left _ _)), add_sub_cancel]
    rw [hfun, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← stdGaussian_noiseSpace_eq_withDensity d n, measure_univ]
  have hne : ∫⁻ t, ENNReal.ofReal (min (φ t) (ψ t)) ∂volume ≠ ⊤ := by
    rw [← hPA]; exact measure_ne_top P _
  rw [prob_compl_eq_one_sub hA_m, hPA, ← hsum, ENNReal.add_sub_cancel_left hne]

private lemma dTV_stdGaussian_map_eq_prob_accept_compl {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hξu : IndepFun ξ u P) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
      P.real (rejectionAcceptEvent φ ψ Φ ξ u)ᶜ := by
  intro φ ψ Φ
  have hΦ_m := (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have hφ_m := measurable_stdGaussianNoiseDensity d n
  have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  have : IsProbabilityMeasure ((stdGaussian (NoiseSpace d n)).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_m.aemeasurable).mpr inferInstance
  obtain ⟨hφ_int, hφ_one⟩ := integrable_and_integral_one_of_withDensity hφ_m
    (stdGaussianNoiseDensity_nonneg d n) (stdGaussian_noiseSpace_eq_withDensity d n)
  obtain ⟨hψ_int, hψ_one⟩ := integrable_and_integral_one_of_withDensity hψ_m
    (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y)
    (map_trajectoryCoalescenceMap_stdGaussian_eq_withDensity hU hγ hh n z zTilde y hy0)
  have hmin_nn : ∀ t, 0 ≤ min (φ t) (ψ t) := fun t ↦
    le_min (stdGaussianNoiseDensity_nonneg d n t)
      (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y t)
  have hmin_int : Integrable (fun t ↦ min (φ t) (ψ t)) volume :=
    hφ_int.mono' (hφ_m.min hψ_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (hmin_nn t)]; exact min_le_left _ _)
  have hPA : P (rejectionAcceptEvent φ ψ Φ ξ u) =
      ∫⁻ t, ENNReal.ofReal (min (φ t) (ψ t)) ∂volume := by
    simpa [setLIntegral_univ] using
      prob_accept_inter_eq hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu MeasurableSet.univ
  have hPA_real : P.real (rejectionAcceptEvent φ ψ Φ ξ u) = ∫ t, min (φ t) (ψ t) ∂volume := by
    rw [measureReal_def, hPA,
      ← ofReal_integral_eq_lintegral_ofReal hmin_int (Filter.Eventually.of_forall hmin_nn),
      ENNReal.toReal_ofReal (integral_nonneg hmin_nn)]
  rw [map_trajectoryCoalescenceMap_stdGaussian_eq_withDensity hU hγ hh n z zTilde y hy0,
    stdGaussian_noiseSpace_eq_withDensity d n,
    dTV_eq_one_sub_integral_min_density hφ_m hψ_m (stdGaussianNoiseDensity_nonneg d n)
      (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y)
      hφ_int hψ_int hφ_one hψ_one,
    ← hPA_real, probReal_compl_eq_one_sub
      (measurableSet_rejectionAcceptEvent hφ_m hψ_m hΦ_m hξ_m hu_m)]

private lemma prob_rejectionSample_eq {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P)
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hη_indep : iIndepFun η P) (hv_indep : iIndepFun v P)
    (hξu : IndepFun ξ u P)
    (hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P)
    (hp_ne : P (rejectionAcceptEvent (stdGaussianNoiseDensity d n)
      (coalescencePushforwardDensity (gradient U) γ h n z zTilde y)
      (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ u)ᶜ ≠ 0)
    {S : Set (NoiseSpace d n)} (hS : MeasurableSet S) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    P {ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} =
      (∫⁻ t in S, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume) *
        (P (rejectionAcceptEvent φ ψ Φ ξ u)ᶜ)⁻¹ := by
  intro φ ψ Φ
  have hφ_m := measurable_stdGaussianNoiseDensity d n
  have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  have hη_all := hη_indep.hasLaw_infinitePi hη (measurable_pi_iff.mpr hη_m).aemeasurable
  have hv_all := hv_indep.hasLaw_infinitePi hv (measurable_pi_iff.mpr hv_m).aemeasurable
  have hpair_law : HasLaw (fun ω j ↦ (η j ω, v j ω))
      (Measure.infinitePi fun _ : ℕ ↦
        (stdGaussian (NoiseSpace d n)).prod (uniformMeasure 0 1)) P := by
    have hm_pair : Measurable (fun p : (ℕ → NoiseSpace d n) × (ℕ → ℝ) ↦
        fun j : ℕ ↦ (p.1 j, p.2 j)) :=
      measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
    refine ⟨(measurable_pi_iff.mpr fun j ↦ (hη_m j).prodMk (hv_m j)).aemeasurable, ?_⟩
    change P.map ((fun p : (ℕ → NoiseSpace d n) × (ℕ → ℝ) ↦ fun j ↦ (p.1 j, p.2 j)) ∘
      fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) = _
    rw [← Measure.map_map hm_pair
      ((measurable_pi_iff.mpr hη_m).prodMk (measurable_pi_iff.mpr hv_m)),
      (hηv.hasLaw_prod hη_all hv_all).map_eq, map_pair_infinitePi_prod]
  have hηv_j : ∀ j, IndepFun (η j) (v j) P := fun j ↦
    hηv.comp (measurable_pi_apply j) (measurable_pi_apply j)
  have hZ_indep : iIndepFun (fun j ω ↦ (η j ω, v j ω)) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun j ↦ (hηv_j j).hasLaw_prod (hη j) (hv j))
      (measurable_pi_iff.mpr fun j ↦ (hη_m j).prodMk (hv_m j)).aemeasurable).mpr hpair_law
  let B := rejectionTrialEvent φ ψ η v
  have hB_m : ∀ j, MeasurableSet (B j) := fun j ↦
    measurableSet_le (hv_m j)
      (measurable_const.sub ((hψ_m.comp (hη_m j)).div (hφ_m.comp (hη_m j))))
  let p : ℝ≥0∞ := P (rejectionAcceptEvent φ ψ Φ ξ u)ᶜ
  let q : ℝ≥0∞ := 1 - p
  have hPBc : ∀ j, P (B j)ᶜ = q := fun j ↦ by
    have h1 := prob_trial_inter_eq hU hγ hh z zTilde y hy0
      hη_m hv_m hη hv hηv_j j MeasurableSet.univ
    have h2 := prob_accept_compl_eq_lintegral hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu
    dsimp only at h1 h2
    rw [setLIntegral_univ] at h1
    rw [prob_compl_eq_one_sub (hB_m j), show P (B j) = p by simpa [B, p] using h1.trans h2.symm]
  let F : ℕ → Set Ω := fun k ↦ B k ∩ ⋂ i ∈ Finset.range k, (B i)ᶜ
  have hF_m : ∀ k, MeasurableSet (F k) := fun k ↦
    (hB_m k).inter (Finset.measurableSet_biInter (Finset.range k) fun i _ ↦ (hB_m i).compl)
  have hF_disj : Pairwise (Function.onFun Disjoint F) := fun k₁ k₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Set.mem_iInter₂.mp h₂.2 k₁ (Finset.mem_range.mpr hlt)) h₁.1
    · exact (Set.mem_iInter₂.mp h₁.2 k₂ (Finset.mem_range.mpr hgt)) h₂.1
  let M_rej : Set (NoiseSpace d n × ℝ) := {r | r.2 ≤ 1 - ψ r.1 / φ r.1}
  have hM_rej : MeasurableSet M_rej :=
    measurableSet_le measurable_snd
      (measurable_const.sub ((hψ_m.comp measurable_fst).div (hφ_m.comp measurable_fst)))
  have hterm : ∀ (T : Set (NoiseSpace d n)) (_ : MeasurableSet T) (k : ℕ),
      P ({ω | η k ω ∈ T} ∩ F k) =
        (∫⁻ t in T, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume) * q ^ k := by
    intro T hT k
    let M_T : Set (NoiseSpace d n × ℝ) := {r | r.1 ∈ T ∧ r.2 ≤ 1 - ψ r.1 / φ r.1}
    let sets : ℕ → Set (NoiseSpace d n × ℝ) := fun i ↦ if i = k then M_T else M_rejᶜ
    have hsets_m : ∀ i ∈ insert k (Finset.range k), MeasurableSet (sets i) := fun i _ ↦ by
      dsimp only [sets]; split_ifs
      · exact (measurable_fst hT).inter hM_rej
      · exact hM_rej.compl
    have hinter : {ω | η k ω ∈ T} ∩ F k =
        ⋂ i ∈ insert k (Finset.range k), (fun ω ↦ (η i ω, v i ω)) ⁻¹' sets i := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, F, B, Set.mem_iInter,
        Finset.mem_insert, Finset.mem_range, Set.mem_compl_iff, Set.mem_preimage, sets]
      refine ⟨fun ⟨hTω, hBk, hprev⟩ i hi ↦ ?_, fun h ↦ ?_⟩
      · rcases hi with rfl | hi
        · simp only [ite_true, M_T, Set.mem_ofPred_eq]; exact ⟨hTω, hBk⟩
        · simp only [Nat.ne_of_lt hi, ite_false, Set.mem_compl_iff, M_rej, Set.mem_ofPred_eq]
          exact hprev i hi
      · have hk := h k (Or.inl rfl); simp only [ite_true, M_T, Set.mem_ofPred_eq] at hk
        refine ⟨hk.1, hk.2, fun i hi ↦ ?_⟩
        have hbi := h i (Or.inr hi)
        simp only [Nat.ne_of_lt hi, ite_false, Set.mem_compl_iff, M_rej, Set.mem_ofPred_eq] at hbi
        exact hbi
    rw [hinter, hZ_indep.measure_inter_preimage_eq_mul (insert k (Finset.range k)) hsets_m,
      Finset.prod_insert (by simp)]
    have hk_eq : P ((fun ω ↦ (η k ω, v k ω)) ⁻¹' sets k) =
        ∫⁻ t in T, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume := by
      rw [show (fun ω ↦ (η k ω, v k ω)) ⁻¹' sets k = {ω | η k ω ∈ T} ∩ rejectionTrialEvent φ ψ η v k
        by ext ω; simp [sets, M_T, rejectionTrialEvent]]
      exact prob_trial_inter_eq hU hγ hh z zTilde y hy0 hη_m hv_m hη hv hηv_j k hT
    have hprod_eq : ∏ i ∈ Finset.range k, P ((fun ω ↦ (η i ω, v i ω)) ⁻¹' sets i) = q ^ k := by
      calc
        ∏ i ∈ Finset.range k, P ((fun ω ↦ (η i ω, v i ω)) ⁻¹' sets i)
            = ∏ _i ∈ Finset.range k, q := Finset.prod_congr rfl fun i hi ↦ by
              rw [show (fun ω ↦ (η i ω, v i ω)) ⁻¹' sets i = (B i)ᶜ by
                ext ω; simp [sets, Nat.ne_of_lt (Finset.mem_range.mp hi), M_rej, B,
                  rejectionTrialEvent], hPBc i]
        _ = q ^ k := by simp
    rw [hk_eq, hprod_eq]
  have hgeom : ∑' k : ℕ, q ^ k = p⁻¹ := by
    rw [ENNReal.tsum_geometric q, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  have hunion_one : P (⋃ k : ℕ, F k) = 1 := by
    rw [measure_iUnion hF_disj hF_m]
    have hFk : ∀ k, P (F k) = p * q ^ k := fun k ↦ by
      have h := hterm Set.univ MeasurableSet.univ k
      have h2 := prob_accept_compl_eq_lintegral hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu
      dsimp only at h2
      rw [setLIntegral_univ, ← h2] at h; simpa [p] using h
    simp_rw [hFk, ENNReal.tsum_mul_left, hgeom]
    exact ENNReal.mul_inv_cancel hp_ne (measure_ne_top P _)
  have hsymm : P {ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} =
      P (⋃ k : ℕ, ({ω | η k ω ∈ S} ∩ F k)) := by
    refine measure_congr ?_
    have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ k : ℕ, F k := by
      rw [ae_iff]
      change P (⋃ k : ℕ, F k)ᶜ = 0
      rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hF_m), hunion_one, tsub_self]
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
    have hidx : rejectionTrialIndex φ ψ η v ω = k :=
      firstHit_sInf_eq hk.1 fun i hi ↦ Set.mem_iInter₂.mp hk.2 i (Finset.mem_range.mpr hi)
    refine ⟨fun hSω ↦ Set.mem_iUnion.mpr ⟨k, hidx ▸ hSω, hk⟩, fun hmem ↦ ?_⟩
    obtain ⟨j, hjS, hjF⟩ := Set.mem_iUnion.mp hmem
    have hjk : j = k := by_contra fun hne ↦ Set.disjoint_left.mp (hF_disj hne) hjF hk
    rw [hidx, ← hjk]; exact hjS
  have hdisj_S : Pairwise (Function.onFun Disjoint fun k ↦ {ω | η k ω ∈ S} ∩ F k) :=
    fun k₁ k₂ hne ↦ (hF_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_S : ∀ k, MeasurableSet ({ω | η k ω ∈ S} ∩ F k) := fun k ↦
    (hη_m k hS).inter (hF_m k)
  rw [hsymm, measure_iUnion hdisj_S hmeas_S]
  simp_rw [hterm S hS, ENNReal.tsum_mul_left, hgeom]; rfl

/-- Step 1 of Proposition 3.21: the rejection-sampling coupled noise $\tilde\xi$ has standard
Gaussian law $\mathcal{N}(0, I_{2dn})$. -/
theorem hasLaw_rejectionCoupledNoise {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P)
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hη_indep : iIndepFun η P) (hv_indep : iIndepFun v P)
    (hξu : IndepFun ξ u P)
    (hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P) :
    HasLaw (rejectionCoupledNoise (stdGaussianNoiseDensity d n)
        (coalescencePushforwardDensity (gradient U) γ h n z zTilde y)
        (trajectoryCoalescenceMap (gradient U) γ h n z zTilde y) ξ u η v)
      (stdGaussian (NoiseSpace d n)) P := by
  let φ := stdGaussianNoiseDensity d n
  let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
  let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
  let A := rejectionAcceptEvent φ ψ Φ ξ u
  let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
  have hΦ_m := (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have hφ_m := measurable_stdGaussianNoiseDensity d n
  have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
  have hA_m := measurableSet_rejectionAcceptEvent hφ_m hψ_m hΦ_m hξ_m hu_m
  have htilde_m := measurable_rejectionCoupledNoise hφ_m hψ_m hΦ_m hξ_m hu_m hη_m hv_m
  refine ⟨htilde_m.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply htilde_m hS, stdGaussian_noiseSpace_eq_withDensity d n,
    withDensity_apply _ hS]
  have hsplit : tildeXi ⁻¹' S =
      ({ω | Φ (ξ ω) ∈ S} ∩ A) ∪ ({ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} ∩ Aᶜ) := by
    ext ω; by_cases hω : ω ∈ A
    · simp [tildeXi, rejectionCoupledNoise_of_mem_accept hω, hω]
    · simp [tildeXi, rejectionCoupledNoise_of_not_mem_accept hω, hω]
  have hηN_m : Measurable (fun ω ↦ η (rejectionTrialIndex φ ψ η v ω) ω) :=
    (measurable_rejectionSample hφ_m hψ_m).comp
      ((measurable_pi_iff.mpr hη_m).prodMk (measurable_pi_iff.mpr hv_m))
  have hdisj : Disjoint ({ω | Φ (ξ ω) ∈ S} ∩ A)
      ({ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} ∩ Aᶜ) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  rw [hsplit, measure_union hdisj ((hηN_m hS).inter hA_m.compl),
    prob_accept_inter_eq hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu hS]
  have h2 : P ({ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} ∩ Aᶜ) =
      ∫⁻ t in S, ENNReal.ofReal (φ t - min (φ t) (ψ t)) ∂volume := by
    by_cases hp0 : P Aᶜ = 0
    · rw [measure_mono_null Set.inter_subset_right hp0]
      symm; refine le_antisymm ?_ zero_le
      exact (setLIntegral_le_lintegral S _).trans_eq
        ((prob_accept_compl_eq_lintegral hU hγ hh z zTilde y hy0
          hξ_m hu_m hξ hu hξu).symm.trans hp0)
    · have hindep_ηN := hindep.comp measurable_id (measurable_rejectionSample hφ_m hψ_m)
      let Aset : Set (NoiseSpace d n × ℝ) := {p | ¬ p.2 ≤ φ (Φ p.1) / ψ (Φ p.1)}
      have hAset : MeasurableSet Aset :=
        (measurableSet_le measurable_snd
          ((hφ_m.comp (hΦ_m.comp measurable_fst)).div
            (hψ_m.comp (hΦ_m.comp measurable_fst)))).compl
      have hprod_inter :
          P ({ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} ∩ Aᶜ) =
            P {ω | η (rejectionTrialIndex φ ψ η v ω) ω ∈ S} * P Aᶜ := by
        rw [Set.inter_comm]
        exact (hindep_ηN.measure_inter_preimage_eq_mul Aset S hAset hS).trans (mul_comm _ _)
      rw [hprod_inter,
        prob_rejectionSample_eq hU hγ hh z zTilde y hy0 hξ_m hu_m hη_m hv_m hξ hu hη hv
          hη_indep hv_indep hξu hηv hp0 hS,
        mul_assoc, ENNReal.inv_mul_cancel hp0 (measure_ne_top P _), mul_one]
  rw [h2, ← lintegral_add_left (hφ_m.min hψ_m).ennreal_ofReal]
  refine setLIntegral_congr_fun hS fun t _ ↦ ?_
  rw [← ENNReal.ofReal_add (le_min (stdGaussianNoiseDensity_nonneg d n t)
      (coalescencePushforwardDensity_nonneg (gradient U) γ h n z zTilde y t))
    (sub_nonneg.mpr (min_le_left _ _)), add_sub_cancel]

/-- First equality of Proposition 3.21:
$d_{\mathrm{TV}}(\mathcal{N}(0, I_{2dn}), \Phi_*\mathcal{N}(0, I_{2dn}))
= \mathbb{P}(\tilde\xi \neq \Phi(\xi))$. -/
theorem dTV_eq_prob_rejectionCoupledNoise_ne {d n : ℕ} (hn : 0 < n)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d) (hy0 : y 0 = zTilde - z)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P)
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hη_indep : iIndepFun η P) (hv_indep : iIndepFun v P)
    (hξu : IndepFun ξ u P)
    (hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
      P.real {ω | rejectionCoupledNoise φ ψ Φ ξ u η v ω ≠ Φ (ξ ω)} := by
  intro φ ψ Φ
  let A := rejectionAcceptEvent φ ψ Φ ξ u
  let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (NoiseSpace 0 n) :=
      ⟨fun a b ↦ by ext ⟨_, s⟩; rcases s with i | i <;> exact Fin.elim0 i⟩
    have hemp : {ω | tildeXi ω ≠ Φ (ξ ω)} = ∅ := by
      ext ω; simp [Subsingleton.elim (tildeXi ω) (Φ (ξ ω))]
    have hΦ_id : Φ = id := funext fun x ↦ Subsingleton.elim _ _
    change dTV (stdGaussian (NoiseSpace 0 n)) ((stdGaussian (NoiseSpace 0 n)).map Φ) =
      P.real {ω | tildeXi ω ≠ Φ (ξ ω)}
    rw [hemp, hΦ_id, Measure.map_id, dTV_self, measureReal_empty]
  · rw [dTV_stdGaussian_map_eq_prob_accept_compl hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu]
    suffices hmeas_eq : P Aᶜ = P {ω | tildeXi ω ≠ Φ (ξ ω)} by
      rw [measureReal_def, measureReal_def, hmeas_eq]
    have hsub : {ω | tildeXi ω ≠ Φ (ξ ω)} ⊆ Aᶜ := fun ω hne hω ↦
      hne (rejectionCoupledNoise_of_mem_accept hω)
    by_cases hp0 : P Aᶜ = 0
    · rw [hp0, measure_mono_null hsub hp0]
    · have hΦ_m :=
        (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
      have hφ_m := measurable_stdGaussianNoiseDensity d n
      have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
      have hηN_m : Measurable (fun ω ↦ η (rejectionTrialIndex φ ψ η v ω) ω) :=
        (measurable_rejectionSample hφ_m hψ_m).comp
          ((measurable_pi_iff.mpr hη_m).prodMk (measurable_pi_iff.mpr hv_m))
      have hindep_ξηN : IndepFun ξ (fun ω ↦ η (rejectionTrialIndex φ ψ η v ω) ω) P :=
        hindep.comp measurable_fst (measurable_rejectionSample hφ_m hψ_m)
      have : Nontrivial (NoiseSpace d n) :=
        ⟨EuclideanSpace.single (⟨0, hn⟩, Sum.inl ⟨0, hd⟩) (1 : ℝ), 0, fun heq ↦ by
          have h0 := congrArg (fun x : NoiseSpace d n ↦ x (⟨0, hn⟩, Sum.inl ⟨0, hd⟩)) heq
          simp at h0⟩
      have : NullSingletonClass (volume : Measure (NoiseSpace d n)) := inferInstance
      have hηN_atomless : ∀ y₀ : NoiseSpace d n,
          P {ω | η (rejectionTrialIndex φ ψ η v ω) ω = y₀} = 0 := fun y₀ ↦ by
        have h := prob_rejectionSample_eq hU hγ hh z zTilde y hy0 hξ_m hu_m hη_m hv_m hξ hu hη hv
          hη_indep hv_indep hξu hηv hp0 (measurableSet_singleton y₀)
        have hvol0 : (volume : Measure (NoiseSpace d n)) {y₀} = 0 := by simp
        simpa [setLIntegral_measure_zero _ _ hvol0] using h
      have hdiff0 : P (Aᶜ \ {ω | tildeXi ω ≠ Φ (ξ ω)}) = 0 :=
        measure_mono_null (fun ω ⟨hωAc, hnot⟩ ↦ by
          simp only [Set.mem_ofPred_eq, not_not] at hnot ⊢
          exact (rejectionCoupledNoise_of_not_mem_accept hωAc).symm.trans hnot |>.symm)
          (no_coincidental_coalescence hξ_m hηN_m hindep_ξηN hηN_atomless hΦ_m)
      refine le_antisymm ?_ (measure_mono hsub)
      have hcov : Aᶜ ⊆ {ω | tildeXi ω ≠ Φ (ξ ω)} ∪ (Aᶜ \ {ω | tildeXi ω ≠ Φ (ξ ω)}) :=
        fun ω hω ↦ by
          by_cases h : tildeXi ω ≠ Φ (ξ ω)
          · exact Or.inl h
          · exact Or.inr ⟨hω, h⟩
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hdiff0, add_zero]))

/-- Second equality of Proposition 3.21:
$d_{\mathrm{TV}}(\mathcal{N}(0, I_{2dn}), \Phi_*\mathcal{N}(0, I_{2dn}))
= \mathbb{P}(\Psi^n_z(\xi) \neq \Psi^n_{\tilde z}(\tilde\xi))$. -/
theorem dTV_eq_prob_obaboMultiStep_ne {d n : ℕ} (hn : 0 < n)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hξu : IndepFun ξ u P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
      P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (rejectionCoupledNoise φ ψ Φ ξ u η v ω)} := by
  intro φ ψ Φ
  let A := rejectionAcceptEvent φ ψ Φ ξ u
  let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (NoiseSpace 0 n) :=
      ⟨fun a b ↦ by ext ⟨_, s⟩; rcases s with i | i <;> exact Fin.elim0 i⟩
    have : Subsingleton (PhaseSpace 0) :=
      ⟨fun a b ↦ by ext s; rcases s with i | i <;> exact Fin.elim0 i⟩
    have hemp : {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} = ∅ := by
      ext ω; simp [Subsingleton.elim (obaboMultiStep (gradient U) γ h n z (ξ ω))
        (obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω))]
    have hΦ_id : Φ = id := funext fun x ↦ Subsingleton.elim _ _
    change dTV (stdGaussian (NoiseSpace 0 n)) ((stdGaussian (NoiseSpace 0 n)).map Φ) =
      P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)}
    rw [hemp, hΦ_id, Measure.map_id, dTV_self, measureReal_empty]
  · rw [dTV_stdGaussian_map_eq_prob_accept_compl hU hγ hh z zTilde y hy0 hξ_m hu_m hξ hu hξu]
    suffices hmeas_eq : P Aᶜ = P {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} by
      rw [measureReal_def, measureReal_def, hmeas_eq]
    have hcoal := isCoalescenceMap_trajectoryCoalescenceMap (gradient U) hγ hh hn z zTilde y hy0 hyn
    have hsub : {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} ⊆ Aᶜ := fun ω hne hω ↦ by
      have hne' : obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω) := hne
      dsimp only [tildeXi] at hne'
      rw [rejectionCoupledNoise_of_mem_accept hω, isCoalescenceMap_apply hcoal (ξ ω)] at hne'
      exact hne' rfl
    have hgrad := (contDiff_gradient_of_contDiff_two hU).continuous.measurable
    have hφ_m := measurable_stdGaussianNoiseDensity d n
    have hψ_m := (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
    have hηN_m : Measurable (fun ω ↦ η (rejectionTrialIndex φ ψ η v ω) ω) :=
      (measurable_rejectionSample hφ_m hψ_m).comp
        ((measurable_pi_iff.mpr hη_m).prodMk (measurable_pi_iff.mpr hv_m))
    have hΨz_m := measurable_obaboMultiStep hgrad γ h n z
    have hΨzTilde_m := measurable_obaboMultiStep hgrad γ h n zTilde
    have hindep_ηN_Ψz :=
      (hindep.comp (hΨz_m.comp measurable_fst) (measurable_rejectionSample hφ_m hψ_m)).symm
    have hΨz_atomless : ∀ p : PhaseSpace d,
        P {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) = p} = 0 := fun p ↦ by
      change P ((obaboMultiStep (gradient U) γ h n z ∘ ξ) ⁻¹' {p}) = 0
      rw [← Measure.map_apply (hΨz_m.comp hξ_m) (measurableSet_singleton p),
        ← Measure.map_map hΨz_m hξ_m, hξ.map_eq, ← obaboLaw_def]
      exact obaboLaw_singleton_eq_zero hd hU hγ hh hn z p
    have hdiff0 : P (Aᶜ \ {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)}) = 0 :=
      measure_mono_null (fun ω ⟨hωAc, hnot⟩ ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hnot ⊢
        dsimp only [tildeXi] at hnot
        rw [rejectionCoupledNoise_of_not_mem_accept hωAc] at hnot
        exact hnot.symm)
        (no_coincidental_coalescence hηN_m (hΨz_m.comp hξ_m) hindep_ηN_Ψz hΨz_atomless hΨzTilde_m)
    refine le_antisymm ?_ (measure_mono hsub)
    have hcov : Aᶜ ⊆ {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} ∪
        (Aᶜ \ {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)}) := fun ω hω ↦ by
      by_cases h : obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hdiff0, add_zero]))

/-- Proposition 3.21 (`prop: coupling has correct marginals and is optimal`) for an arbitrary
coalescing difference trajectory $y$ with $y_0 = \tilde z - z$ and $y_n = 0$. -/
theorem proposition_rejectionCoupling_marginals_and_optimal {d n : ℕ} (hn : 0 < n)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    (y : Fin (n + 1) → PhaseSpace d)
    (hy0 : y 0 = zTilde - z) (hyn : y ⟨n, Nat.lt_succ_self n⟩ = 0)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P)
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hη_indep : iIndepFun η P) (hv_indep : iIndepFun v P)
    (hξu : IndepFun ξ u P)
    (hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P) :
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
    HasLaw ξ (stdGaussian (NoiseSpace d n)) P ∧
      HasLaw tildeXi (stdGaussian (NoiseSpace d n)) P ∧
      IsCoupling
        (P.map fun ω ↦ (obaboMultiStep (gradient U) γ h n z (ξ ω),
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)))
        (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | tildeXi ω ≠ Φ (ξ ω)} ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} ∧
      dTV (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ≤
        P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} := by
  intro φ ψ Φ tildeXi
  have htilde_law := hasLaw_rejectionCoupledNoise hU hγ hh z zTilde y hy0 hξ_m hu_m hη_m hv_m
    hξ hu hη hv hη_indep hv_indep hξu hηv hindep
  have hgrad := (contDiff_gradient_of_contDiff_two hU).continuous.measurable
  have hΨz_m := measurable_obaboMultiStep hgrad γ h n z
  have hΨzTilde_m := measurable_obaboMultiStep hgrad γ h n zTilde
  have hΦ_m := (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have htilde_m := measurable_rejectionCoupledNoise (measurable_stdGaussianNoiseDensity d n)
    (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
    hΦ_m hξ_m hu_m hη_m hv_m
  have hlaw_z : HasLaw (fun ω ↦ obaboMultiStep (gradient U) γ h n z (ξ ω))
      (obaboLaw (gradient U) γ h n z) P :=
    ⟨(hΨz_m.comp hξ_m).aemeasurable, by
      change P.map (obaboMultiStep (gradient U) γ h n z ∘ ξ) = _
      rw [← Measure.map_map hΨz_m hξ_m, hξ.map_eq, obaboLaw_def]⟩
  have hlaw_zTilde : HasLaw (fun ω ↦ obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω))
      (obaboLaw (gradient U) γ h n zTilde) P :=
    ⟨(hΨzTilde_m.comp htilde_m).aemeasurable, by
      change P.map (obaboMultiStep (gradient U) γ h n zTilde ∘ tildeXi) = _
      rw [← Measure.map_map hΨzTilde_m htilde_m, htilde_law.map_eq, obaboLaw_def]⟩
  have hpair_m : Measurable (fun ω ↦ (obaboMultiStep (gradient U) γ h n z (ξ ω),
      obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω))) :=
    (hΨz_m.comp hξ_m).prodMk (hΨzTilde_m.comp htilde_m)
  have hcoup : IsCoupling
      (P.map fun ω ↦ (obaboMultiStep (gradient U) γ h n z (ξ ω),
        obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)))
      (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) :=
    ⟨by change (P.map _).map Prod.fst = _; rw [Measure.map_map measurable_fst hpair_m]
        exact hlaw_z.map_eq,
     by change (P.map _).map Prod.snd = _; rw [Measure.map_map measurable_snd hpair_m]
        exact hlaw_zTilde.map_eq⟩
  have : IsProbabilityMeasure (obaboLaw (gradient U) γ h n z) :=
    isProbabilityMeasure_obaboLaw hgrad γ h n z
  have : IsProbabilityMeasure (obaboLaw (gradient U) γ h n zTilde) :=
    isProbabilityMeasure_obaboLaw hgrad γ h n zTilde
  exact ⟨hξ, htilde_law, hcoup,
    dTV_eq_prob_rejectionCoupledNoise_ne hn hU hγ hh z zTilde y hy0 hξ_m hu_m hη_m hv_m
      hξ hu hη hv hη_indep hv_indep hξu hηv hindep,
    dTV_eq_prob_obaboMultiStep_ne hn hU hγ hh z zTilde y hy0 hyn hξ_m hu_m hη_m hv_m
      hξ hu hξu hindep,
    dTV_le_measureReal_ne_of_hasLaw hlaw_z hlaw_zTilde⟩

/-- Proposition 3.21 specialized to the optimized OBABO trajectory
`optimizedTrajectory d γ h n (zTilde - z)`. -/
theorem proposition_optimizedRejectionCoupling {d n : ℕ} (hn : 0 < n)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d)
    {ξ : Ω → NoiseSpace d n} {u : Ω → ℝ}
    {η : ℕ → Ω → NoiseSpace d n} {v : ℕ → Ω → ℝ}
    (hξ_m : Measurable ξ) (hu_m : Measurable u)
    (hη_m : ∀ j, Measurable (η j)) (hv_m : ∀ j, Measurable (v j))
    (hξ : HasLaw ξ (stdGaussian (NoiseSpace d n)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P)
    (hη : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P)
    (hv : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P)
    (hη_indep : iIndepFun η P) (hv_indep : iIndepFun v P)
    (hξu : IndepFun ξ u P)
    (hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P)
    (hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P) :
    let y := optimizedTrajectory d γ h n (zTilde - z)
    let φ := stdGaussianNoiseDensity d n
    let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
    HasLaw tildeXi (stdGaussian (NoiseSpace d n)) P ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | tildeXi ω ≠ Φ (ξ ω)} ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} := by
  have h := proposition_rejectionCoupling_marginals_and_optimal hn hU hγ hh z zTilde
    (optimizedTrajectory d γ h n (zTilde - z))
    (optimizedTrajectory_zero d γ h n (zTilde - z))
    (optimizedTrajectory_last hγ hh hn (zTilde - z))
    hξ_m hu_m hη_m hv_m hξ hu hη hv hη_indep hv_indep hξu hηv hindep
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Proposition321

/-! ### 5. Canonical Non-Vacuous Realization -/

section CanonicalRealization

/-- Canonical sample space supporting the four jointly independent components
$(\xi, U, (\eta_j)_{j \in \mathbb{N}}, (V_j)_{j \in \mathbb{N}})$ of the non-Markovian
rejection-sampling coupling. -/
abbrev CanonicalNonMarkovianSpace (d n : ℕ) : Type :=
  (NoiseSpace d n × ℝ) × ((ℕ → NoiseSpace d n) × (ℕ → ℝ))

/-- Canonical product probability measure on `CanonicalNonMarkovianSpace d n`. -/
def canonicalNonMarkovianMeasure (d n : ℕ) : Measure (CanonicalNonMarkovianSpace d n) :=
  ((stdGaussian (NoiseSpace d n)).prod (uniformMeasure 0 1)).prod
    ((Measure.infinitePi fun _ : ℕ ↦ stdGaussian (NoiseSpace d n)).prod
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1))

theorem canonicalNonMarkovianMeasure_def (d n : ℕ) :
    canonicalNonMarkovianMeasure d n =
      ((stdGaussian (NoiseSpace d n)).prod (uniformMeasure 0 1)).prod
        ((Measure.infinitePi fun _ : ℕ ↦ stdGaussian (NoiseSpace d n)).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)) := by rfl

instance instIsProbabilityMeasureCanonicalNonMarkovianMeasure (d n : ℕ) :
    IsProbabilityMeasure (canonicalNonMarkovianMeasure d n) := by
  rw [canonicalNonMarkovianMeasure_def]; infer_instance

/-- Canonical noise projection $\xi$ on `CanonicalNonMarkovianSpace d n`. -/
def canonicalNonMarkovianXi (d n : ℕ) (ω : CanonicalNonMarkovianSpace d n) : NoiseSpace d n :=
  ω.1.1

theorem canonicalNonMarkovianXi_def (d n : ℕ) :
    canonicalNonMarkovianXi d n = fun ω ↦ ω.1.1 := by rfl

@[simp] theorem canonicalNonMarkovianXi_apply (d n : ℕ) (ω : CanonicalNonMarkovianSpace d n) :
    canonicalNonMarkovianXi d n ω = ω.1.1 := by rfl

/-- Canonical acceptance uniform threshold $U$ on `CanonicalNonMarkovianSpace d n`. -/
def canonicalNonMarkovianU (d n : ℕ) (ω : CanonicalNonMarkovianSpace d n) : ℝ := ω.1.2

theorem canonicalNonMarkovianU_def (d n : ℕ) :
    canonicalNonMarkovianU d n = fun ω ↦ ω.1.2 := by rfl

@[simp] theorem canonicalNonMarkovianU_apply (d n : ℕ) (ω : CanonicalNonMarkovianSpace d n) :
    canonicalNonMarkovianU d n ω = ω.1.2 := by rfl

/-- Canonical $j$-th rejection-trial Gaussian proposal $\eta_j$ on
`CanonicalNonMarkovianSpace d n`. -/
def canonicalNonMarkovianEta (d n : ℕ) (j : ℕ) (ω : CanonicalNonMarkovianSpace d n) :
    NoiseSpace d n := ω.2.1 j

theorem canonicalNonMarkovianEta_def (d n : ℕ) (j : ℕ) :
    canonicalNonMarkovianEta d n j = fun ω ↦ ω.2.1 j := by rfl

@[simp] theorem canonicalNonMarkovianEta_apply (d n : ℕ) (j : ℕ)
    (ω : CanonicalNonMarkovianSpace d n) :
    canonicalNonMarkovianEta d n j ω = ω.2.1 j := by rfl

/-- Canonical $j$-th rejection-trial uniform threshold $V_j$ on
`CanonicalNonMarkovianSpace d n`. -/
def canonicalNonMarkovianV (d n : ℕ) (j : ℕ) (ω : CanonicalNonMarkovianSpace d n) : ℝ := ω.2.2 j

theorem canonicalNonMarkovianV_def (d n : ℕ) (j : ℕ) :
    canonicalNonMarkovianV d n j = fun ω ↦ ω.2.2 j := by rfl

@[simp] theorem canonicalNonMarkovianV_apply (d n : ℕ) (j : ℕ)
    (ω : CanonicalNonMarkovianSpace d n) :
    canonicalNonMarkovianV d n j ω = ω.2.2 j := by rfl

private lemma indepFun_comp_fst {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure ν] {f : α → γ} {g : α → δ}
    (hfg : IndepFun f g μ) :
    IndepFun (fun p : α × β ↦ f p.1) (fun p : α × β ↦ g p.1) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [show (fun p : α × β ↦ f p.1) ⁻¹' s = (f ⁻¹' s) ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    show (fun p : α × β ↦ g p.1) ⁻¹' t = (g ⁻¹' t) ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, mul_one, mul_one]
  exact hfg.measure_inter_preimage_eq_mul s t hs ht

private lemma indepFun_comp_snd {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : β → γ} {g : β → δ}
    (hfg : IndepFun f g ν) :
    IndepFun (fun p : α × β ↦ f p.2) (fun p : α × β ↦ g p.2) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [show (fun p : α × β ↦ f p.2) ⁻¹' s = Set.univ ×ˢ (f ⁻¹' s) by ext ⟨a, b⟩; simp,
    show (fun p : α × β ↦ g p.2) ⁻¹' t = Set.univ ×ˢ (g ⁻¹' t) by ext ⟨a, b⟩; simp,
    Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, one_mul, one_mul, one_mul]
  exact hfg.measure_inter_preimage_eq_mul s t hs ht

private lemma iIndepFun_comp_measurePreserving {α β ι : Type*} {γ : ι → Type*}
    [MeasurableSpace α] [MeasurableSpace β] [∀ i, MeasurableSpace (γ i)]
    {μ : Measure α} {ν : Measure β} {f : α → β} {X : ∀ i, β → γ i}
    (hf : MeasurePreserving f μ ν) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X ν) :
    iIndepFun (fun i a ↦ X i (f a)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun a ↦ X i (f a)) ⁻¹' s i) = f ⁻¹' (⋂ i ∈ S, X i ⁻¹' s i) := by
    ext a; simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, X i ⁻¹' s i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hX i) (hs i hi)
  rw [hpre, hf.measure_preimage hmeas_inter.nullMeasurableSet,
    hind.measure_inter_preimage_eq_mul S hs]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change _ = μ (f ⁻¹' (X i ⁻¹' s i))
  rw [hf.measure_preimage ((hX i) (hs i hi)).nullMeasurableSet]

/-- Canonical non-vacuous realization of Proposition 3.21: for any $U \in C^2$, $\gamma, h > 0$,
$n > 0$, and $z, \tilde z \in \mathbb{R}^{2d}$, the rejection-sampling coupling on
`CanonicalNonMarkovianSpace d n` with the optimized trajectory yields an explicit coupling of the
$n$-step OBABO laws $\pi_n(\delta_z)$ and $\pi_n(\delta_{\tilde z})$ attaining the coalescence-map
total variation bound. -/
theorem exists_nonMarkovianOBABOCoupling {d n : ℕ} (hn : 0 < n)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (z zTilde : PhaseSpace d) :
    let P := canonicalNonMarkovianMeasure d n
    let ξ := canonicalNonMarkovianXi d n
    let y := optimizedTrajectory d γ h n (zTilde - z)
    let Φ := trajectoryCoalescenceMap (gradient U) γ h n z zTilde y
    ∃ tildeXi : CanonicalNonMarkovianSpace d n → NoiseSpace d n,
      Measurable tildeXi ∧
      HasLaw ξ (stdGaussian (NoiseSpace d n)) P ∧
      HasLaw tildeXi (stdGaussian (NoiseSpace d n)) P ∧
      IsCoupling
        (P.map fun ω ↦ (obaboMultiStep (gradient U) γ h n z (ξ ω),
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)))
        (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | tildeXi ω ≠ Φ (ξ ω)} ∧
      dTV (stdGaussian (NoiseSpace d n)) ((stdGaussian (NoiseSpace d n)).map Φ) =
        P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} ∧
      dTV (obaboLaw (gradient U) γ h n z) (obaboLaw (gradient U) γ h n zTilde) ≤
        P.real {ω | obaboMultiStep (gradient U) γ h n z (ξ ω) ≠
          obaboMultiStep (gradient U) γ h n zTilde (tildeXi ω)} := by
  intro P ξ y Φ
  let u := canonicalNonMarkovianU d n
  let η := canonicalNonMarkovianEta d n
  let v := canonicalNonMarkovianV d n
  let φ := stdGaussianNoiseDensity d n
  let ψ := coalescencePushforwardDensity (gradient U) γ h n z zTilde y
  let tildeXi := rejectionCoupledNoise φ ψ Φ ξ u η v
  have hξ_m : Measurable ξ := measurable_fst.comp measurable_fst
  have hu_m : Measurable u := measurable_snd.comp measurable_fst
  have hη_m : ∀ j, Measurable (η j) := fun j ↦
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hv_m : ∀ j, Measurable (v j) := fun j ↦
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hP_def : P = ((stdGaussian (NoiseSpace d n)).prod (uniformMeasure 0 1)).prod
      ((Measure.infinitePi fun _ : ℕ ↦ stdGaussian (NoiseSpace d n)).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)) :=
    canonicalNonMarkovianMeasure_def d n
  have hmp_fst : MeasurePreserving Prod.fst P
      ((stdGaussian (NoiseSpace d n)).prod (uniformMeasure 0 1)) :=
    hP_def ▸ measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P
      ((Measure.infinitePi fun _ : ℕ ↦ stdGaussian (NoiseSpace d n)).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)) :=
    hP_def ▸ measurePreserving_snd
  have hmp_eta : MeasurePreserving (fun ω : CanonicalNonMarkovianSpace d n ↦ ω.2.1) P
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (NoiseSpace d n)) :=
    measurePreserving_fst.comp hmp_snd
  have hmp_v : MeasurePreserving (fun ω : CanonicalNonMarkovianSpace d n ↦ ω.2.2) P
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) :=
    measurePreserving_snd.comp hmp_snd
  have hξ_law : HasLaw ξ (stdGaussian (NoiseSpace d n)) P :=
    ⟨hξ_m.aemeasurable, (measurePreserving_fst.comp hmp_fst).map_eq⟩
  have hu_law : HasLaw u (uniformMeasure 0 1) P :=
    ⟨hu_m.aemeasurable, (measurePreserving_snd.comp hmp_fst).map_eq⟩
  have hη_law : ∀ j, HasLaw (η j) (stdGaussian (NoiseSpace d n)) P := fun j ↦
    ⟨(hη_m j).aemeasurable, by
      have hm_eta : Measurable (fun ω : CanonicalNonMarkovianSpace d n ↦ ω.2.1) :=
        measurable_fst.comp measurable_snd
      change P.map ((fun f : ℕ → NoiseSpace d n ↦ f j) ∘ fun ω ↦ ω.2.1) = _
      rw [← Measure.map_map (measurable_pi_apply j) hm_eta, hmp_eta.map_eq,
        Measure.infinitePi_map_eval]⟩
  have hv_law : ∀ j, HasLaw (v j) (uniformMeasure 0 1) P := fun j ↦
    ⟨(hv_m j).aemeasurable, by
      have hm_v : Measurable (fun ω : CanonicalNonMarkovianSpace d n ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      change P.map ((fun f : ℕ → ℝ ↦ f j) ∘ fun ω ↦ ω.2.2) = _
      rw [← Measure.map_map (measurable_pi_apply j) hm_v, hmp_v.map_eq,
        Measure.infinitePi_map_eval]⟩
  have hη_indep : iIndepFun η P :=
    iIndepFun_comp_measurePreserving (X := fun j (f : ℕ → NoiseSpace d n) ↦ f j)
      hmp_eta (fun j ↦ measurable_pi_apply j) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hv_indep : iIndepFun v P :=
    iIndepFun_comp_measurePreserving (X := fun j (f : ℕ → ℝ) ↦ f j)
      hmp_v (fun j ↦ measurable_pi_apply j) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hξu : IndepFun ξ u P :=
    hP_def ▸ indepFun_comp_fst (indepFun_prod measurable_id measurable_id)
  have hηv : IndepFun (fun ω j ↦ η j ω) (fun ω j ↦ v j ω) P :=
    hP_def ▸ indepFun_comp_snd (indepFun_prod measurable_id measurable_id)
  have hindep : IndepFun (fun ω ↦ (ξ ω, u ω))
      (fun ω ↦ (fun j ↦ η j ω, fun j ↦ v j ω)) P :=
    hP_def ▸ indepFun_prod measurable_id measurable_id
  have hy0 : y 0 = zTilde - z := optimizedTrajectory_zero d γ h n (zTilde - z)
  have hΦ_m := (trajectoryCoalescenceMap_diffeo hU hγ hh n z zTilde y hy0).1.continuous.measurable
  have htilde_m := measurable_rejectionCoupledNoise (measurable_stdGaussianNoiseDensity d n)
    (continuous_coalescencePushforwardDensity hU hγ hh n z zTilde y hy0).measurable
    hΦ_m hξ_m hu_m hη_m hv_m
  exact ⟨tildeXi, htilde_m, proposition_rejectionCoupling_marginals_and_optimal hn hU hγ hh z zTilde
    y hy0 (optimizedTrajectory_last hγ hh hn (zTilde - z))
    hξ_m hu_m hη_m hv_m hξ_law hu_law hη_law hv_law hη_indep hv_indep hξu hηv hindep⟩

end CanonicalRealization

end Papers.arxiv_2605_31088
