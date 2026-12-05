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

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2605_31088.KineticLangevinSDE.PathLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.QProcess
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.MarkovianSuboptimalityContinuous
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Discrete-Time Markovian Couplings, Suboptimality, and Main Impossibility Theorems

Discrete-time co-adapted Markovian couplings (`IsDiscreteMarkovianCoupling`) and the
now-equals-forever property (`DiscreteNowEqualsForever`) for the exact discretization of the
quadratic kinetic Langevin diffusion, non-vacuity witnesses, multi-step transition-kernel
composition, Lemmas 4.9 and 4.10 in both the $\alpha = 0$ and $\alpha > 0$ overdamped regimes,
Theorem 4.5 (including the $1/h$ ratio degradation in `EReal`), the $z = \tilde{z}$
counterexample, and Theorem 1.2. Continuous-time results (Definition 4.1, Lemma 4.8, Theorem 4.3)
are re-exported via `MarkovianSuboptimalityContinuous`. All results use standard Lean axioms.

## Main declarations

* `IsDiscreteMarkovianCoupling`, `DiscreteNowEqualsForever`, `isDiscreteMarkovianCoupling_indep`,
  `isDiscreteMarkovianCoupling_sync`, `discreteNowEqualsForever_sync` (Definition 4.4).
* `kineticLangevinStepKernel_pow`, `exists_multiStep_coupling_kernel`: semigroup and multi-step
  composition of co-adapted coupling kernels.
* `discrete_markovian_coupling_lower_bound_nonzero_q_zero`,
  `discrete_markovian_coupling_lower_bound_nonzero_q_pos` (Lemma 4.9).
* `discrete_markovian_coupling_lower_bound_zero_q`,
  `discrete_markovian_coupling_lower_bound_zero_q_free` (Lemma 4.10).
* `theorem_4_5_upper_bound`, `theorem_4_5_lower_bound`, `theorem_4_5_eventually_ratio`,
  `theorem_4_5_liminf`, `counterexample_theorem_4_5_same_initial` (Theorem 4.5), `theorem_1_2`.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`):
  Theorem 1.2 (`\label{thm: discrete Markovian couplings have the wrong asymptotic behavior
  intro}`), Definition 4.4 (`\label{def: discrete Markovian coupling}`), Theorem 4.5
  (`\label{thm: discrete Markovian couplings have the wrong asymptotic behavior}`), Lemma 4.9
  (`\label{lemma: discrete Markovian coupling asymptotic behavior nonzero Q}`), Lemma 4.10
  (`\label{lem: hitting prob when in eigenspace on grid}`).

## Formalization notes

Theorem 4.5 omits $z \ne \tilde{z}$ in its second sentence;
`counterexample_theorem_4_5_same_initial` shows the lower bound fails for $z = \tilde{z}$ under
the diagonal-sticky Markovian coupling.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Finset Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology MatrixOrder

namespace Papers.arxiv_2605_31088

private lemma kernel_comp_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (x : X) : κ ∘ₘ Measure.dirac x = κ x :=
  Measure.ext fun _ hs ↦ by
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' _ (κ.measurable_coe hs)]

private lemma isMarkovKernel_pow {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] : ∀ n : ℕ, IsMarkovKernel (κ ^ n)
  | 0 => show IsMarkovKernel (Kernel.id (α := X)) from inferInstance
  | n + 1 => by
      have := isMarkovKernel_pow κ n
      exact show IsMarkovKernel ((κ ^ n) ∘ₖ κ) from inferInstance

section Definition44

/-- Definition 4.4 (first part): discrete-time co-adapted Markovian coupling of
$(Z_k^h, \tilde{Z}_k^h)_{k \in \mathbb{N}}$. -/
def IsDiscreteMarkovianCoupling (d : ℕ) (α γ h : ℝ) (z zTilde : PhaseSpace d)
    (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ.map (fun ω k ↦ (ω k).1) =
      markovChainLaw (Measure.dirac z) (kineticLangevinStepKernel d α γ h) ∧
    μ.map (fun ω k ↦ (ω k).2) =
      markovChainLaw (Measure.dirac zTilde) (kineticLangevinStepKernel d α γ h) ∧
    ∀ k : ℕ, ∃ (κ : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)),
      IsMarkovKernel κ ∧
      (∀ p, IsCoupling (κ p) (kineticLangevinStepKernel d α γ h p.1)
        (kineticLangevinStepKernel d α γ h p.2)) ∧
      μ.map (fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) =
        (μ.map (fun ω (i : Fin (k + 1)) ↦ ω i.1)) ⊗ₘ
          κ.comap (fun w : Fin (k + 1) → PhaseSpace d × PhaseSpace d ↦ w (Fin.last k))
            (measurable_pi_apply (Fin.last k))

theorem isDiscreteMarkovianCoupling_def (d : ℕ) (α γ h : ℝ) (z zTilde : PhaseSpace d)
    (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)) :
    IsDiscreteMarkovianCoupling d α γ h z zTilde μ ↔
      IsProbabilityMeasure μ ∧
      μ.map (fun ω k ↦ (ω k).1) =
        markovChainLaw (Measure.dirac z) (kineticLangevinStepKernel d α γ h) ∧
      μ.map (fun ω k ↦ (ω k).2) =
        markovChainLaw (Measure.dirac zTilde) (kineticLangevinStepKernel d α γ h) ∧
      ∀ k : ℕ, ∃ (κ : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)),
        IsMarkovKernel κ ∧
        (∀ p, IsCoupling (κ p) (kineticLangevinStepKernel d α γ h p.1)
          (kineticLangevinStepKernel d α γ h p.2)) ∧
        μ.map (fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) =
          (μ.map (fun ω (i : Fin (k + 1)) ↦ ω i.1)) ⊗ₘ
            κ.comap (fun w : Fin (k + 1) → PhaseSpace d × PhaseSpace d ↦ w (Fin.last k))
              (measurable_pi_apply (Fin.last k)) := by rfl

theorem IsDiscreteMarkovianCoupling.isProbabilityMeasure {d : ℕ} {α γ h : ℝ}
    {z zTilde : PhaseSpace d} {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d α γ h z zTilde μ) : IsProbabilityMeasure μ := hμ.1

/-- Definition 4.4 (second part): discrete-time now-equals-forever property. -/
def DiscreteNowEqualsForever {d : ℕ} (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)) : Prop :=
  ∀ k ℓ : ℕ, k ≤ ℓ → μ {ω | (ω k).1 = (ω k).2 ∧ (ω ℓ).1 ≠ (ω ℓ).2} = 0

theorem discreteNowEqualsForever_def {d : ℕ} (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)) :
    DiscreteNowEqualsForever μ ↔
      ∀ k ℓ : ℕ, k ≤ ℓ → μ {ω | (ω k).1 = (ω k).2 ∧ (ω ℓ).1 ≠ (ω ℓ).2} = 0 := by rfl

theorem DiscreteNowEqualsForever.measureReal_ne_antitone {d : ℕ}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)} [IsFiniteMeasure μ]
    (h : DiscreteNowEqualsForever μ) {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    μ.real {ω | (ω ℓ).1 ≠ (ω ℓ).2} ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := by
  have hsub : {ω : ℕ → PhaseSpace d × PhaseSpace d | (ω ℓ).1 ≠ (ω ℓ).2} ⊆
      {ω | (ω k).1 ≠ (ω k).2} ∪ {ω | (ω k).1 = (ω k).2 ∧ (ω ℓ).1 ≠ (ω ℓ).2} := fun ω hω ↦
    if hk : (ω k).1 = (ω k).2 then Or.inr ⟨hk, hω⟩ else Or.inl hk
  refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
  calc μ {ω | (ω ℓ).1 ≠ (ω ℓ).2}
      ≤ μ ({ω | (ω k).1 ≠ (ω k).2} ∪ {ω | (ω k).1 = (ω k).2 ∧ (ω ℓ).1 ≠ (ω ℓ).2}) :=
        measure_mono hsub
    _ ≤ μ {ω | (ω k).1 ≠ (ω k).2} + μ {ω | (ω k).1 = (ω k).2 ∧ (ω ℓ).1 ≠ (ω ℓ).2} :=
        measure_union_le _ _
    _ = μ {ω | (ω k).1 ≠ (ω k).2} := by rw [h k ℓ hkℓ, add_zero]

private lemma map_markovChainLaw_proj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (η : Kernel Y Y) [IsMarkovKernel η]
    (hstep : ∀ x : X, (κ x).map f = η (f x)) :
    (markovChainLaw ν κ).map (fun ω k ↦ f (ω k)) = markovChainLaw (ν.map f) η := by
  set μ := markovChainLaw ν κ
  have hproj_meas : Measurable (fun ω : ℕ → X ↦ fun k ↦ f (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ hf.comp (measurable_pi_apply k)
  refine Measure.eq_markovChainLaw (ν.map f) η ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hproj_meas]
    change μ.map (f ∘ fun ω : ℕ → X ↦ ω 0) = ν.map f
    rw [← Measure.map_map hf (measurable_pi_apply 0), markovChainLaw_map_eval_zero]
  · let f_pre : (Fin (n + 1) → X) → (Fin (n + 1) → Y) := fun w i ↦ f (w i)
    have hf_pre : Measurable f_pre :=
      measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
    have hpreX : Measurable (fun ω : ℕ → X ↦ fun i : Fin (n + 1) ↦ ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hpreY : Measurable (fun ω : ℕ → Y ↦ fun i : Fin (n + 1) ↦ ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hLHS_rew : (μ.map (fun ω k ↦ f (ω k))).map
        (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        (μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))).map (Prod.map f_pre f) := by
      rw [Measure.map_map (hpreY.prodMk (measurable_pi_apply (n + 1))) hproj_meas,
        Measure.map_map (hf_pre.prodMap hf) (hpreX.prodMk (measurable_pi_apply (n + 1)))]; rfl
    have hpre_rew : (μ.map (fun ω k ↦ f (ω k))).map (fun x (i : Fin (n + 1)) ↦ x i.1) =
        (μ.map (fun ω (i : Fin (n + 1)) ↦ ω i.1)).map f_pre := by
      rw [Measure.map_map hpreY hproj_meas, Measure.map_map hf_pre hpreX]; rfl
    rw [hLHS_rew, markovChainLaw_map_prefix_succ_eq_compProd ν κ n, hpre_rew]
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    rw [Measure.map_apply (hf_pre.prodMap hf) (hA.prod hC),
      show Prod.map f_pre f ⁻¹' (A ×ˢ C) = (f_pre ⁻¹' A) ×ˢ (f ⁻¹' C) by ext p; simp,
      Measure.compProd_apply_prod (hA.preimage hf_pre) (hC.preimage hf),
      Measure.compProd_apply_prod hA hC]
    have hcomap_X : ∀ w : Fin (n + 1) → X,
        (κ.comap (fun u : Fin (n + 1) → X ↦ u (Fin.last n)) (measurable_pi_apply (Fin.last n))) w
          (f ⁻¹' C) = η (f_pre w (Fin.last n)) C := fun w ↦ by
      rw [Kernel.comap_apply, ← Measure.map_apply hf hC, hstep (w (Fin.last n))]
    have hcomap_Y : ∀ u : Fin (n + 1) → Y,
        (η.comap (fun v : Fin (n + 1) → Y ↦ v (Fin.last n)) (measurable_pi_apply (Fin.last n))) u
          C = η (u (Fin.last n)) C := fun u ↦ by rw [Kernel.comap_apply]
    simp_rw [hcomap_X, hcomap_Y]
    have hmeas_ind : Measurable (A.indicator (fun a : Fin (n + 1) → Y ↦ η (a (Fin.last n)) C)) :=
      ((η.measurable_coe hC).comp (measurable_pi_apply (Fin.last n))).indicator hA
    rw [← lintegral_indicator (hA.preimage hf_pre), ← lintegral_indicator hA,
      lintegral_map hmeas_ind hf_pre]
    exact lintegral_congr fun w ↦ by by_cases hw : f_pre w ∈ A <;> simp [hw]

/-- Non-vacuity of Definition 4.4: any time-homogeneous Markov chain whose transition kernel
couples `kineticLangevinStepKernel d α γ h` with itself is a discrete-time Markovian coupling. -/
theorem isDiscreteMarkovianCoupling_markovChainLaw (d : ℕ) (α γ h : ℝ) (z zTilde : PhaseSpace d)
    (κ : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)) [IsMarkovKernel κ]
    (hκ : ∀ p : PhaseSpace d × PhaseSpace d,
      IsCoupling (κ p) (kineticLangevinStepKernel d α γ h p.1)
        (kineticLangevinStepKernel d α γ h p.2)) :
    IsDiscreteMarkovianCoupling d α γ h z zTilde
      (markovChainLaw (Measure.dirac (z, zTilde)) κ) := by
  refine ⟨inferInstance, ?_, ?_, fun k ↦ ⟨κ, inferInstance, hκ,
    markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac (z, zTilde)) κ k⟩⟩
  · have h1 := map_markovChainLaw_proj Prod.fst measurable_fst (Measure.dirac (z, zTilde))
      κ (kineticLangevinStepKernel d α γ h) (fun p ↦ (hκ p).fst_eq)
    rwa [Measure.map_dirac' measurable_fst (z, zTilde)] at h1
  · have h2 := map_markovChainLaw_proj Prod.snd measurable_snd (Measure.dirac (z, zTilde))
      κ (kineticLangevinStepKernel d α γ h) (fun p ↦ (hκ p).snd_eq)
    rwa [Measure.map_dirac' measurable_snd (z, zTilde)] at h2

/-- Non-vacuity of Definition 4.4: the independent product chain is a discrete-time Markovian
coupling for arbitrary initial states $z, \tilde{z}$. -/
theorem isDiscreteMarkovianCoupling_indep (d : ℕ) (α γ h : ℝ) (z zTilde : PhaseSpace d) :
    IsDiscreteMarkovianCoupling d α γ h z zTilde
      (markovChainLaw (Measure.dirac (z, zTilde)) (indepStepCouplingKernel d α γ h)) :=
  isDiscreteMarkovianCoupling_markovChainLaw d α γ h z zTilde
    (indepStepCouplingKernel d α γ h) (isCoupling_indepStepCouplingKernel d α γ h)

/-- Non-vacuity of Definition 4.4 for identical initial states $z = \tilde{z}$: the
diagonal-sticky chain is a discrete-time Markovian coupling. -/
theorem isDiscreteMarkovianCoupling_sync (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) :
    IsDiscreteMarkovianCoupling d α γ h z z
      (markovChainLaw (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h)) :=
  isDiscreteMarkovianCoupling_markovChainLaw d α γ h z z
    (syncStepCouplingKernel d α γ h) (isCoupling_syncStepCouplingKernel d α γ h)

private lemma syncStepCouplingKernel_pow_ne_zero (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) (k : ℕ) :
    ((syncStepCouplingKernel d α γ h ^ k) (z, z))
      {p : PhaseSpace d × PhaseSpace d | p.1 ≠ p.2} = 0 := by
  let S : Set (PhaseSpace d × PhaseSpace d) := {p | p.1 ≠ p.2}
  have hS_meas : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  induction k with
  | zero =>
    change (Kernel.id (z, z)) S = 0
    rw [Kernel.id_apply, Measure.dirac_apply' _ hS_meas]; simp [S]
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ n (z, z) hS_meas]
    have hae : ∀ᵐ p ∂((syncStepCouplingKernel d α γ h ^ n) (z, z)),
        syncStepCouplingKernel d α γ h p S = 0 := by
      filter_upwards [ae_iff.mpr (by simpa [S] using ih)] with p hp
      have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
      rw [hp_eq, syncStepCouplingKernel_diag, Measure.diagonalCoupling_apply _ hS_meas]; simp [S]
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Under the diagonal-sticky Markovian coupling starting from $(z, z)$, the two chains agree
almost surely at every step $k \in \mathbb{N}$. -/
theorem markovChainLaw_sync_measureReal_ne_zero (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) (k : ℕ) :
    (markovChainLaw (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h)).real
      {ω | (ω k).1 ≠ (ω k).2} = 0 := by
  let S : Set (PhaseSpace d × PhaseSpace d) := {p | p.1 ≠ p.2}
  have hS_meas : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have : IsMarkovKernel (syncStepCouplingKernel d α γ h ^ k) :=
    isMarkovKernel_pow (syncStepCouplingKernel d α γ h) k
  have heq : markovChainLaw (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h)
      {ω | (ω k).1 ≠ (ω k).2} = ((syncStepCouplingKernel d α γ h ^ k) (z, z)) S := by
    have h1 := congrArg (fun ν : Measure (PhaseSpace d × PhaseSpace d) ↦ ν S)
      (Measure.markovChainLaw_map_eval (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h) k)
    rwa [Measure.map_apply (measurable_pi_apply k) hS_meas, kernel_comp_dirac] at h1
  rw [Measure.real_def, heq, syncStepCouplingKernel_pow_ne_zero, ENNReal.toReal_zero]

/-- The diagonal-sticky Markovian coupling starting from $(z, z)$ satisfies the now-equals-forever
property. -/
theorem discreteNowEqualsForever_sync (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) :
    DiscreteNowEqualsForever
      (markovChainLaw (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h)) := by
  intro k ℓ _
  have h0 := markovChainLaw_sync_measureReal_ne_zero d α γ h z ℓ
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
  exact measure_mono_null (fun ω hω ↦ hω.2) (h0.resolve_right (measure_ne_top _ _))

end Definition44

section MultiStepAndLemma49

/-- Semigroup property of the exact discrete-time transition kernel: the $m$-fold kernel power
of `kineticLangevinStepKernel d α γ h` equals `kineticLangevinStepKernel d α γ (m * h)` for
every $h \ge 0$ and $m \in \mathbb{N}$. -/
theorem kineticLangevinStepKernel_pow (d : ℕ) (α γ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (m : ℕ) (z : PhaseSpace d) :
    ((kineticLangevinStepKernel d α γ h) ^ m) z =
      kineticLangevinStepKernel d α γ ((m : ℝ) * h) z := by
  have : IsMarkovKernel ((kineticLangevinStepKernel d α γ h) ^ m) :=
    isMarkovKernel_pow (kineticLangevinStepKernel d α γ h) m
  have hsamp := (hasLaw_sample_kineticLangevinPathLaw d α γ h z).map_eq
  have heval := congrArg (fun ν : Measure (ℕ → PhaseSpace d) ↦ ν.map (fun w ↦ w m)) hsamp
  have hmeas_samp : Measurable (fun (η : C(ℝ≥0, PhaseSpace d)) (k : ℕ) ↦ η (k • h.toNNReal)) :=
    measurable_pi_iff.mpr fun k ↦ ContinuousMap.measurable_eval (k • h.toNNReal)
  rw [Measure.map_map (measurable_pi_apply m) hmeas_samp,
    Measure.markovChainLaw_map_eval, kernel_comp_dirac] at heval
  have hlhs := (hasLaw_eval_markovChainLaw_kineticLangevin d α γ hh z m).map_eq
  rw [← heval, Function.comp_def, hlhs,
    kineticLangevinStepKernel_apply d α γ (mul_nonneg (Nat.cast_nonneg m) hh) z]

/-- Multi-step transition kernel composition for any discrete-time Markovian coupling: from any
time $k_0$ to $k_0 + m$, there exists a Markov kernel $\kappa_m$ coupling the $m$-step marginal
kernels `(kineticLangevinStepKernel d α γ h) ^ m` such that the joint law of
$(\omega_{k_0}, \omega_{k_0 + m})$ factors as $(\mu\text{-law of }\omega_{k_0}) \otimes \kappa_m$.
-/
theorem exists_multiStep_coupling_kernel {d : ℕ} {α γ h : ℝ} {z zTilde : PhaseSpace d}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d α γ h z zTilde μ) (k₀ m : ℕ) :
    ∃ (κm : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)),
      IsMarkovKernel κm ∧
      (∀ p : PhaseSpace d × PhaseSpace d,
        IsCoupling (κm p)
          (((kineticLangevinStepKernel d α γ h) ^ m) p.1)
          (((kineticLangevinStepKernel d α γ h) ^ m) p.2)) ∧
      μ.map (fun ω ↦ (ω k₀, ω (k₀ + m))) =
        (μ.map (fun ω ↦ ω k₀)) ⊗ₘ κm := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  induction m with
  | zero =>
    refine ⟨Kernel.id, inferInstance, fun p ↦ isCoupling_dirac_dirac p.1 p.2, ?_⟩
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    rw [Measure.map_apply ((measurable_pi_apply k₀).prodMk (measurable_pi_apply (k₀ + 0)))
          (hA.prod hC), Measure.compProd_apply_prod hA hC]
    simp_rw [show ∀ p : PhaseSpace d × PhaseSpace d, Kernel.id p C = C.indicator 1 p from
      fun p ↦ by rw [Kernel.id_apply, Measure.dirac_apply' _ hC]]
    rw [lintegral_indicator_one hC, Measure.restrict_apply hC,
      Measure.map_apply (measurable_pi_apply k₀) (hC.inter hA)]
    congr 1; ext ω; simp [and_comm]
  | succ n ih =>
    obtain ⟨κn, hκn_markov, hκn_coup, hκn_law⟩ := ih
    obtain ⟨κ', hκ'_markov, hκ'_coup, hκ'_step⟩ := hμ.2.2.2 (k₀ + n)
    refine ⟨κ' ∘ₖ κn, inferInstance, fun p ↦ ⟨Measure.ext fun A hA ↦ ?_,
        Measure.ext fun A hA ↦ ?_⟩, Measure.ext_prod fun {A C} hA hC ↦ ?_⟩
    · rw [Measure.fst, Measure.map_apply measurable_fst hA,
        Kernel.comp_apply' _ _ _ (hA.preimage measurable_fst),
        Kernel.pow_succ_apply_eq_lintegral _ n p.1 hA]
      simp_rw [show ∀ q : PhaseSpace d × PhaseSpace d,
          κ' q (Prod.fst ⁻¹' A) = kineticLangevinStepKernel d α γ h q.1 A from fun q ↦ by
        rw [← Measure.map_apply measurable_fst hA]
        exact congrArg (fun ν : Measure (PhaseSpace d) ↦ ν A) (hκ'_coup q).fst_eq]
      rw [← lintegral_map ((kineticLangevinStepKernel d α γ h).measurable_coe hA) measurable_fst]
      change ∫⁻ a, kineticLangevinStepKernel d α γ h a A ∂(κn p).fst = _
      rw [(hκn_coup p).fst_eq]
    · rw [Measure.snd, Measure.map_apply measurable_snd hA,
        Kernel.comp_apply' _ _ _ (hA.preimage measurable_snd),
        Kernel.pow_succ_apply_eq_lintegral _ n p.2 hA]
      simp_rw [show ∀ q : PhaseSpace d × PhaseSpace d,
          κ' q (Prod.snd ⁻¹' A) = kineticLangevinStepKernel d α γ h q.2 A from fun q ↦ by
        rw [← Measure.map_apply measurable_snd hA]
        exact congrArg (fun ν : Measure (PhaseSpace d) ↦ ν A) (hκ'_coup q).snd_eq]
      rw [← lintegral_map ((kineticLangevinStepKernel d α γ h).measurable_coe hA) measurable_snd]
      change ∫⁻ a, kineticLangevinStepKernel d α γ h a A ∂(κn p).snd = _
      rw [(hκn_coup p).snd_eq]
    · have hidx0 : k₀ < k₀ + n + 1 := by omega
      let sel : (Fin (k₀ + n + 1) → PhaseSpace d × PhaseSpace d) →
          PhaseSpace d × PhaseSpace d := fun w ↦ w ⟨k₀, hidx0⟩
      have hsel_meas : Measurable sel := measurable_pi_apply (⟨k₀, hidx0⟩ : Fin (k₀ + n + 1))
      have hpre_meas : Measurable (fun ω : ℕ → PhaseSpace d × PhaseSpace d ↦
          fun i : Fin (k₀ + n + 1) ↦ ω i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      have hmap_pair : (μ.map (fun ω ↦ (ω k₀, ω (k₀ + (n + 1))))) (A ×ˢ C) =
          (μ.map (fun ω ↦ ((fun i : Fin (k₀ + n + 1) ↦ ω i.1), ω (k₀ + n + 1))))
            ((sel ⁻¹' A) ×ˢ C) := by
        rw [Measure.map_apply
              ((measurable_pi_apply k₀).prodMk (measurable_pi_apply (k₀ + (n + 1))))
              (hA.prod hC),
          Measure.map_apply (hpre_meas.prodMk (measurable_pi_apply (k₀ + n + 1)))
              ((hA.preimage hsel_meas).prod hC)]
        rfl
      rw [hmap_pair, hκ'_step, Measure.compProd_apply_prod (hA.preimage hsel_meas) hC,
        Measure.compProd_apply_prod hA hC]
      simp_rw [show ∀ w : Fin (k₀ + n + 1) → PhaseSpace d × PhaseSpace d,
          (κ'.comap (fun u : Fin (k₀ + n + 1) → PhaseSpace d × PhaseSpace d ↦
            u (Fin.last (k₀ + n))) (measurable_pi_apply (Fin.last (k₀ + n)))) w C =
          κ' (w (Fin.last (k₀ + n))) C from fun w ↦ by rw [Kernel.comap_apply]]
      have hmeas_ind : Measurable (fun w : Fin (k₀ + n + 1) → PhaseSpace d × PhaseSpace d ↦
          (sel ⁻¹' A).indicator (fun u ↦ κ' (u (Fin.last (k₀ + n))) C) w) :=
        ((κ'.measurable_coe hC).comp
          (measurable_pi_apply (Fin.last (k₀ + n)))).indicator (hA.preimage hsel_meas)
      rw [← lintegral_indicator (hA.preimage hsel_meas), lintegral_map hmeas_ind hpre_meas]
      have hrew_ω : (fun ω : ℕ → PhaseSpace d × PhaseSpace d ↦
          (sel ⁻¹' A).indicator (fun w ↦ κ' (w (Fin.last (k₀ + n))) C)
            (fun i : Fin (k₀ + n + 1) ↦ ω i.1)) =
          fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω k₀) * κ' (ω (k₀ + n)) C := by
        ext ω; by_cases hmem : ω k₀ ∈ A
        · have hmem' : (fun i : Fin (k₀ + n + 1) ↦ ω i.1) ∈ sel ⁻¹' A := hmem; simp [hmem, hmem']
        · have hmem' : (fun i : Fin (k₀ + n + 1) ↦ ω i.1) ∉ sel ⁻¹' A := hmem; simp [hmem, hmem']
      rw [hrew_ω]
      have hpair_meas : Measurable (fun p : (PhaseSpace d × PhaseSpace d) ×
          (PhaseSpace d × PhaseSpace d) ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * κ' p.2 C) :=
        ((measurable_const.indicator hA).comp measurable_fst).mul
          ((κ'.measurable_coe hC).comp measurable_snd)
      have hmap_int := lintegral_map (μ := μ) hpair_meas
        ((measurable_pi_apply k₀).prodMk (measurable_pi_apply (k₀ + n)))
      rw [show (∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω k₀) * κ' (ω (k₀ + n)) C ∂μ) =
            ∫⁻ p, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * κ' p.2 C
              ∂μ.map (fun ω ↦ (ω k₀, ω (k₀ + n))) from hmap_int.symm,
        hκn_law, Measure.lintegral_compProd hpair_meas]
      simp_rw [show ∀ p₀ : PhaseSpace d × PhaseSpace d,
          ∫⁻ p₁, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p₀ * κ' p₁ C ∂κn p₀ =
          A.indicator (fun p ↦ (κ' ∘ₖ κn) p C) p₀ from fun p₀ ↦ by
        rw [lintegral_const_mul _ (κ'.measurable_coe hC)]
        by_cases hmem : p₀ ∈ A <;> simp [hmem, Kernel.comp_apply' _ _ _ hC]]
      rw [lintegral_indicator hA]

private lemma integral_min_norm_qProj_pos_disc {d : ℕ} {α γ : ℝ}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)} [IsProbabilityMeasure μ] (k₀ : ℕ)
    (hpos : 0 < μ.real {ω |
      (qProjMatrix d α γ).toEuclideanLin (ω k₀).1 ≠
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).2}) :
    0 < ∫ ω, min ‖(qProjMatrix d α γ).toEuclideanLin (ω k₀).2 -
      (qProjMatrix d α γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ := by
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  let Y : (ℕ → PhaseSpace d × PhaseSpace d) → ℝ :=
    fun ω ↦ min ‖qProj (ω k₀).2 - qProj (ω k₀).1‖ 1
  have hY_meas : Measurable Y :=
    (((hq_meas.comp (measurable_snd.comp (measurable_pi_apply k₀))).sub
      (hq_meas.comp (measurable_fst.comp (measurable_pi_apply k₀)))).norm).min measurable_const
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_min (norm_nonneg _) zero_le_one
  have hY_int : Integrable Y μ :=
    Integrable.mono' (integrable_const 1) hY_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn ω)]; exact min_le_right _ _)
  refine lt_of_le_of_ne (integral_nonneg hY_nn) fun h0 ↦ ?_
  have hsub : {ω : ℕ → PhaseSpace d × PhaseSpace d | qProj (ω k₀).1 ≠ qProj (ω k₀).2} ⊆
      {ω | Y ω ≠ 0} := fun ω hω ↦
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hω))) zero_lt_one).ne'
  have hnull : μ {ω | qProj (ω k₀).1 ≠ qProj (ω k₀).2} = 0 :=
    measure_mono_null hsub (ae_iff.mp ((integral_eq_zero_iff_of_nonneg hY_nn hY_int).mp h0.symm))
  rw [Measure.real_def, hnull, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

private lemma disc_qProj_lower_bound_of_const {d : ℕ} {α γ h : ℝ} {z zTilde : PhaseSpace d}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d α γ h z zTilde μ) (k₀ m : ℕ) (a : ℝ)
    {κm : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)} [IsMarkovKernel κm]
    (hκm_law : μ.map (fun ω ↦ (ω k₀, ω (k₀ + m))) = (μ.map (fun ω ↦ ω k₀)) ⊗ₘ κm)
    (hpt : ∀ ω : ℕ → PhaseSpace d × PhaseSpace d,
      a * min ‖(qProjMatrix d α γ).toEuclideanLin (ω k₀).2 -
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).1‖ 1 ≤
      (κm (ω k₀)).real {q | (qProjMatrix d α γ).toEuclideanLin q.1 ≠
        (qProjMatrix d α γ).toEuclideanLin q.2}) :
    a * ∫ ω, min ‖(qProjMatrix d α γ).toEuclideanLin (ω k₀).2 -
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ ≤
      μ.real {ω | (ω (k₀ + m)).1 ≠ (ω (k₀ + m)).2} := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  let S : Set (PhaseSpace d × PhaseSpace d) := {q | qProj q.1 ≠ qProj q.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_eq_fun (hq_meas.comp measurable_fst) (hq_meas.comp measurable_snd)).compl
  have hY_meas : Measurable (fun ω : ℕ → PhaseSpace d × PhaseSpace d ↦
      min ‖qProj (ω k₀).2 - qProj (ω k₀).1‖ 1) :=
    (((hq_meas.comp (measurable_snd.comp (measurable_pi_apply k₀))).sub
      (hq_meas.comp (measurable_fst.comp (measurable_pi_apply k₀)))).norm).min measurable_const
  have hY_int : Integrable (fun ω ↦ min ‖qProj (ω k₀).2 - qProj (ω k₀).1‖ 1) μ :=
    Integrable.mono' (integrable_const 1) hY_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
        exact min_le_right _ _)
  have hfn_int : Integrable (fun ω ↦ (κm (ω k₀)).real S) μ :=
    Integrable.mono' (integrable_const 1)
      (((κm.measurable_coe hS_meas).ennreal_toReal).comp
        (measurable_pi_apply k₀)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have hmeas_eq : μ.real {ω | qProj (ω (k₀ + m)).1 ≠ qProj (ω (k₀ + m)).2} =
      ∫ ω, (κm (ω k₀)).real S ∂μ := by
    have h1 : μ {ω | qProj (ω (k₀ + m)).1 ≠ qProj (ω (k₀ + m)).2} =
        ∫⁻ ω, κm (ω k₀) S ∂μ := by
      have hpre : μ {ω | qProj (ω (k₀ + m)).1 ≠ qProj (ω (k₀ + m)).2} =
          (μ.map (fun ω ↦ (ω k₀, ω (k₀ + m)))) (Set.univ ×ˢ S) := by
        rw [Measure.map_apply
          ((measurable_pi_apply k₀).prodMk (measurable_pi_apply (k₀ + m)))
          (MeasurableSet.univ.prod hS_meas)]
        congr 1; ext ω; simp [S]
      rw [hpre, hκm_law, Measure.compProd_apply_prod MeasurableSet.univ hS_meas,
        Measure.restrict_univ, lintegral_map (κm.measurable_coe hS_meas) (measurable_pi_apply k₀)]
    have hofReal : ENNReal.ofReal (∫ ω, (κm (ω k₀)).real S ∂μ) = ∫⁻ ω, κm (ω k₀) S ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hfn_int (.of_forall fun _ ↦ measureReal_nonneg)]
      exact lintegral_congr fun ω ↦ by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Measure.real_def, h1, ← hofReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hint_mono := integral_mono (hY_int.const_mul a) hfn_int hpt
  rw [integral_const_mul, ← hmeas_eq] at hint_mono
  exact hint_mono.trans (ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono fun ω hω heq ↦ hω (congrArg qProj heq)))

/-- Lemma 4.9 ($\alpha = 0$, free-particle regime): if there exists $k_0 \in \mathbb{N}$ with
$\mu_h(Q_{k_0}^h \ne \tilde{Q}_{k_0}^h) > 0$, then there exist $k_{\mu_h} \in \mathbb{N}$ and
$c_{\mu_h} > 0$ such that $\mu_h(Z_k^h \ne \tilde{Z}_k^h) \ge c_{\mu_h} / \sqrt{hk + 1}$ for all
$k \ge k_{\mu_h}$ (and for all $k \in \mathbb{N}$ if $\mu_h$ satisfies the now-equals-forever
property). -/
theorem discrete_markovian_coupling_lower_bound_nonzero_q_zero {d : ℕ} {γ h : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) {z zTilde : PhaseSpace d}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d 0 γ h z zTilde μ)
    (hQ_pos : ∃ k₀ : ℕ, 0 < μ.real {ω |
      (qProjMatrix d 0 γ).toEuclideanLin (ω k₀).1 ≠
        (qProjMatrix d 0 γ).toEuclideanLin (ω k₀).2}) :
    (∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
      cμ / √(h * k + 1) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2}) ∧
    (DiscreteNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ,
      cμ / √(h * k + 1) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2}) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hbase : ∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
      cμ / √(h * k + 1) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := by
    obtain ⟨k₀, hk₀_pos⟩ := hQ_pos
    have hY_pos := integral_min_norm_qProj_pos_disc k₀ hk₀_pos
    let m₀ : ℕ := Nat.ceil (γ / (8 * h)) + 1
    set cμ : ℝ := √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹)) *
      ∫ ω, min ‖(qProjMatrix d 0 γ).toEuclideanLin (ω k₀).2 -
        (qProjMatrix d 0 γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ
    have hcμ_pos : 0 < cμ := by positivity
    refine ⟨k₀ + m₀, cμ, hcμ_pos, fun k hk ↦ ?_⟩
    let m : ℕ := k - k₀
    have hk_eq : k₀ + m = k := Nat.add_sub_of_le ((Nat.le_add_right k₀ m₀).trans hk)
    have hm_pos : 0 < m := by omega
    obtain ⟨κm, _, hκm_coup, hκm_law⟩ := exists_multiStep_coupling_kernel hμ k₀ m
    have hr_pos : 0 < (m : ℝ) * h := mul_pos (Nat.cast_pos.mpr hm_pos) hh
    have hlarge : 1 ≤ 2 * √(2 * γ⁻¹ * ((m : ℝ) * h)) := by
      have hm_real : γ / (8 * h) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (γ / (8 * h)) ≤ m))
      have hge : γ / 8 ≤ (m : ℝ) * h := by
        have := (div_le_iff₀ (show 0 < 8 * h by positivity)).mp hm_real; linarith
      have h1 : 1 / 4 ≤ 2 * γ⁻¹ * ((m : ℝ) * h) := by
        calc (1 / 4 : ℝ) = 2 * γ⁻¹ * (γ / 8) := by field_simp [hγ.ne']; ring
          _ ≤ 2 * γ⁻¹ * ((m : ℝ) * h) := mul_le_mul_of_nonneg_left hge (by positivity)
      have h2 : (1 / 2 : ℝ) ≤ √(2 * γ⁻¹ * ((m : ℝ) * h)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      linarith
    have hbound_k := disc_qProj_lower_bound_of_const hμ k₀ m
      (√(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * ((m : ℝ) * h)))) hκm_law fun ω ↦ by
        have hcp := hκm_coup (ω k₀)
        rw [kineticLangevinStepKernel_pow d 0 γ hh.le m (ω k₀).1,
          kineticLangevinStepKernel_pow d 0 γ hh.le m (ω k₀).2] at hcp
        exact dTV_qProj_stepKernel_lower_bound_zero (p := ω k₀) hγ hr_pos hlarge hcp
    rw [hk_eq] at hbound_k
    have hmh_le : (m : ℝ) * h ≤ h * (k : ℝ) + 1 := by
      have hmk_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
      nlinarith
    calc cμ / √(h * (k : ℝ) + 1)
        ≤ cμ / √((m : ℝ) * h) :=
          div_le_div_of_nonneg_left hcμ_pos.le (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_le_sqrt hmh_le)
      _ = √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * ((m : ℝ) * h))) *
            ∫ ω, min ‖(qProjMatrix d 0 γ).toEuclideanLin (ω k₀).2 -
              (qProjMatrix d 0 γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * γ⁻¹)]; simp only [cμ]; ring
      _ ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := hbound_k
  refine ⟨hbase, fun hnef ↦ ?_⟩
  obtain ⟨kμ, cμ, hcμ_pos, hbound⟩ := hbase
  have hden_ge1 : ∀ j : ℕ, 1 ≤ √(h * (j : ℝ) + 1) := fun j ↦ by
    rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  set cμ' : ℝ := cμ / √(h * (kμ : ℝ) + 1)
  have hcμ'_pos : 0 < cμ' := div_pos hcμ_pos (lt_of_lt_of_le zero_lt_one (hden_ge1 kμ))
  refine ⟨cμ', hcμ'_pos, fun k ↦ ?_⟩
  rcases le_or_gt kμ k with hle | hlt
  · exact (div_le_div_of_nonneg_right (div_le_self hcμ_pos.le (hden_ge1 kμ))
      (Real.sqrt_nonneg _)).trans (hbound k hle)
  · exact (div_le_self hcμ'_pos.le (hden_ge1 k)).trans
      ((hbound kμ le_rfl).trans (hnef.measureReal_ne_antitone hlt.le))

/-- Lemma 4.9 ($\alpha > 0$, positive-stiffness regime): if there exists $k_0 \in \mathbb{N}$ with
$\mu_h(Q_{k_0}^h \ne \tilde{Q}_{k_0}^h) > 0$, then there exist $k_{\mu_h} \in \mathbb{N}$ and
$c_{\mu_h} > 0$ such that $\mu_h(Z_k^h \ne \tilde{Z}_k^h) \ge c_{\mu_h} e^{\lambda_+ h k}$ for
all $k \ge k_{\mu_h}$ (and for all $k \in \mathbb{N}$ if $\mu_h$ satisfies the now-equals-forever
property). -/
theorem discrete_markovian_coupling_lower_bound_nonzero_q_pos {d : ℕ} {α γ h : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hdisc : 4 * α < γ ^ 2) (hh : 0 < h)
    {z zTilde : PhaseSpace d}
    {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d α γ h z zTilde μ)
    (hQ_pos : ∃ k₀ : ℕ, 0 < μ.real {ω |
      (qProjMatrix d α γ).toEuclideanLin (ω k₀).1 ≠
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).2}) :
    (∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
      cμ * Real.exp (lambdaPlus α γ * (h * k)) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2}) ∧
    (DiscreteNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ,
      cμ * Real.exp (lambdaPlus α γ * (h * k)) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2}) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hbase : ∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
      cμ * Real.exp (lambdaPlus α γ * (h * k)) ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := by
    obtain ⟨k₀, hk₀_pos⟩ := hQ_pos
    set κQ := √(-α * lambdaMinus α γ / γ)
    have hμ1_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
    have hμ2_neg : lambdaPlus α γ < 0 := lambdaPlus_neg_of_pos hγ hα
    have hκQ_pos : 0 < κQ := Real.sqrt_pos.mpr
      (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hμ1_neg) hγ)
    have hY_pos := integral_min_norm_qProj_pos_disc k₀ hk₀_pos
    let Δt : ℝ := Real.log (1 + κQ ^ 2 / 4) / (-2 * lambdaPlus α γ) + 1
    let m₀ : ℕ := Nat.ceil (Δt / h) + 1
    set cμ : ℝ := √(2 / (π * Real.exp 1)) * (κQ / 2) *
      ∫ ω, min ‖(qProjMatrix d α γ).toEuclideanLin (ω k₀).2 -
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ
    have hcμ_pos : 0 < cμ := by positivity
    refine ⟨k₀ + m₀, cμ, hcμ_pos, fun k hk ↦ ?_⟩
    let m : ℕ := k - k₀
    have hk_eq : k₀ + m = k := Nat.add_sub_of_le ((Nat.le_add_right k₀ m₀).trans hk)
    have hm_pos : 0 < m := by omega
    obtain ⟨κm, _, hκm_coup, hκm_law⟩ := exists_multiStep_coupling_kernel hμ k₀ m
    have hr_pos : 0 < (m : ℝ) * h := mul_pos (Nat.cast_pos.mpr hm_pos) hh
    have hlarge : κQ / (2 * √(Real.exp (-2 * lambdaPlus α γ * ((m : ℝ) * h)) - 1)) ≤ 1 := by
      have hm_real : Δt / h ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Δt / h) ≤ m))
      have hmh_ge : Δt ≤ (m : ℝ) * h := (div_le_iff₀ hh).mp hm_real
      have hexp_ge : 1 + κQ ^ 2 / 4 ≤ Real.exp (-2 * lambdaPlus α γ * ((m : ℝ) * h)) := by
        rw [← Real.exp_log (by positivity : 0 < 1 + κQ ^ 2 / 4)]
        apply Real.exp_le_exp.mpr
        have h1 : Real.log (1 + κQ ^ 2 / 4) / (-2 * lambdaPlus α γ) ≤ (m : ℝ) * h := by
          dsimp only [Δt] at hmh_ge; linarith
        have h2 := (div_le_iff₀ (show 0 < -2 * lambdaPlus α γ by linarith)).mp h1
        linarith
      have hden_pos : 0 < Real.exp (-2 * lambdaPlus α γ * ((m : ℝ) * h)) - 1 := by
        nlinarith [sq_pos_of_pos hκQ_pos]
      have hsqrt_ge : κQ / 2 ≤ √(Real.exp (-2 * lambdaPlus α γ * ((m : ℝ) * h)) - 1) := by
        rw [Real.le_sqrt (by positivity) hden_pos.le]; nlinarith
      rw [div_le_one (mul_pos zero_lt_two (Real.sqrt_pos.mpr hden_pos))]; linarith
    have hbound_k := disc_qProj_lower_bound_of_const hμ k₀ m
      (√(2 / (π * Real.exp 1)) * (κQ / 2) * Real.exp (lambdaPlus α γ * ((m : ℝ) * h)))
      hκm_law fun ω ↦ by
        have hcp := hκm_coup (ω k₀)
        rw [kineticLangevinStepKernel_pow d α γ hh.le m (ω k₀).1,
          kineticLangevinStepKernel_pow d α γ hh.le m (ω k₀).2] at hcp
        dsimp only [κQ]
        exact dTV_qProj_stepKernel_lower_bound_pos (p := ω k₀) hγ hα hdisc hr_pos hlarge hcp
    rw [hk_eq] at hbound_k
    have hmh_le : (m : ℝ) * h ≤ h * (k : ℝ) := by
      have hmk_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
      nlinarith
    have hexp_mono : Real.exp (lambdaPlus α γ * (h * k)) ≤
        Real.exp (lambdaPlus α γ * ((m : ℝ) * h)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmh_le hμ2_neg.le)
    calc cμ * Real.exp (lambdaPlus α γ * (h * k))
        ≤ cμ * Real.exp (lambdaPlus α γ * ((m : ℝ) * h)) :=
          mul_le_mul_of_nonneg_left hexp_mono hcμ_pos.le
      _ = √(2 / (π * Real.exp 1)) * (κQ / 2) * Real.exp (lambdaPlus α γ * ((m : ℝ) * h)) *
            ∫ ω, min ‖(qProjMatrix d α γ).toEuclideanLin (ω k₀).2 -
              (qProjMatrix d α γ).toEuclideanLin (ω k₀).1‖ 1 ∂μ := by simp only [cμ]; ring
      _ ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := hbound_k
  refine ⟨hbase, fun hnef ↦ ?_⟩
  obtain ⟨kμ, cμ, hcμ_pos, hbound⟩ := hbase
  have hexp1 : ∀ j : ℕ, Real.exp (lambdaPlus α γ * (h * j)) ≤ 1 := fun j ↦
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (lambdaPlus_nonpos hγ.le hα.le) (by positivity))
  refine ⟨cμ * Real.exp (lambdaPlus α γ * (h * kμ)), by positivity, fun k ↦ ?_⟩
  rcases le_or_gt kμ k with hle | hlt
  · exact (mul_le_mul_of_nonneg_right (by nlinarith [hexp1 kμ]) (Real.exp_pos _).le).trans
      (hbound k hle)
  · calc cμ * Real.exp (lambdaPlus α γ * (h * kμ)) * Real.exp (lambdaPlus α γ * (h * k))
        ≤ cμ * Real.exp (lambdaPlus α γ * (h * kμ)) * 1 :=
          mul_le_mul_of_nonneg_left (hexp1 k) (by positivity)
      _ = cμ * Real.exp (lambdaPlus α γ * (h * kμ)) := mul_one _
      _ ≤ μ.real {ω | (ω kμ).1 ≠ (ω kμ).2} := hbound kμ le_rfl
      _ ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := hnef.measureReal_ne_antitone hlt.le

end MultiStepAndLemma49

section Lemma410

private lemma multivariateGaussian_prod_map_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (c : ℝ) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c • p.1 + p.2) =
      multivariateGaussian (c • m₁ + m₂) (c ^ 2 • S₁ + S₂) := by
  have hS_sum : (c ^ 2 • S₁ + S₂).PosSemidef := (hS₁.smul (sq_nonneg c)).add hS₂
  have hscale : (multivariateGaussian m₁ S₁).map (fun x ↦ c • x) =
      multivariateGaussian (c • m₁) (c ^ 2 • S₁) := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian m₁ hS₁ 0 c
  have hmeas_smul : Measurable (fun x : EuclideanSpace ℝ ι ↦ c • x) :=
    (continuous_const_smul c).measurable
  have hrew : ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c • p.1 + p.2) =
      (((multivariateGaussian m₁ S₁).map (fun x ↦ c • x)).prod (multivariateGaussian m₂ S₂)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) := by
    conv_rhs => rw [← Measure.map_id (μ := multivariateGaussian m₂ S₂)]
    rw [Measure.map_prod_map _ _ hmeas_smul measurable_id,
      Measure.map_map continuous_add.measurable (hmeas_smul.prodMap measurable_id)]
    rfl
  rw [hrew, hscale]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply,
    charFun_multivariateGaussian (hS₁.smul (sq_nonneg c)) t,
    charFun_multivariateGaussian hS₂ t,
    charFun_multivariateGaussian hS_sum t, ← Complex.exp_add]
  congr 1
  simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma map_posPart_sub_kineticLangevinStepKernel (d : ℕ) {α γ h : ℝ}
    (hγ : 0 < γ) (hdisc : 4 * α < γ ^ 2) (hh : 0 < h) (z' : PhaseSpace d) :
    (kineticLangevinStepKernel d α γ h z').map
        (fun u ↦ posPart (u - (kineticTransitionMatrix d α γ h).toEuclideanLin z')) =
      multivariateGaussian 0
        (kineticCovPosVar α γ h • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let L : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun i j ↦ match j with
      | Sum.inl k => if i = k then 1 else 0
      | Sum.inr _ => 0
  have hL_apply : ∀ u : PhaseSpace d, L.toEuclideanLin u = posPart u := fun u ↦ by
    ext i
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, posPart_apply]
  have hfun_eq : (fun u : PhaseSpace d ↦
      posPart (u - (kineticTransitionMatrix d α γ h).toEuclideanLin z')) =
      fun u ↦ L.toEuclideanLin u +
        (-posPart ((kineticTransitionMatrix d α γ h).toEuclideanLin z')) := by
    ext u i; simp [hL_apply u, sub_eq_add_neg]
  rw [kineticLangevinStepKernel_apply d α γ hh.le z', hfun_eq,
    TauCeti.Probability.map_affine_multivariateGaussian
      ((kineticTransitionMatrix d α γ h).toEuclideanLin z')
      (kineticCovMatrix_posSemidef d α γ hh.le) L _]
  congr 1
  · rw [hL_apply, add_neg_cancel]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply,
      Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact kineticCovMatrix_inl_inl d hγ.le hdisc h i j

private def yPrefix (d : ℕ) (α γ h : ℝ) (z₀ : PhaseSpace d) :
    (n : ℕ) → (Fin (n + 1) → PhaseSpace d) → EuclideanSpace ℝ (Fin d)
  | 0, _ => posPart z₀
  | n + 1, w =>
    Real.exp (lambdaMinus α γ * h) • yPrefix d α γ h z₀ n (fun i : Fin (n + 1) ↦ w i.castSucc) +
      posPart (w (Fin.last (n + 1)) -
        (kineticTransitionMatrix d α γ h).toEuclideanLin (w (Fin.last n).castSucc))

private lemma measurable_yPrefix (d : ℕ) (α γ h : ℝ) (z₀ : PhaseSpace d) :
    ∀ n : ℕ, Measurable (yPrefix d α γ h z₀ n)
  | 0 => measurable_const
  | n + 1 => by
    dsimp only [yPrefix]
    have hpre : Measurable (fun w : Fin (n + 2) → PhaseSpace d ↦
        fun i : Fin (n + 1) ↦ w i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hpos_meas : Measurable (posPart (d := d)) :=
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _))
    have hT_meas : Measurable ((kineticTransitionMatrix d α γ h).toEuclideanLin) :=
      (kineticTransitionMatrix d α γ h).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (((measurable_yPrefix d α γ h z₀ n).comp hpre).const_smul
      (Real.exp (lambdaMinus α γ * h))).add
      (hpos_meas.comp ((measurable_pi_apply (Fin.last (n + 1))).sub
        (hT_meas.comp (measurable_pi_apply (Fin.last n).castSucc))))

private def yChain (d : ℕ) (α γ h : ℝ) (z₀ : PhaseSpace d) (n : ℕ) (x : ℕ → PhaseSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  yPrefix d α γ h z₀ n (fun i : Fin (n + 1) ↦ x i.1)

private lemma measurable_yChain (d : ℕ) (α γ h : ℝ) (z₀ : PhaseSpace d) (n : ℕ) :
    Measurable (yChain d α γ h z₀ n) :=
  (measurable_yPrefix d α γ h z₀ n).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private def yVar (α γ h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.exp (2 * lambdaMinus α γ * h) * yVar α γ h n + kineticCovPosVar α γ h

private lemma yVar_nonneg {α γ h : ℝ} (hγ : 0 < γ) (hdisc : 4 * α < γ ^ 2) (hh : 0 < h) :
    ∀ n : ℕ, 0 ≤ yVar α γ h n
  | 0 => le_rfl
  | n + 1 => by
    dsimp only [yVar]
    have hv := kineticCovPosVar_pos hγ hdisc hh
    have hih := yVar_nonneg hγ hdisc hh n
    positivity

private lemma yVar_eq_geom {α γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (n : ℕ) :
    yVar α γ h n =
      ((1 - Real.exp (2 * lambdaMinus α γ * (h * n))) /
        (1 - Real.exp (2 * lambdaMinus α γ * h))) * kineticCovPosVar α γ h := by
  have hμ1 : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
  have hden_ne : 1 - Real.exp (2 * lambdaMinus α γ * h) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  induction n with
  | zero => simp [yVar]
  | succ k ih =>
    dsimp only [yVar]
    rw [ih]
    have hexp_succ : Real.exp (2 * lambdaMinus α γ * (h * ((k + 1 : ℕ) : ℝ))) =
        Real.exp (2 * lambdaMinus α γ * h) * Real.exp (2 * lambdaMinus α γ * (h * k)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_succ]; field_simp [hden_ne]; ring

private lemma hasLaw_yChain_markovChainLaw (d : ℕ) {α γ h : ℝ}
    (hγ : 0 < γ) (hdisc : 4 * α < γ ^ 2) (hh : 0 < h) (z₀ : PhaseSpace d) (n : ℕ) :
    HasLaw (yChain d α γ h z₀ n)
      (multivariateGaussian
        (Real.exp (lambdaMinus α γ * (h * n)) • posPart z₀)
        (yVar α γ h n • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (markovChainLaw (Measure.dirac z₀) (kineticLangevinStepKernel d α γ h)) := by
  set ν := markovChainLaw (Measure.dirac z₀) (kineticLangevinStepKernel d α γ h)
  induction n with
  | zero =>
    refine ⟨(measurable_yChain d α γ h z₀ 0).aemeasurable, ?_⟩
    have hconst : yChain d α γ h z₀ 0 = fun _ ↦ posPart z₀ := rfl
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero, one_smul, yVar, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
  | succ k ih =>
    refine ⟨(measurable_yChain d α γ h z₀ (k + 1)).aemeasurable, ?_⟩
    set κ := kineticLangevinStepKernel d α γ h
    set σ := kineticCovPosVar α γ h
    set γν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hpre_meas : Measurable (fun x : ℕ → PhaseSpace d ↦ fun i : Fin (k + 1) ↦ x i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let g : (Fin (k + 1) → PhaseSpace d) × PhaseSpace d →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p ↦ (yPrefix d α γ h z₀ k p.1,
        posPart (p.2 - (kineticTransitionMatrix d α γ h).toEuclideanLin (p.1 (Fin.last k))))
    have hpos_meas : Measurable (posPart (d := d)) :=
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _))
    have hT_meas : Measurable ((kineticTransitionMatrix d α γ h).toEuclideanLin) :=
      (kineticTransitionMatrix d α γ h).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hg_meas : Measurable g :=
      ((measurable_yPrefix d α γ h z₀ k).comp measurable_fst).prodMk
        (hpos_meas.comp (measurable_snd.sub
          (hT_meas.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst))))
    have hcomp_eq : yChain d α γ h z₀ (k + 1) =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (lambdaMinus α γ * h) • q.1 + q.2) ∘
        g ∘ fun x : ℕ → PhaseSpace d ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1)) := by
      ext x i; rfl
    have hlin_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (lambdaMinus α γ * h) • q.1 + q.2) :=
      ((continuous_const_smul _).comp continuous_fst).add continuous_snd |>.measurable
    rw [hcomp_eq, ← Measure.map_map hlin_meas (hg_meas.comp (hpre_meas.prodMk
          (measurable_pi_apply (k + 1)))),
      ← Measure.map_map hg_meas (hpre_meas.prodMk (measurable_pi_apply (k + 1))),
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac z₀) κ k]
    have hprod_law : ((ν.map (fun x (i : Fin (k + 1)) ↦ x i.1)) ⊗ₘ
          κ.comap (fun w : Fin (k + 1) → PhaseSpace d ↦ w (Fin.last k))
            (measurable_pi_apply (Fin.last k))).map g =
        (ν.map (yChain d α γ h z₀ k)).prod γν := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hg_meas (hA.prod hB), Measure.prod_prod,
        Measure.compProd_apply (hg_meas (hA.prod hB))]
      have hsec : ∀ w : Fin (k + 1) → PhaseSpace d,
          (κ.comap (fun u : Fin (k + 1) → PhaseSpace d ↦ u (Fin.last k))
            (measurable_pi_apply (Fin.last k))) w
            (Prod.mk w ⁻¹' (g ⁻¹' (A ×ˢ B))) =
          (yPrefix d α γ h z₀ k ⁻¹' A).indicator (fun _ ↦ γν B) w := fun w ↦ by
        rw [Kernel.comap_apply]
        by_cases hw : yPrefix d α γ h z₀ k w ∈ A
        · have hw' : w ∈ yPrefix d α γ h z₀ k ⁻¹' A := hw
          rw [Set.indicator_of_mem hw']
          have hpreB : Prod.mk w ⁻¹' (g ⁻¹' (A ×ˢ B)) =
              (fun u : PhaseSpace d ↦ posPart (u - (kineticTransitionMatrix d α γ h).toEuclideanLin
                (w (Fin.last k)))) ⁻¹' B := by ext u; simp [g, hw]
          have hfm : Measurable (fun u : PhaseSpace d ↦
              posPart (u - (kineticTransitionMatrix d α γ h).toEuclideanLin (w (Fin.last k)))) :=
            hpos_meas.comp (measurable_id.sub measurable_const)
          rw [hpreB, ← Measure.map_apply hfm hB]
          exact congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin d)) ↦ ρ B)
            (map_posPart_sub_kineticLangevinStepKernel d hγ hdisc hh (w (Fin.last k)))
        · have hw' : w ∉ yPrefix d α γ h z₀ k ⁻¹' A := hw
          rw [Set.indicator_of_notMem hw',
            show Prod.mk w ⁻¹' (g ⁻¹' (A ×ˢ B)) = ∅ by ext u; simp [g, hw], measure_empty]
      simp_rw [hsec]
      rw [lintegral_indicator_const (hA.preimage (measurable_yPrefix d α γ h z₀ k)),
        Measure.map_apply hpre_meas (hA.preimage (measurable_yPrefix d α γ h z₀ k)),
        Measure.map_apply (measurable_yChain d α γ h z₀ k) hA, mul_comm]
      rfl
    rw [hprod_law, ih.map_eq]
    have hS1_psd : (yVar α γ h k • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (yVar_nonneg hγ hdisc hh k)
    have hS2_psd : (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (kineticCovPosVar_pos hγ hdisc hh).le
    rw [multivariateGaussian_prod_map_smul_add _ _ hS1_psd hS2_psd (Real.exp (lambdaMinus α γ * h))]
    congr 1
    · rw [add_zero, smul_smul, ← Real.exp_add]; congr 2; push_cast; ring
    · rw [smul_smul, ← add_smul, ← Real.exp_nat_mul]; congr 1; dsimp only [yVar, σ]; congr 2; ring

private lemma posPart_sub_eq_yChain_sub {d : ℕ} {α γ : ℝ} (h : ℝ) (hγ : 0 < γ)
    (hdisc : 4 * α < γ ^ 2) {z zTilde : PhaseSpace d}
    (ω : ℕ → PhaseSpace d × PhaseSpace d)
    (h01 : (ω 0).1 = z) (h02 : (ω 0).2 = zTilde)
    (hQ : ∀ k : ℕ, (qProjMatrix d α γ).toEuclideanLin (ω k).1 =
      (qProjMatrix d α γ).toEuclideanLin (ω k).2) :
    ∀ n : ℕ, posPart (ω n).2 - posPart (ω n).1 =
      yChain d α γ h zTilde n (fun k ↦ (ω k).2) - yChain d α γ h z n (fun k ↦ (ω k).1)
  | 0 => by simp [yChain, yPrefix, h01, h02]
  | n + 1 => by
    have ih := posPart_sub_eq_yChain_sub h hγ hdisc ω h01 h02 hQ n
    have hqn : posPart (ω n).1 - (lambdaMinus α γ)⁻¹ • velPart (ω n).1 =
        posPart (ω n).2 - (lambdaMinus α γ)⁻¹ • velPart (ω n).2 := by
      simpa [qProjMatrix_toEuclideanLin] using hQ n
    have hT_sub : posPart ((kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).2) -
        posPart ((kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).1) =
        Real.exp (lambdaMinus α γ * h) • (posPart (ω n).2 - posPart (ω n).1) := by
      rw [posPart_kineticTransitionMatrix_toEuclideanLin d hγ hdisc h (ω n).1,
        posPart_kineticTransitionMatrix_toEuclideanLin d hγ hdisc h (ω n).2, hqn]
      simp only [smul_sub]; abel
    have hpos_sub : ∀ u v : PhaseSpace d, posPart (u - v) = posPart u - posPart v := fun u v ↦ by
      ext i; simp [posPart_apply]
    have hdiff : Real.exp (lambdaMinus α γ * h) • yChain d α γ h zTilde n (fun k ↦ (ω k).2) -
        Real.exp (lambdaMinus α γ * h) • yChain d α γ h z n (fun k ↦ (ω k).1) =
        posPart ((kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).2) -
          posPart ((kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).1) := by
      rw [← smul_sub, ← ih, hT_sub]
    change _ = (Real.exp (lambdaMinus α γ * h) • yChain d α γ h zTilde n (fun k ↦ (ω k).2) +
        posPart ((ω (n + 1)).2 - (kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).2)) -
      (Real.exp (lambdaMinus α γ * h) • yChain d α γ h z n (fun k ↦ (ω k).1) +
        posPart ((ω (n + 1)).1 - (kineticTransitionMatrix d α γ h).toEuclideanLin (ω n).1))
    rw [hpos_sub, hpos_sub,
      show ∀ a b c e : EuclideanSpace ℝ (Fin d), (a + b) - (c + e) = (a - c) + (b - e) from
        fun _ _ _ _ ↦ by abel,
      hdiff]
    abel

private lemma ae_eval_zero_of_isDiscreteMarkovianCoupling {d : ℕ} {α γ h : ℝ}
    {z zTilde : PhaseSpace d} {μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)}
    (hμ : IsDiscreteMarkovianCoupling d α γ h z zTilde μ) :
    (∀ᵐ ω ∂μ, (ω 0).1 = z) ∧ (∀ᵐ ω ∂μ, (ω 0).2 = zTilde) := by
  refine ⟨?_, ?_⟩
  · have h1 := markovChainLaw_dirac_ae_apply_zero (kineticLangevinStepKernel d α γ h) z
    rw [← hμ.2.1] at h1
    exact (ae_map_iff (measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply j)).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mp h1
  · have h2 := markovChainLaw_dirac_ae_apply_zero (kineticLangevinStepKernel d α γ h) zTilde
    rw [← hμ.2.2.1] at h2
    exact (ae_map_iff (measurable_pi_iff.mpr fun j ↦
      measurable_snd.comp (measurable_pi_apply j)).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mp h2

private lemma dTV_multivariateGaussian_scalar_eq {d : ℕ} {v : ℝ} (hv : 0 < v)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    dTV (multivariateGaussian m₁ (v • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian m₂ (v • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      2 * stdNormalCDF (‖m₂ - m₁‖ / (2 * √v)) - 1 := by
  have hsv : 0 < √v := Real.sqrt_pos.mpr hv
  let B : Matrix (Fin d) (Fin d) ℝ := √v • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hBB : B * Bᵀ = v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [B, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one,
      Real.mul_self_sqrt hv.le]
  have hdetB : IsUnit B.det := by
    dsimp only [B]; rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr hsv.ne').pow d
  have hBinv : B⁻¹ = (√v)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp only [B]; rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hsv.ne', one_smul])
  rw [dTV_multivariateGaussian_eq _ _ hBB hdetB, hBinv, map_smul, LinearMap.smul_apply, norm_smul]
  have h1_ap : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (m₂ - m₁) = m₂ - m₁ := by ext i; simp
  rw [h1_ap, Real.norm_of_nonneg (inv_nonneg.mpr hsv.le)]; congr 2; field_simp [hsv.ne']

/-- Lemma 4.10 (general overdamped regime $0 \le \alpha$, $4\alpha < \gamma^2$, $\gamma > 0$):
if $z \ne \tilde{z}$, there exists $c > 0$ independent of $h$ and $\mu_h$ such that for every
step size $h > 0$ and every discrete-time Markovian coupling $\mu_h$ keeping $Q_k^h = \tilde{Q}_k^h$
almost surely for all $k \in \mathbb{N}$,
$\mu_h(Z_k^h \ne \tilde{Z}_k^h) \ge c \min(1, h^{-1} e^{\lambda_- h k})$ for all $k \in \mathbb{N}$.
-/
theorem discrete_markovian_coupling_lower_bound_zero_q (d : ℕ) {α γ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hdisc : 4 * α < γ ^ 2)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ), 0 < h →
      ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
        IsDiscreteMarkovianCoupling d α γ h z zTilde μ →
        (∀ k : ℕ, μ {ω | (qProjMatrix d α γ).toEuclideanLin (ω k).1 ≠
          (qProjMatrix d α γ).toEuclideanLin (ω k).2} = 0) →
        ∀ k : ℕ, c * min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) ≤
          μ.real {ω | (ω k).1 ≠ (ω k).2} := by
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  by_cases hqz : qProj z = qProj zTilde
  · have hx_pos : 0 < ‖posPart zTilde - posPart z‖ :=
      norm_pos_iff.mpr (qProj_eq_imp_posPart_sub_ne_zero hγ hz hqz)
    obtain ⟨Cv, hCv_pos, hCv_bound⟩ := exists_kineticCovPosVar_div_le_sq hγ hα hdisc
    set κ₀ : ℝ := ‖posPart zTilde - posPart z‖ / (2 * √Cv)
    have hκ₀_pos : 0 < κ₀ := by positivity
    set c : ℝ := min 1 (√(2 / (π * Real.exp 1)) * min 1 κ₀)
    have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos (by positivity) (lt_min zero_lt_one hκ₀_pos))
    refine ⟨c, hc_pos, fun h hh μ hμ hQ_null k ↦ ?_⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    obtain ⟨h01, h02⟩ := ae_eval_zero_of_isDiscreteMarkovianCoupling hμ
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hae_ne0 : ∀ᵐ ω ∂μ, (ω 0).1 ≠ (ω 0).2 := by
        filter_upwards [h01, h02] with ω h1 h2; rw [h1, h2]; exact hz
      have hmeas0 : MeasurableSet {ω : ℕ → PhaseSpace d × PhaseSpace d | (ω 0).1 ≠ (ω 0).2} :=
        (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply 0))
          (measurable_snd.comp (measurable_pi_apply 0))).compl
      have hone : μ {ω | (ω 0).1 ≠ (ω 0).2} = 1 := by
        have hadd := measure_add_measure_compl (μ := μ) hmeas0
        rw [show μ {ω | (ω 0).1 ≠ (ω 0).2}ᶜ = 0 from ae_iff.mp hae_ne0, add_zero, measure_univ]
          at hadd
        exact hadd
      rw [Measure.real_def, hone, ENNReal.toReal_one]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le).trans
        (by rw [mul_one]; exact min_le_left _ _)
    · have hQ_ae : ∀ᵐ ω ∂μ, ∀ j : ℕ, qProj (ω j).1 = qProj (ω j).2 :=
        ae_all_iff.mpr fun j ↦ ae_iff.mpr (by simpa [qProj] using hQ_null j)
      let Y₁ : (ℕ → PhaseSpace d × PhaseSpace d) → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ yChain d α γ h z k (fun j ↦ (ω j).1)
      let Y₂ : (ℕ → PhaseSpace d × PhaseSpace d) → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ yChain d α γ h zTilde k (fun j ↦ (ω j).2)
      have hproj1 : Measurable (fun ω : ℕ → PhaseSpace d × PhaseSpace d ↦ fun j ↦ (ω j).1) :=
        measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
      have hproj2 : Measurable (fun ω : ℕ → PhaseSpace d × PhaseSpace d ↦ fun j ↦ (ω j).2) :=
        measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)
      have hlaw1 : HasLaw Y₁ (multivariateGaussian
          (Real.exp (lambdaMinus α γ * (h * k)) • posPart z)
          (yVar α γ h k • (1 : Matrix (Fin d) (Fin d) ℝ))) μ :=
        ⟨((measurable_yChain d α γ h z k).comp hproj1).aemeasurable, by
          rw [show Y₁ = yChain d α γ h z k ∘ fun ω j ↦ (ω j).1 from rfl,
            ← Measure.map_map (measurable_yChain d α γ h z k) hproj1, hμ.2.1]
          exact (hasLaw_yChain_markovChainLaw d hγ hdisc hh z k).map_eq⟩
      have hlaw2 : HasLaw Y₂ (multivariateGaussian
          (Real.exp (lambdaMinus α γ * (h * k)) • posPart zTilde)
          (yVar α γ h k • (1 : Matrix (Fin d) (Fin d) ℝ))) μ :=
        ⟨((measurable_yChain d α γ h zTilde k).comp hproj2).aemeasurable, by
          rw [show Y₂ = yChain d α γ h zTilde k ∘ fun ω j ↦ (ω j).2 from rfl,
            ← Measure.map_map (measurable_yChain d α γ h zTilde k) hproj2, hμ.2.2.1]
          exact (hasLaw_yChain_markovChainLaw d hγ hdisc hh zTilde k).map_eq⟩
      have hdtv_le_Y := dTV_le_measureReal_ne_of_hasLaw hlaw1 hlaw2
      have hY_le_Z : μ.real {ω | Y₁ ω ≠ Y₂ ω} ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := by
        refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
        have hae_imp : ∀ᵐ ω ∂μ, Y₁ ω ≠ Y₂ ω → (ω k).1 ≠ (ω k).2 := by
          filter_upwards [h01, h02, hQ_ae] with ω h1 h2 hQ hYne hZeq
          have hsub := posPart_sub_eq_yChain_sub h hγ hdisc ω h1 h2 hQ k
          rw [hZeq, sub_self] at hsub
          exact hYne (sub_eq_zero.mp hsub.symm).symm
        have hnull_diff : μ ({ω | Y₁ ω ≠ Y₂ ω} \ {ω | (ω k).1 ≠ (ω k).2}) = 0 :=
          measure_mono_null
            (show {ω | Y₁ ω ≠ Y₂ ω} \ {ω | (ω k).1 ≠ (ω k).2} ⊆
                {ω | ¬(Y₁ ω ≠ Y₂ ω → (ω k).1 ≠ (ω k).2)} from fun ω hω h ↦ hω.2 (h hω.1))
            (ae_iff.mp hae_imp)
        calc μ {ω | Y₁ ω ≠ Y₂ ω}
            ≤ μ ({ω | (ω k).1 ≠ (ω k).2} ∪ ({ω | Y₁ ω ≠ Y₂ ω} \ {ω | (ω k).1 ≠ (ω k).2})) :=
              measure_mono fun ω hω ↦
                if h2 : (ω k).1 ≠ (ω k).2 then Or.inl h2 else Or.inr ⟨hω, h2⟩
          _ ≤ μ {ω | (ω k).1 ≠ (ω k).2} +
                μ ({ω | Y₁ ω ≠ Y₂ ω} \ {ω | (ω k).1 ≠ (ω k).2}) := measure_union_le _ _
          _ = μ {ω | (ω k).1 ≠ (ω k).2} := by rw [hnull_diff, add_zero]
      have hμ1_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
      have h1m_k_pos : 0 < 1 - Real.exp (2 * lambdaMinus α γ * (h * k)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (mul_neg_of_neg_of_pos (by linarith) (mul_pos hh (Nat.cast_pos.mpr hk_pos))))
      have h1m_h_pos : 0 < 1 - Real.exp (2 * lambdaMinus α γ * h) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have ⟨hσ_pos, hσ_div⟩ := hCv_bound h hh
      have hv_pos : 0 < yVar α γ h k := by
        rw [yVar_eq_geom hγ hh k]; exact mul_pos (div_pos h1m_k_pos h1m_h_pos) hσ_pos
      have hv_le : yVar α γ h k ≤ Cv * h ^ 2 := by
        rw [yVar_eq_geom hγ hh k]
        have hnum_le1 : 1 - Real.exp (2 * lambdaMinus α γ * (h * k)) ≤ 1 := by
          linarith [Real.exp_pos (2 * lambdaMinus α γ * (h * k))]
        calc ((1 - Real.exp (2 * lambdaMinus α γ * (h * k))) /
                (1 - Real.exp (2 * lambdaMinus α γ * h))) * kineticCovPosVar α γ h
            = (1 - Real.exp (2 * lambdaMinus α γ * (h * k))) *
                (kineticCovPosVar α γ h / (1 - Real.exp (2 * lambdaMinus α γ * h))) := by ring
          _ ≤ 1 * (Cv * h ^ 2) :=
              mul_le_mul hnum_le1 hσ_div (div_nonneg hσ_pos.le h1m_h_pos.le) zero_le_one
          _ = Cv * h ^ 2 := one_mul _
      have hsqrt_v_le : √(yVar α γ h k) ≤ √Cv * h := by
        calc √(yVar α γ h k) ≤ √(Cv * h ^ 2) := Real.sqrt_le_sqrt hv_le
          _ = √Cv * h := by rw [Real.sqrt_mul hCv_pos.le, Real.sqrt_sq hh.le]
      rw [dTV_multivariateGaussian_scalar_eq hv_pos, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le] at hdtv_le_Y
      have harg_ge : κ₀ * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) ≤
          Real.exp (lambdaMinus α γ * (h * k)) * ‖posPart zTilde - posPart z‖ /
            (2 * √(yVar α γ h k)) := by
        have h1 := div_le_div_of_nonneg_left
          (show 0 ≤ Real.exp (lambdaMinus α γ * (h * k)) * ‖posPart zTilde - posPart z‖ by
            positivity)
          (show 0 < 2 * √(yVar α γ h k) by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_v_le zero_le_two)
        have h2 : κ₀ * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) =
            Real.exp (lambdaMinus α γ * (h * k)) * ‖posPart zTilde - posPart z‖ /
              (2 * (√Cv * h)) := by
          simp only [κ₀]; field_simp [hh.ne', (Real.sqrt_pos.mpr hCv_pos).ne']
        rwa [h2]
      have hmin_mul : min 1 κ₀ * min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) ≤
          min 1 (κ₀ * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) :=
        le_min ((mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min zero_le_one (by positivity)) zero_le_one).trans_eq (one_mul 1))
          (mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (le_min zero_le_one (by positivity)) hκ₀_pos.le)
      calc c * min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))
          ≤ (√(2 / (π * Real.exp 1)) * min 1 κ₀) *
              min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min zero_le_one (by positivity))
        _ = √(2 / (π * Real.exp 1)) *
              (min 1 κ₀ * min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) := by ring
        _ ≤ √(2 / (π * Real.exp 1)) *
              min 1 (κ₀ * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) :=
            mul_le_mul_of_nonneg_left hmin_mul (Real.sqrt_nonneg _)
        _ ≤ 2 * stdNormalCDF (κ₀ * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) - 1 :=
            le_two_mul_stdNormalCDF_sub_one (by positivity)
        _ ≤ 2 * stdNormalCDF (Real.exp (lambdaMinus α γ * (h * k)) *
              ‖posPart zTilde - posPart z‖ / (2 * √(yVar α γ h k))) - 1 := by
            linarith [monotone_stdNormalCDF harg_ge]
        _ ≤ μ.real {ω | Y₁ ω ≠ Y₂ ω} := hdtv_le_Y
        _ ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} := hY_le_Z
  · refine ⟨1, zero_lt_one, fun h _ μ hμ hQ_null _ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    obtain ⟨h01, h02⟩ := ae_eval_zero_of_isDiscreteMarkovianCoupling hμ
    have hq0 : ∀ᵐ ω ∂μ, qProj (ω 0).1 = qProj (ω 0).2 :=
      ae_iff.mpr (by simpa [qProj] using hQ_null 0)
    have hfalse : ∀ᵐ ω ∂μ, False := by
      filter_upwards [h01, h02, hq0] with ω h1 h2 hq; rw [h1, h2] at hq; exact hqz hq
    exact absurd (ae_iff.mp hfalse) (by simp)

/-- Lemma 4.10 ($\alpha = 0$, free-particle specialization): for $\gamma > 0$ and $z \ne \tilde{z}$,
there exists $c > 0$ independent of $h$ and $\mu_h$ such that for every $h > 0$ and every
discrete-time Markovian coupling $\mu_h$ keeping $Q_k^h = \tilde{Q}_k^h$ almost surely for all
$k \in \mathbb{N}$, $\mu_h(Z_k^h \ne \tilde{Z}_k^h) \ge c \min(1, h^{-1} e^{-\gamma h k})$. -/
theorem discrete_markovian_coupling_lower_bound_zero_q_free (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ), 0 < h →
      ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
        IsDiscreteMarkovianCoupling d 0 γ h z zTilde μ →
        (∀ k : ℕ, μ {ω | (qProjMatrix d 0 γ).toEuclideanLin (ω k).1 ≠
          (qProjMatrix d 0 γ).toEuclideanLin (ω k).2} = 0) →
        ∀ k : ℕ, c * min 1 (h⁻¹ * Real.exp (-γ * (h * k))) ≤
          μ.real {ω | (ω k).1 ≠ (ω k).2} := by
  have hdisc : 4 * (0 : ℝ) < γ ^ 2 := by simpa using sq_pos_of_pos hγ
  obtain ⟨c, hc_pos, hbound⟩ :=
    discrete_markovian_coupling_lower_bound_zero_q d hγ le_rfl hdisc hz
  refine ⟨c, hc_pos, fun h hh μ hμ hQ k ↦ ?_⟩
  simpa only [lambdaMinus_zero_left hγ.le] using hbound h hh μ hμ hQ k

end Lemma410

section Theorem45And12

/-- Theorem 4.5 (upper bound): in the overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$,
$\alpha \ge 0$, if $\Delta z = \tilde{z} - z$ lies in the $\lambda_-$-eigenspace with
$\Delta x \ne 0$, then there exists $C > 0$ such that for all $h > 0$ and $k \in \mathbb{N}$,
$d_{\mathrm{TV}}(\mathcal{L}(Z_k^h), \mathcal{L}(\tilde{Z}_k^h))
\le C e^{\lambda_- h k} \|\tilde{z} - z\|$. -/
theorem theorem_4_5_upper_bound (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hdisc : 4 * α < γ ^ 2) (z zTilde : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart zTilde - posPart z) -
      (velPart zTilde - velPart z) = 0)
    (hx_ne : posPart zTilde - posPart z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ k : ℕ,
      dTV (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin z)
            (kineticCovMatrix d α γ (h * k)))
          (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin zTilde)
            (kineticCovMatrix d α γ (h * k))) ≤
        C * Real.exp (lambdaMinus α γ * (h * k)) * ‖zTilde - z‖ := by
  obtain ⟨C, hC_pos, hbound⟩ := dTV_kineticLangevin_disc_le d hγ hdisc z zTilde heig hx_ne
  refine ⟨C, hC_pos, fun h hh k ↦ ?_⟩
  simpa only [mul_comm h (k : ℝ)] using hbound h hh k

/-- Theorem 4.5 (lower bound): in the overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$,
$\alpha \ge 0$, for every $z \ne \tilde{z}$, there exists $c > 0$ independent of $h$ and $\mu_h$
such that for every $h > 0$ and every discrete-time Markovian coupling $\mu_h$, there exist
$k_{\mu_h} \in \mathbb{N}$ and $c_{\mu_h} > 0$ with
$$\mu_h(Z_k^h \ne \tilde{Z}_k^h) \ge c \min\bigl(c_{\mu_h}(hk + 1)^{-1/2},
c_{\mu_h} e^{\lambda_+ h k}, h^{-1} e^{\lambda_- h k}\bigr)$$
for all $k \ge k_{\mu_h}$ (and for all $k \in \mathbb{N}$ when $\mu_h$ satisfies the
now-equals-forever property). -/
theorem theorem_4_5_lower_bound (d : ℕ) {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) {z zTilde : PhaseSpace d} (hz : z ≠ zTilde) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ), 0 < h →
      ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
        IsDiscreteMarkovianCoupling d α γ h z zTilde μ →
        (∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
          c * min (cμ * (h * k + 1) ^ (-(1 / 2 : ℝ)))
            (min (cμ * Real.exp (lambdaPlus α γ * (h * k)))
              (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
            μ.real {ω | (ω k).1 ≠ (ω k).2}) ∧
        (DiscreteNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ,
          c * min (cμ * (h * k + 1) ^ (-(1 / 2 : ℝ)))
            (min (cμ * Real.exp (lambdaPlus α γ * (h * k)))
              (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
            μ.real {ω | (ω k).1 ≠ (ω k).2}) := by
  obtain ⟨c, hc_pos, hzero_q⟩ :=
    discrete_markovian_coupling_lower_bound_zero_q d hγ hα hdisc hz
  refine ⟨c, hc_pos, fun h hh μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  by_cases hQ : ∀ k : ℕ, μ {ω | (qProjMatrix d α γ).toEuclideanLin (ω k).1 ≠
      (qProjMatrix d α γ).toEuclideanLin (ω k).2} = 0
  · have hall : ∀ k : ℕ,
        c * min (1 * (h * k + 1) ^ (-(1 / 2 : ℝ)))
          (min (1 * Real.exp (lambdaPlus α γ * (h * k)))
            (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
          μ.real {ω | (ω k).1 ≠ (ω k).2} := fun k ↦ by
      have h1 : (1 : ℝ) * (h * k + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [mul_nonneg hh.le (Nat.cast_nonneg k)]) (by norm_num)
      have hmin_le : min (1 * (h * k + 1) ^ (-(1 / 2 : ℝ)))
            (min (1 * Real.exp (lambdaPlus α γ * (h * k)))
              (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
          min 1 (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))) :=
        le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left hmin_le hc_pos.le).trans (hzero_q h hh μ hμ hQ k)
    exact ⟨⟨0, 1, zero_lt_one, fun k _ ↦ hall k⟩, fun _ ↦ ⟨1, zero_lt_one, hall⟩⟩
  · push Not at hQ
    obtain ⟨k₀, hk₀_ne⟩ := hQ
    have hk₀_pos : 0 < μ.real {ω | (qProjMatrix d α γ).toEuclideanLin (ω k₀).1 ≠
        (qProjMatrix d α γ).toEuclideanLin (ω k₀).2} := by
      rw [Measure.real_def]; exact ENNReal.toReal_pos hk₀_ne (measure_ne_top μ _)
    rcases hα.eq_or_lt with rfl | hα_pos
    · obtain ⟨⟨kμ, c₁, hc₁_pos, h1⟩, h2⟩ :=
        discrete_markovian_coupling_lower_bound_nonzero_q_zero hγ hh hμ ⟨k₀, hk₀_pos⟩
      have hscale : ∀ (c₀ : ℝ) (k : ℕ),
          c * min ((c₀ / c) * (h * k + 1) ^ (-(1 / 2 : ℝ)))
            (min ((c₀ / c) * Real.exp (lambdaPlus 0 γ * (h * k)))
              (h⁻¹ * Real.exp (lambdaMinus 0 γ * (h * k)))) ≤ c₀ / √(h * k + 1) := fun c₀ k ↦ by
        have hrpow : (h * k + 1) ^ (-(1 / 2 : ℝ)) = (√(h * k + 1))⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
        calc c * min ((c₀ / c) * (h * k + 1) ^ (-(1 / 2 : ℝ))) _
            ≤ c * ((c₀ / c) * (h * k + 1) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le
          _ = c₀ / √(h * k + 1) := by rw [hrpow, div_eq_mul_inv]; field_simp [hc_pos.ne']
      exact ⟨⟨kμ, c₁ / c, div_pos hc₁_pos hc_pos, fun k hk ↦ (hscale c₁ k).trans (h1 k hk)⟩,
        fun hnef ↦ let ⟨c₂, hc₂_pos, h2'⟩ := h2 hnef
          ⟨c₂ / c, div_pos hc₂_pos hc_pos, fun k ↦ (hscale c₂ k).trans (h2' k)⟩⟩
    · obtain ⟨⟨kμ, c₁, hc₁_pos, h1⟩, h2⟩ :=
        discrete_markovian_coupling_lower_bound_nonzero_q_pos hγ hα_pos hdisc hh hμ ⟨k₀, hk₀_pos⟩
      have hscale : ∀ (c₀ : ℝ) (k : ℕ),
          c * min ((c₀ / c) * (h * k + 1) ^ (-(1 / 2 : ℝ)))
            (min ((c₀ / c) * Real.exp (lambdaPlus α γ * (h * k)))
              (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
            c₀ * Real.exp (lambdaPlus α γ * (h * k)) := fun c₀ k ↦ by
        calc c * min _ (min ((c₀ / c) * Real.exp (lambdaPlus α γ * (h * k))) _)
            ≤ c * ((c₀ / c) * Real.exp (lambdaPlus α γ * (h * k))) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc_pos.le
          _ = c₀ * Real.exp (lambdaPlus α γ * (h * k)) := by field_simp [hc_pos.ne']
      exact ⟨⟨kμ, c₁ / c, div_pos hc₁_pos hc_pos, fun k hk ↦ (hscale c₁ k).trans (h1 k hk)⟩,
        fun hnef ↦ let ⟨c₂, hc₂_pos, h2'⟩ := h2 hnef
          ⟨c₂ / c, div_pos hc₂_pos hc_pos, fun k ↦ (hscale c₂ k).trans (h2' k)⟩⟩

private lemma dTV_kineticLangevin_pos_of_ne (d : ℕ) {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde) :
    0 < dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
          (kineticCovMatrix d α γ t))
        (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin zTilde)
          (kineticCovMatrix d α γ t)) := by
  rw [dTV_kineticLangevin_eq d ht hγ z zTilde]
  have hS : (kineticCovMatrix d α γ t).PosDef := kineticCovMatrix_posDef d ht hγ
  have hdetR : IsUnit (CFC.sqrt (kineticCovMatrix d α γ t)).det := by
    have hpos : 0 < (CFC.sqrt (kineticCovMatrix d α γ t)).det := by
      rw [show (CFC.sqrt (kineticCovMatrix d α γ t)).det = √(kineticCovMatrix d α γ t).det by
        simpa using hS.posSemidef.det_sqrt]
      exact Real.sqrt_pos.mpr hS.det_pos
    exact hpos.ne'.isUnit
  have hflow_ne : (kineticTransitionMatrix d α γ t).toEuclideanLin (zTilde - z) ≠ 0 := by
    intro h0
    have hinv : (kineticTransitionMatrix d α γ (-t)).toEuclideanLin
        ((kineticTransitionMatrix d α γ t).toEuclideanLin (zTilde - z)) = zTilde - z := by
      ext i
      change ((kineticTransitionMatrix d α γ (-t)).mulVec
        ((kineticTransitionMatrix d α γ t).mulVec (zTilde - z).ofLp)) i = _
      rw [Matrix.mulVec_mulVec, ← kineticTransitionMatrix_add, neg_add_cancel,
        kineticTransitionMatrix_zero, Matrix.one_mulVec]
    rw [h0, map_zero] at hinv
    exact hz (sub_eq_zero.mp hinv.symm).symm
  have hnorm_ne : (CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
      ((kineticTransitionMatrix d α γ t).toEuclideanLin (zTilde - z)) ≠ 0 := by
    intro h0
    have hinv : (CFC.sqrt (kineticCovMatrix d α γ t)).toEuclideanLin
        ((CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
          ((kineticTransitionMatrix d α γ t).toEuclideanLin (zTilde - z))) =
        (kineticTransitionMatrix d α γ t).toEuclideanLin (zTilde - z) := by
      ext i
      change ((CFC.sqrt (kineticCovMatrix d α γ t)).mulVec
        ((CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.mulVec _)) i = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetR, Matrix.one_mulVec]; rfl
    rw [h0, map_zero] at hinv
    exact hflow_ne hinv.symm
  have hstrict := strictMono_stdNormalCDF (div_pos (norm_pos_iff.mpr hnorm_ne) zero_lt_two)
  rw [stdNormalCDF_zero] at hstrict; linarith

/-- Theorem 4.5 (eventual ratio bound): when $\lambda_- \Delta x - \Delta v = 0$ and
$\Delta x \ne 0$ in the overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$, $\alpha \ge 0$,
there exist $c, C > 0$ independent of $h$ and $\mu_h$ such that for every $h > 0$ and every
discrete-time Markovian coupling $\mu_h$, the ratio
$\mu_h(Z_k^h \ne \tilde{Z}_k^h) / d_{\mathrm{TV}}(\mathcal{L}(Z_k^h), \mathcal{L}(\tilde{Z}_k^h))$
is eventually bounded below by $c / (C h)$. -/
theorem theorem_4_5_eventually_ratio (d : ℕ) {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) (z zTilde : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart zTilde - posPart z) -
      (velPart zTilde - velPart z) = 0)
    (hx_ne : posPart zTilde - posPart z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h →
      ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
        IsDiscreteMarkovianCoupling d α γ h z zTilde μ →
        ∀ᶠ k : ℕ in Filter.atTop,
          c / (C * h) ≤
            μ.real {ω | (ω k).1 ≠ (ω k).2} /
              dTV (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin z)
                    (kineticCovMatrix d α γ (h * k)))
                  (multivariateGaussian
                    ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin zTilde)
                    (kineticCovMatrix d α γ (h * k))) := by
  have hz : z ≠ zTilde := fun h ↦ hx_ne (by rw [h, sub_self])
  have hz_pos : 0 < ‖zTilde - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  obtain ⟨C₀, hC₀_pos, hupper⟩ := theorem_4_5_upper_bound d hγ hdisc z zTilde heig hx_ne
  obtain ⟨c, hc_pos, hlower⟩ := theorem_4_5_lower_bound d hγ hα hdisc hz
  set C : ℝ := C₀ * ‖zTilde - z‖
  have hC_pos : 0 < C := mul_pos hC₀_pos hz_pos
  refine ⟨c, hc_pos, C, hC_pos, fun h hh μ hμ ↦ ?_⟩
  obtain ⟨⟨kμ, cμ, hcμ_pos, hlb⟩, _⟩ := hlower h hh μ hμ
  have hδ_pos : 0 < lambdaPlus α γ - lambdaMinus α γ :=
    sub_pos.mpr (lambdaMinus_lt_lambdaPlus hdisc)
  have hμ1_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
  let r : ℝ := -lambdaMinus α γ * h
  have hr_pos : 0 < r := mul_pos (neg_pos.mpr hμ1_neg) hh
  let N₁ : ℕ := Nat.ceil ((1 / (cμ * h)) / ((lambdaPlus α γ - lambdaMinus α γ) * h)) + 1
  let N₂ : ℕ := Nat.ceil (max (8 * h / ((cμ * h) ^ 2 * r ^ 2)) (8 / ((cμ * h) ^ 2 * r ^ 2))) + 1
  rw [Filter.eventually_atTop]
  refine ⟨max (max kμ 1) (max N₁ N₂), fun k hk ↦ ?_⟩
  have hk_kμ : kμ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_pos : 0 < k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_N1 : N₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_N2 : N₂ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hcmp1 : h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)) ≤
      cμ * Real.exp (lambdaPlus α γ * (h * k)) := by
    have hk_ge : (1 / (cμ * h)) / ((lambdaPlus α γ - lambdaMinus α γ) * h) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ k))
    have hmul := (div_le_iff₀ (show 0 < (lambdaPlus α γ - lambdaMinus α γ) * h by positivity)).mp
      hk_ge
    have hexp_ge : 1 / (cμ * h) ≤ Real.exp ((lambdaPlus α γ - lambdaMinus α γ) * (h * k)) := by
      have hadd := Real.add_one_le_exp ((lambdaPlus α γ - lambdaMinus α γ) * (h * k))
      have : (lambdaPlus α γ - lambdaMinus α γ) * (h * k) =
          (lambdaPlus α γ - lambdaMinus α γ) * h * k := by ring
      linarith
    rw [sub_mul, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hexp_ge
    calc h⁻¹ * Real.exp (lambdaMinus α γ * (h * k))
        = cμ * (1 / (cμ * h) * Real.exp (lambdaMinus α γ * (h * k))) := by
          field_simp [hh.ne', hcμ_pos.ne']
      _ ≤ cμ * Real.exp (lambdaPlus α γ * (h * k)) :=
          mul_le_mul_of_nonneg_left hexp_ge hcμ_pos.le
  have hcmp2 : h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)) ≤
      cμ * (h * k + 1) ^ (-(1 / 2 : ℝ)) := by
    have hk_ge_max : max (8 * h / ((cμ * h) ^ 2 * r ^ 2)) (8 / ((cμ * h) ^ 2 * r ^ 2)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ k))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hpos_den : 0 < (cμ * h) ^ 2 * r ^ 2 := by positivity
    have hA : 8 * h * (k : ℝ) ≤ (cμ * h) ^ 2 * (r * k) ^ 2 := by
      have h1 := (div_le_iff₀ hpos_den).mp ((le_max_left _ _).trans hk_ge_max)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k); nlinarith
    have hB : 8 ≤ (cμ * h) ^ 2 * (r * k) ^ 2 := by
      have h1 := (div_le_iff₀ hpos_den).mp ((le_max_right _ _).trans hk_ge_max)
      nlinarith [(sq_le_sq₀ zero_le_one (Nat.cast_nonneg (α := ℝ) k)).mpr hk1]
    have hlin : (r * k) ^ 2 / 4 ≤ Real.exp (r * k) ^ 2 := by
      have he1 : (r * k) / 2 ≤ Real.exp ((r * k) / 2) := by
        linarith [Real.add_one_le_exp ((r * k) / 2)]
      have hsq := (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mpr he1
      have hexp_sq : Real.exp ((r * k) / 2) ^ 2 = Real.exp (r * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he_ge1 : 1 ≤ Real.exp (r * k) := Real.one_le_exp (by positivity)
      rw [hexp_sq] at hsq; nlinarith
    have hhk_le : h * (k : ℝ) + 1 ≤ (cμ * h * Real.exp (r * k)) ^ 2 := by
      have h1 : h * (k : ℝ) + 1 ≤ (cμ * h) ^ 2 * ((r * k) ^ 2 / 4) := by linarith
      calc h * (k : ℝ) + 1 ≤ (cμ * h) ^ 2 * Real.exp (r * k) ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_left hlin (sq_nonneg _))
        _ = (cμ * h * Real.exp (r * k)) ^ 2 := by ring
    have hsqrt_le : √(h * (k : ℝ) + 1) ≤ cμ * h * Real.exp (r * k) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hhk_le
    have hrpow : (h * (k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (√(h * (k : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hexp_neg : Real.exp (lambdaMinus α γ * (h * k)) = (Real.exp (r * k))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [r]; ring
    rw [hrpow, hexp_neg]
    calc h⁻¹ * (Real.exp (r * k))⁻¹
        = cμ * (cμ * h * Real.exp (r * k))⁻¹ := by
          field_simp [hcμ_pos.ne', hh.ne', (Real.exp_pos _).ne']
      _ ≤ cμ * (√(h * (k : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le)
            hcμ_pos.le
  have hlb_k := hlb k hk_kμ
  rw [min_eq_right hcmp1, min_eq_right hcmp2] at hlb_k
  have hub_C : dTV
      (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin z)
        (kineticCovMatrix d α γ (h * k)))
      (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin zTilde)
        (kineticCovMatrix d α γ (h * k))) ≤
      C * Real.exp (lambdaMinus α γ * (h * k)) := by
    simpa only [C, mul_right_comm] using hupper h hh k
  have hdtv_pos := dTV_kineticLangevin_pos_of_ne d (α := α)
    (mul_pos hh (Nat.cast_pos.mpr hk_pos)) hγ hz
  rw [div_le_div_iff₀ (mul_pos hC_pos hh) hdtv_pos]
  calc c * dTV _ _ ≤ c * (C * Real.exp (lambdaMinus α γ * (h * k))) :=
        mul_le_mul_of_nonneg_left hub_C hc_pos.le
    _ = (c * (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) * (C * h) := by field_simp [hh.ne']
    _ ≤ μ.real {ω | (ω k).1 ≠ (ω k).2} * (C * h) :=
        mul_le_mul_of_nonneg_right hlb_k (mul_pos hC_pos hh).le

/-- Theorem 4.5 (`liminf` degradation in `EReal`, avoiding the `ℝ` conditional-lattice default):
$\liminf_{k \to \infty} \mu_h(Z_k^h \ne \tilde{Z}_k^h) /
d_{\mathrm{TV}}(\mathcal{L}(Z_k^h), \mathcal{L}(\tilde{Z}_k^h)) \ge c / (C h)$. -/
theorem theorem_4_5_liminf (d : ℕ) {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) (z zTilde : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart zTilde - posPart z) - (velPart zTilde - velPart z) = 0)
    (hx_ne : posPart zTilde - posPart z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h →
      ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
        IsDiscreteMarkovianCoupling d α γ h z zTilde μ →
        ((c / (C * h) : ℝ) : EReal) ≤
          Filter.liminf (fun k : ℕ ↦
            ((μ.real {ω | (ω k).1 ≠ (ω k).2} /
              dTV (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin z)
                    (kineticCovMatrix d α γ (h * k)))
                  (multivariateGaussian
                    ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin zTilde)
                    (kineticCovMatrix d α γ (h * k))) : ℝ) : EReal)) Filter.atTop := by
  obtain ⟨c, hc_pos, C, hC_pos, hev⟩ :=
    theorem_4_5_eventually_ratio d hγ hα hdisc z zTilde heig hx_ne
  refine ⟨c, hc_pos, C, hC_pos, fun h hh μ hμ ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [hev h hh μ hμ] with k hk; exact EReal.coe_le_coe_iff.mpr hk

/-- Counterexample for the omission of $z \ne \tilde{z}$ in Theorem 4.5: for $z = \tilde{z}$, the
diagonal-sticky chain is a discrete-time Markovian coupling with now-equals-forever and zero
non-meeting probability, refuting any positive lower bound. -/
theorem counterexample_theorem_4_5_same_initial (d : ℕ) (α γ : ℝ) {h : ℝ} (hh : 0 < h)
    (z : PhaseSpace d) :
    ∃ μ : Measure (ℕ → PhaseSpace d × PhaseSpace d),
      IsDiscreteMarkovianCoupling d α γ h z z μ ∧ DiscreteNowEqualsForever μ ∧
      (∀ k : ℕ, μ.real {ω | (ω k).1 ≠ (ω k).2} = 0) ∧
      ¬ (∃ c : ℝ, 0 < c ∧ ∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
        c * min (cμ * (h * k + 1) ^ (-(1 / 2 : ℝ)))
          (min (cμ * Real.exp (lambdaPlus α γ * (h * k)))
            (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
          μ.real {ω | (ω k).1 ≠ (ω k).2}) := by
  refine ⟨markovChainLaw (Measure.dirac (z, z)) (syncStepCouplingKernel d α γ h),
    isDiscreteMarkovianCoupling_sync d α γ h z, discreteNowEqualsForever_sync d α γ h z,
    markovChainLaw_sync_measureReal_ne_zero d α γ h z, ?_⟩
  rintro ⟨c, hc, kμ, cμ, hcμ, hbound⟩
  have h0 := hbound kμ le_rfl
  rw [markovChainLaw_sync_measureReal_ne_zero d α γ h z kμ] at h0
  have hpos : 0 < c * min (cμ * (h * kμ + 1) ^ (-(1 / 2 : ℝ)))
      (min (cμ * Real.exp (lambdaPlus α γ * (h * kμ)))
        (h⁻¹ * Real.exp (lambdaMinus α γ * (h * kμ)))) :=
    mul_pos hc (lt_min (mul_pos hcμ (Real.rpow_pos_of_pos (by positivity) _))
      (lt_min (mul_pos hcμ (Real.exp_pos _)) (mul_pos (inv_pos.mpr hh) (Real.exp_pos _))))
  linarith

/-- Theorem 1.2 (condensed discrete-time impossibility result): in dimension $d \ge 1$ and
overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$, $\alpha \ge 0$, combining the optimal
$e^{\lambda_- h k}$ TV decay along the $\lambda_-$-eigenspace with the Theorem 4.5 lower bound. -/
theorem theorem_1_2 {d : ℕ} (hd : 0 < d) {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) :
    (∃ (z zTilde : PhaseSpace d) (C : ℝ), z ≠ zTilde ∧ 0 < C ∧
      ∀ (h : ℝ), 0 < h → ∀ k : ℕ,
        dTV (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin z)
              (kineticCovMatrix d α γ (h * k)))
            (multivariateGaussian ((kineticTransitionMatrix d α γ (h * k)).toEuclideanLin zTilde)
              (kineticCovMatrix d α γ (h * k))) ≤
          C * Real.exp (lambdaMinus α γ * (h * k)) * ‖zTilde - z‖) ∧
    (∀ (z zTilde : PhaseSpace d), z ≠ zTilde →
      ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ), 0 < h →
        ∀ (μ : Measure (ℕ → PhaseSpace d × PhaseSpace d)),
          IsDiscreteMarkovianCoupling d α γ h z zTilde μ →
          ∃ kμ : ℕ, ∃ cμ : ℝ, 0 < cμ ∧ ∀ k : ℕ, kμ ≤ k →
            c * min (cμ * (h * k + 1) ^ (-(1 / 2 : ℝ)))
              (min (cμ * Real.exp (lambdaPlus α γ * (h * k)))
                (h⁻¹ * Real.exp (lambdaMinus α γ * (h * k)))) ≤
              μ.real {ω | (ω k).1 ≠ (ω k).2}) := by
  refine ⟨?_, fun z zTilde hz ↦ ?_⟩
  · let z : PhaseSpace d := 0
    let Δx : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    let zTilde : PhaseSpace d := mkPhase Δx (lambdaMinus α γ • Δx)
    have heig : lambdaMinus α γ • (posPart zTilde - posPart z) -
        (velPart zTilde - velPart z) = 0 := by ext i; simp [z, zTilde]
    have hx_ne : posPart zTilde - posPart z ≠ 0 := fun h0 ↦ by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h0
      simp [z, zTilde, Δx, EuclideanSpace.basisFun_apply] at hcoord
    obtain ⟨C, hC_pos, hbound⟩ := theorem_4_5_upper_bound d hγ hdisc z zTilde heig hx_ne
    exact ⟨z, zTilde, C, fun h ↦ hx_ne (by rw [h, sub_self]), hC_pos, hbound⟩
  · obtain ⟨c, hc_pos, hbound⟩ := theorem_4_5_lower_bound d hγ hα hdisc hz
    exact ⟨c, hc_pos, fun h hh μ hμ ↦ (hbound h hh μ hμ).1⟩
end Theorem45And12
end Papers.arxiv_2605_31088
