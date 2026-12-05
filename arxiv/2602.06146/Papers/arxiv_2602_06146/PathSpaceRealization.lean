module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2602_06146.Defs

import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Canonical Path-Space Realization of Filtered Markovian Q-Learning

Constructs the canonical Ionescu--Tulcea probability measure on the state-action path space
$\Omega = \mathbb{N} \to S \times A$ equipped with its natural prefix filtration
`MeasureTheory.Filtration.piLE`, proving that `IsTamedQLearningProcess` is satisfied for any
finite MDP transition kernel `P`, cost `c`, discount `γ`, linear features `ψ`, exploration
distribution `ν`, taming parameters `ε ∈ [0, 1]` and `κ`, eligibility map `elig`, step sizes
`α`, initial parameter `θ₀`, and initial state distribution `π₀` (`arXiv:2602.06146v1`, Section 1).
Also provides an explicit non-vacuous `Fin 2` witness instantiating both
`IsTamedQLearningProcess` and `ProbabilityTheory.IsRobbinsMonroStepSize`, under standard Lean
axioms.

## Main declarations

* `tamedQLearningPrefixTheta`, `trajState`, `trajAction`, `trajTheta`: prefix-recursive parameter
  sequence and canonical coordinate processes on $\mathbb{N} \to S \times A$.
* `tamedQLearningStepKernel`, `tamedQLearningInitMeasure`, `tamedQLearningMeasure`: one-step
  Markov kernel, initial joint distribution, and Ionescu--Tulcea trajectory measure.
* `isProbabilityMeasure_tamedQLearningMeasure`, `isTamedQLearningProcess_trajMeasure`: canonical
  realization of `IsTamedQLearningProcess` on `MeasureTheory.Filtration.piLE`.
* `witness_isTamedQLearningProcess`, `isRobbinsMonroStepSize_witnessStepSize`: concrete `Fin 2`
  witness jointly satisfying `IsTamedQLearningProcess` and `IsRobbinsMonroStepSize`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_06146

/-! ### 1. Prefix Parameter Recursion and Coordinate Processes -/

section PrefixProcesses

variable {S A : Type*} {d : ℕ}

/-- Canonical state coordinate process $X_n(\omega) = \omega(n)_1$. -/
def trajState (n : ℕ) (ω : ℕ → S × A) : S := (ω n).1

/-- Definitional formula for `trajState`. -/
lemma trajState_def (n : ℕ) : trajState (S := S) (A := A) n = fun ω ↦ (ω n).1 := by rfl

/-- Pointwise evaluation of `trajState`. -/
@[simp] lemma trajState_apply (n : ℕ) (ω : ℕ → S × A) : trajState n ω = (ω n).1 := by rfl

/-- Canonical action coordinate process $U_n(\omega) = \omega(n)_2$. -/
def trajAction (n : ℕ) (ω : ℕ → S × A) : A := (ω n).2

/-- Definitional formula for `trajAction`. -/
lemma trajAction_def (n : ℕ) : trajAction (S := S) (A := A) n = fun ω ↦ (ω n).2 := by rfl

/-- Pointwise evaluation of `trajAction`. -/
@[simp] lemma trajAction_apply (n : ℕ) (ω : ℕ → S × A) : trajAction n ω = (ω n).2 := by rfl

/-- Prefix-recursive Q-learning parameter iterate determined by the finite state-action history
$(X_0, U_0), \dots, (X_n, U_n)$. -/
noncomputable def tamedQLearningPrefixTheta [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (n : ℕ) → (Π _ : Finset.Iic n, S × A) → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀
  | n + 1, h =>
      let prev := tamedQLearningPrefixTheta c γ ψ elig α θ₀ n
        (Preorder.frestrictLe₂ (π := fun _ ↦ S × A) (Nat.le_succ n) h)
      let zn := h ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩
      qLearningStep c γ ψ elig (α n) prev zn.1 zn.2 (h ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).1

/-- Initial value of `tamedQLearningPrefixTheta` at $n = 0$. -/
@[simp] lemma tamedQLearningPrefixTheta_zero [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (h : Π _ : Finset.Iic 0, S × A) :
    tamedQLearningPrefixTheta c γ ψ elig α θ₀ 0 h = θ₀ := by rfl

/-- One-step recursion formula for `tamedQLearningPrefixTheta`. -/
lemma tamedQLearningPrefixTheta_succ [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (h : Π _ : Finset.Iic (n + 1), S × A) :
    tamedQLearningPrefixTheta c γ ψ elig α θ₀ (n + 1) h =
      qLearningStep c γ ψ elig (α n)
        (tamedQLearningPrefixTheta c γ ψ elig α θ₀ n
          (Preorder.frestrictLe₂ (π := fun _ ↦ S × A) (Nat.le_succ n) h))
        (h ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).1
        (h ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).2
        (h ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).1 := by rfl

/-- Path-space Q-learning parameter process $\theta_n(\omega)$ induced by
`tamedQLearningPrefixTheta` on `Preorder.frestrictLe n ω`. -/
noncomputable def trajTheta [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : ℕ → S × A) : EuclideanSpace ℝ (Fin d) :=
  tamedQLearningPrefixTheta c γ ψ elig α θ₀ n (Preorder.frestrictLe n ω)

/-- Definitional formula for `trajTheta`. -/
lemma trajTheta_def [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    trajTheta c γ ψ elig α θ₀ n =
      fun ω ↦ tamedQLearningPrefixTheta c γ ψ elig α θ₀ n (Preorder.frestrictLe n ω) := by rfl

/-- Pointwise evaluation of `trajTheta`. -/
@[simp] lemma trajTheta_apply [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : ℕ → S × A) :
    trajTheta c γ ψ elig α θ₀ n ω =
      tamedQLearningPrefixTheta c γ ψ elig α θ₀ n (Preorder.frestrictLe n ω) := by rfl

/-- Initial condition $\theta_0(\omega) = \theta_0$ for `trajTheta`. -/
lemma trajTheta_zero [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → S × A) :
    trajTheta c γ ψ elig α θ₀ 0 ω = θ₀ := by rfl

/-- Sample-path Q-learning recursion satisfied by `trajTheta`, `trajState`, and `trajAction`. -/
lemma trajTheta_succ [Fintype A] [Nonempty A] (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : ℕ → S × A) :
    trajTheta c γ ψ elig α θ₀ (n + 1) ω =
      qLearningStep c γ ψ elig (α n) (trajTheta c γ ψ elig α θ₀ n ω)
        (trajState n ω) (trajAction n ω) (trajState (n + 1) ω) := by
  rw [trajTheta_apply, tamedQLearningPrefixTheta_succ]
  have hcomp : Preorder.frestrictLe₂ (π := fun _ ↦ S × A) (Nat.le_succ n)
      (Preorder.frestrictLe (n + 1) ω) = Preorder.frestrictLe n ω :=
    congr_fun (Preorder.frestrictLe₂_comp_frestrictLe (Nat.le_succ n)) ω
  rw [hcomp]; rfl

/-- `trajState` is adapted to the canonical path filtration `MeasureTheory.Filtration.piLE`. -/
lemma measurable_trajState [MeasurableSpace S] [MeasurableSpace A] (n : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n]
      (trajState (S := S) (A := A) n) :=
  measurable_fst.comp (MeasureTheory.Filtration.adapted_piLE n)

/-- `trajAction` is adapted to the canonical path filtration `MeasureTheory.Filtration.piLE`. -/
lemma measurable_trajAction [MeasurableSpace S] [MeasurableSpace A] (n : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n]
      (trajAction (S := S) (A := A) n) :=
  measurable_snd.comp (MeasureTheory.Filtration.adapted_piLE n)

/-- `trajTheta` is strongly measurable with respect to `MeasureTheory.Filtration.piLE`. -/
lemma stronglyMeasurable_trajTheta [Finite S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    StronglyMeasurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n]
      (trajTheta c γ ψ elig α θ₀ n) := by
  have hsm : StronglyMeasurable (tamedQLearningPrefixTheta c γ ψ elig α θ₀ n) :=
    StronglyMeasurable.of_discrete
  have hmeas : @Measurable (ℕ → S × A) (Π _ : Finset.Iic n, S × A)
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n) inferInstance
      (Preorder.frestrictLe n) := by
    rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
  exact hsm.comp_measurable hmeas

end PrefixProcesses

/-! ### 2. One-Step Transition Kernel, Initial Distribution, and Trajectory Measure -/

section CanonicalMeasure

variable {S A : Type*} {d : ℕ}

private noncomputable def stepWeight [Fintype A] [Nonempty A] (P : S → A → S → ℝ)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (ε κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (h : Π _ : Finset.Iic n, S × A) (z' : S × A) : ℝ :=
  let zn := h ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let θn := tamedQLearningPrefixTheta c γ ψ elig α θ₀ n h
  P zn.1 zn.2 z'.1 *
    tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α n) θn zn.1 zn.2 z'.1) z'.1 z'.2

private lemma stepWeight_nonneg [Fintype S] [Fintype A] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (h : Π _ : Finset.Iic n, S × A) (z' : S × A) :
    0 ≤ stepWeight P c γ ψ ν ε κ elig α θ₀ n h z' := by
  dsimp only [stepWeight]
  exact mul_nonneg (hP.nonneg _ _ _)
    ((isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ _).nonneg _ _)

private lemma stepWeight_le_one [Fintype S] [Fintype A] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (h : Π _ : Finset.Iic n, S × A) (z' : S × A) :
    stepWeight P c γ ψ ν ε κ elig α θ₀ n h z' ≤ 1 := by
  dsimp only [stepWeight]
  set zn := h ⟨n, Finset.mem_Iic.2 le_rfl⟩
  set θnext := qLearningStep c γ ψ elig (α n)
    (tamedQLearningPrefixTheta c γ ψ elig α θ₀ n h) zn.1 zn.2 z'.1
  have hP_le : P zn.1 zn.2 z'.1 ≤ 1 := by
    rw [← hP.sum_eq_one zn.1 zn.2]
    exact Finset.single_le_sum (fun x _ ↦ hP.nonneg zn.1 zn.2 x) (Finset.mem_univ z'.1)
  have hpol := isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ θnext
  have hpol_le : tamedGibbsPolicy ψ ν ε κ θnext z'.1 z'.2 ≤ 1 := by
    rw [← hpol.row_sum z'.1]
    exact Finset.single_le_sum (fun u _ ↦ hpol.nonneg z'.1 u) (Finset.mem_univ z'.2)
  exact (mul_le_of_le_one_right (hP.nonneg zn.1 zn.2 z'.1) hpol_le).trans hP_le

private lemma sum_ofReal_stepWeight [Fintype S] [Fintype A] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (h : Π _ : Finset.Iic n, S × A) :
    ∑ z' : S × A, ENNReal.ofReal (stepWeight P c γ ψ ν ε κ elig α θ₀ n h z') = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg
    fun z' _ ↦ stepWeight_nonneg hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ n h z']
  have hsum : ∑ z' : S × A, stepWeight P c γ ψ ν ε κ elig α θ₀ n h z' = 1 := by
    rw [Fintype.sum_prod_type]; dsimp only [stepWeight]
    set zn := h ⟨n, Finset.mem_Iic.2 le_rfl⟩
    set θn := tamedQLearningPrefixTheta c γ ψ elig α θ₀ n h
    have hinner (x' : S) : ∑ u' : A, P zn.1 zn.2 x' *
          tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α n) θn zn.1 zn.2 x') x' u' =
        P zn.1 zn.2 x' := by
      rw [← Finset.mul_sum, (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ
        (qLearningStep c γ ψ elig (α n) θn zn.1 zn.2 x')).row_sum x', mul_one]
    simp_rw [hinner]; exact hP.sum_eq_one zn.1 zn.2
  rw [hsum, ENNReal.ofReal_one]

/-- One-step Ionescu--Tulcea Markov kernel on `S × A` mapping prefix history
$(X_0, U_0), \dots, (X_n, U_n)$ to the conditional joint distribution of $(X_{n+1}, U_{n+1})$. -/
noncomputable def tamedQLearningStepKernel [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S × A) (S × A) :=
  ProbabilityTheory.Kernel.mk
    (fun h ↦ (PMF.ofFintype
      (fun z' ↦ ENNReal.ofReal (stepWeight P c γ ψ ν ε κ elig α θ₀ n h z'))
      (sum_ofReal_stepWeight hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ n h)).toMeasure)
    Measurable.of_discrete

/-- `tamedQLearningStepKernel` is a Markov kernel at every step `n`. -/
instance instIsMarkovKernelTamedQLearningStepKernel [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    IsMarkovKernel (tamedQLearningStepKernel P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀ n) :=
  ⟨fun _ ↦ by
    dsimp only [tamedQLearningStepKernel, ProbabilityTheory.Kernel.coe_mk]
    infer_instance⟩

/-- Point-mass evaluation of `tamedQLearningStepKernel` on a singleton `{(x', u')}`. -/
@[simp] lemma tamedQLearningStepKernel_apply_singleton [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (h : Π _ : Finset.Iic n, S × A) (x' : S) (u' : A) :
    tamedQLearningStepKernel P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀ n h {(x', u')} =
      ENNReal.ofReal
        (P (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 x' *
          tamedGibbsPolicy ψ ν ε κ
            (qLearningStep c γ ψ elig (α n)
              (tamedQLearningPrefixTheta c γ ψ elig α θ₀ n h)
              (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
              (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 x') x' u') := by
  dsimp only [tamedQLearningStepKernel, ProbabilityTheory.Kernel.coe_mk]
  exact PMF.toMeasure_apply_singleton _ (x', u') (MeasurableSet.singleton _)

private lemma isProbDist_initJoint [Fintype S] [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) :
    IsProbDist (fun z : S × A ↦ π₀ z.1 * tamedGibbsPolicy ψ ν ε κ θ₀ z.1 z.2) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ mul_nonneg (hπ₀.nonneg z.1)
      ((isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ θ₀).nonneg z.1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  have hinner (x : S) : ∑ u : A, π₀ x * tamedGibbsPolicy ψ ν ε κ θ₀ x u = π₀ x := by
    rw [← Finset.mul_sum,
      (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ θ₀).row_sum x, mul_one]
  simp_rw [hinner]; exact hπ₀.sum_eq_one

/-- Initial joint distribution of $(X_0, U_0)$ on $S \times A$ formed from initial state pmf `π₀`
and the tamed Gibbs policy at `θ₀`. -/
noncomputable def tamedQLearningInitMeasure [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (hν : IsProbDist ν) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (π₀ : S → ℝ) (hπ₀ : IsProbDist π₀) : Measure (S × A) :=
  (isProbDist_initJoint ψ hν hε₀ hε₁ κ θ₀ hπ₀).toPMF.toMeasure

/-- `tamedQLearningInitMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTamedQLearningInitMeasure [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (hν : IsProbDist ν) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (π₀ : S → ℝ) (hπ₀ : IsProbDist π₀) :
    IsProbabilityMeasure (tamedQLearningInitMeasure ψ ν hν ε hε₀ hε₁ κ θ₀ π₀ hπ₀) := by
  dsimp only [tamedQLearningInitMeasure]; infer_instance

/-- Point-mass evaluation of `tamedQLearningInitMeasure` on a singleton `{(x, u)}`. -/
@[simp] lemma tamedQLearningInitMeasure_apply_singleton [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (π₀ : S → ℝ) (hπ₀ : IsProbDist π₀) (x : S) (u : A) :
    tamedQLearningInitMeasure ψ ν hν ε hε₀ hε₁ κ θ₀ π₀ hπ₀ {(x, u)} =
      ENNReal.ofReal (π₀ x * tamedGibbsPolicy ψ ν ε κ θ₀ x u) := by
  dsimp only [tamedQLearningInitMeasure]
  exact (PMF.toMeasure_apply_singleton
    (isProbDist_initJoint ψ hν hε₀ hε₁ κ θ₀ hπ₀).toPMF (x, u) (MeasurableSet.singleton _)).trans
    ((isProbDist_initJoint ψ hν hε₀ hε₁ κ θ₀ hπ₀).toPMF_apply (x, u))

/-- Canonical Ionescu--Tulcea trajectory probability measure on $\mathbb{N} \to S \times A$ for
filtered Markovian Q-learning under the $(\varepsilon, \kappa)$-tamed Gibbs policy. -/
noncomputable def tamedQLearningMeasure [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (π₀ : S → ℝ) (hπ₀ : IsProbDist π₀) :
    Measure (ℕ → S × A) :=
  ProbabilityTheory.Kernel.trajMeasure
    (tamedQLearningInitMeasure ψ ν hν ε hε₀ hε₁ κ θ₀ π₀ hπ₀)
    (tamedQLearningStepKernel P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀)

/-- `tamedQLearningMeasure` is a probability measure on $\mathbb{N} \to S \times A$. -/
theorem isProbabilityMeasure_tamedQLearningMeasure [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) :
    IsProbabilityMeasure
      (tamedQLearningMeasure P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀ π₀ hπ₀) := by
  dsimp only [tamedQLearningMeasure]; infer_instance

/-- **Path-space realization theorem**: for any finite MDP `(P, c, γ)`, linear features `ψ`,
exploration pmf `ν`, taming parameters `ε ∈ [0, 1]` and `κ`, eligibility map `elig`, step sizes
`α`, initial parameter `θ₀`, and initial state pmf `π₀`, the canonical Ionescu--Tulcea trajectory
measure `tamedQLearningMeasure` and coordinate processes `(trajTheta, trajState, trajAction)`
form an `IsTamedQLearningProcess` with respect to `MeasureTheory.Filtration.piLE`. -/
theorem isTamedQLearningProcess_trajMeasure [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {π₀ : S → ℝ} (hπ₀ : IsProbDist π₀) :
    IsTamedQLearningProcess P c γ ψ ν ε κ elig α
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A))
      (tamedQLearningMeasure P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀ π₀ hπ₀)
      (trajTheta c γ ψ elig α θ₀) trajState trajAction where
  theta_adapted := stronglyMeasurable_trajTheta c γ ψ elig α θ₀
  state_adapted := measurable_trajState
  action_adapted := measurable_trajAction
  recursion := trajTheta_succ c γ ψ elig α θ₀
  condExp_next_pair n x' u' := by
    let μ := tamedQLearningMeasure P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀ π₀ hπ₀
    let kern := tamedQLearningStepKernel P hP c γ ψ ν hν ε hε₀ hε₁ κ elig α θ₀
    let init := tamedQLearningInitMeasure ψ ν hν ε hε₀ hε₁ κ θ₀ π₀ hπ₀
    have hμ_prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_tamedQLearningMeasure hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ hπ₀
    let f : (ℕ → S × A) → ℝ :=
      Set.indicator {ω | trajState (n + 1) ω = x' ∧ trajAction (n + 1) ω = u'} (fun _ ↦ 1)
    let gPref : (Π _ : Finset.Iic n, S × A) → ℝ :=
      fun h ↦ stepWeight P c γ ψ ν ε κ elig α θ₀ n h (x', u')
    let g : (ℕ → S × A) → ℝ := fun ω ↦ gPref (Preorder.frestrictLe n ω)
    have hf_set : {ω : ℕ → S × A | trajState (n + 1) ω = x' ∧ trajAction (n + 1) ω = u'} =
        (fun ω ↦ ω (n + 1)) ⁻¹' {(x', u')} := by
      ext ω; simp [trajState_apply, trajAction_apply, Prod.ext_iff]
    have hf_set_meas :
        MeasurableSet {ω : ℕ → S × A | trajState (n + 1) ω = x' ∧ trajAction (n + 1) ω = u'} := by
      rw [hf_set]; exact (MeasurableSet.singleton _).preimage (measurable_pi_apply (n + 1))
    have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hf_set_meas
    have hgPref_sm : StronglyMeasurable gPref := StronglyMeasurable.of_discrete
    have hfrestr_meas_le : @Measurable (ℕ → S × A) (Π _ : Finset.Iic n, S × A)
        (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n) inferInstance
        (Preorder.frestrictLe n) := by
      rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
    have hg_sm : StronglyMeasurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S × A) n]
        g := hgPref_sm.comp_measurable hfrestr_meas_le
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound
        (hg_sm.mono (MeasureTheory.Filtration.piLE.le n)).aestronglyMeasurable 1
        (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (stepWeight_nonneg hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ n
        (Preorder.frestrictLe n ω) (x', u'))]
      exact stepWeight_le_one hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ n
        (Preorder.frestrictLe n ω) (x', u')
    refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasureTheory.Filtration.piLE.le n) hf_int
      (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
    intro s hs _
    have hs_meas := MeasureTheory.Filtration.piLE.le n _ hs
    rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hfrestr_meas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) n) :=
      Preorder.measurable_frestrictLe n
    have hlhs : ∫ ω in Preorder.frestrictLe n ⁻¹' t, g ω ∂μ =
        ∫ h in t, gPref h ∂(μ.map (Preorder.frestrictLe n)) :=
      (setIntegral_map ht hgPref_sm.aestronglyMeasurable hfrestr_meas.aemeasurable).symm
    have hind_eq (ω : ℕ → S × A) :
        (Preorder.frestrictLe n ⁻¹' t).indicator f ω =
          (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) (Preorder.frestrictLe n ω, ω (n + 1)) := by
      dsimp only [f]; rw [hf_set]
      by_cases h1 : Preorder.frestrictLe n ω ∈ t <;> by_cases h2 : ω (n + 1) = (x', u') <;>
        simp [h1, h2]
    let φ : (ℕ → S × A) → (Π _ : Finset.Iic n, S × A) × (S × A) :=
      fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))
    have hrhs1 : ∫ ω in Preorder.frestrictLe n ⁻¹' t, f ω ∂μ =
        ∫ p, (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.map φ) := by
      rw [← integral_indicator hs_meas]; simp_rw [hind_eq]
      exact (integral_map (hfrestr_meas.prodMk (measurable_pi_apply (n + 1))).aemeasurable
        (measurable_const.indicator (ht.prod (MeasurableSet.singleton _))).aestronglyMeasurable
        ).symm
    have hmap_comp : μ.map φ = μ.map (Preorder.frestrictLe n) ⊗ₘ kern n :=
      (ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ S × A) (μ₀ := init) (κ := kern) (a := n)).symm
    have hrhs2 : ∫ p, (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.map φ) =
        ∫ h in t, gPref h ∂(μ.map (Preorder.frestrictLe n)) := by
      rw [hmap_comp, Measure.integral_compProd
        ((integrable_const (1 : ℝ)).indicator (ht.prod (MeasurableSet.singleton _)))]
      have hinner (h : Π _ : Finset.Iic n, S × A) :
          (∫ z : S × A, (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) (h, z) ∂(kern n h)) =
            t.indicator gPref h := by
        by_cases hh : h ∈ t
        · have heq : (fun z : S × A ↦
              (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) (h, z)) =
              ({(x', u')} : Set (S × A)).indicator 1 := by
            funext z; by_cases hz : z = (x', u') <;> simp [hh, hz]
          rw [heq, integral_indicator_one (MeasurableSet.singleton _), Set.indicator_of_mem hh,
            Measure.real_def, tamedQLearningStepKernel_apply_singleton]
          exact ENNReal.toReal_ofReal
            (stepWeight_nonneg hP c γ ψ hν hε₀ hε₁ κ elig α θ₀ n h (x', u'))
        · have heq : (fun z : S × A ↦
              (t ×ˢ {(x', u')}).indicator (fun _ ↦ (1 : ℝ)) (h, z)) = fun _ ↦ (0 : ℝ) := by
            funext z; simp [hh]
          rw [heq, integral_zero, Set.indicator_of_notMem hh]
      simp_rw [hinner]; exact integral_indicator ht
    exact hlhs.trans (hrhs1.trans hrhs2).symm

end CanonicalMeasure

/-! ### 3. Concrete Non-Vacuous `Fin 2` Witness -/

section ConcreteWitness

/-- Non-trivial two-state, two-action transition kernel `Fin 2 → Fin 2 → Fin 2 → ℝ`. -/
noncomputable def witnessMDPKernel (x u x' : Fin 2) : ℝ :=
  if u = 0 then ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]] x x'
  else ![![1 / 3, 2 / 3], ![1 / 4, 3 / 4]] x x'

/-- Definitional formula for `witnessMDPKernel`. -/
lemma witnessMDPKernel_def :
    witnessMDPKernel = fun x u x' : Fin 2 ↦
      if u = 0 then ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]] x x'
      else ![![1 / 3, 2 / 3], ![1 / 4, 3 / 4]] x x' := by rfl

/-- Pointwise evaluation of `witnessMDPKernel`. -/
@[simp] lemma witnessMDPKernel_apply (x u x' : Fin 2) :
    witnessMDPKernel x u x' =
      if u = 0 then ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]] x x'
      else ![![1 / 3, 2 / 3], ![1 / 4, 3 / 4]] x x' := by rfl

/-- `witnessMDPKernel` is a valid MDP transition kernel on `Fin 2`. -/
theorem isMDPTransitionKernel_witnessMDPKernel : IsMDPTransitionKernel witnessMDPKernel := by
  rw [isMDPTransitionKernel_iff]
  intro u
  exact ⟨fun x x' ↦ by fin_cases u <;> fin_cases x <;> fin_cases x' <;> norm_num,
    fun x ↦ by fin_cases u <;> fin_cases x <;> norm_num [Fin.sum_univ_two]⟩

/-- One-step cost matrix on `Fin 2 × Fin 2`. -/
noncomputable def witnessCost : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![0, 3]]

/-- Definitional formula for `witnessCost`. -/
lemma witnessCost_def : witnessCost = ![![1, 2], ![0, 3]] := by rfl

/-- Pointwise evaluation of `witnessCost`. -/
@[simp] lemma witnessCost_apply (x u : Fin 2) : witnessCost x u = ![![1, 2], ![0, 3]] x u := by rfl

/-- Two-dimensional linear feature map on `Fin 2 × Fin 2`. -/
noncomputable def witnessFeatures (z : Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if z.1 = 0 then 1 else -1, if z.2 = 0 then 1 else 2]

/-- Definitional formula for `witnessFeatures`. -/
lemma witnessFeatures_def :
    witnessFeatures = fun z : Fin 2 × Fin 2 ↦
      WithLp.toLp 2 ![if z.1 = 0 then 1 else -1, if z.2 = 0 then 1 else 2] := by rfl

/-- Pointwise evaluation of `witnessFeatures`. -/
@[simp] lemma witnessFeatures_apply (z : Fin 2 × Fin 2) :
    witnessFeatures z = WithLp.toLp 2 ![if z.1 = 0 then 1 else -1, if z.2 = 0 then 1 else 2] := by
  rfl

/-- Uniform exploration distribution on `Fin 2`. -/
noncomputable def witnessExploration : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `witnessExploration`. -/
lemma witnessExploration_def : witnessExploration = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `witnessExploration`. -/
@[simp] lemma witnessExploration_apply (u : Fin 2) : witnessExploration u = 1 / 2 := by rfl

/-- `witnessExploration` is a probability distribution on `Fin 2`. -/
theorem isProbDist_witnessExploration : IsProbDist witnessExploration :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Uniform initial state distribution on `Fin 2`. -/
noncomputable def witnessInitState : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `witnessInitState`. -/
lemma witnessInitState_def : witnessInitState = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `witnessInitState`. -/
@[simp] lemma witnessInitState_apply (x : Fin 2) : witnessInitState x = 1 / 2 := by rfl

/-- `witnessInitState` is a probability distribution on `Fin 2`. -/
theorem isProbDist_witnessInitState : IsProbDist witnessInitState :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Harmonic step-size schedule $\alpha_n = 1 / (n + 1)$. -/
noncomputable def witnessStepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Definitional formula for `witnessStepSize`. -/
lemma witnessStepSize_def : witnessStepSize = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by rfl

/-- Pointwise evaluation of `witnessStepSize`. -/
@[simp] lemma witnessStepSize_apply (n : ℕ) : witnessStepSize n = 1 / ((n : ℝ) + 1) := by rfl

/-- `witnessStepSize` satisfies the Robbins--Monro conditions. -/
theorem isRobbinsMonroStepSize_witnessStepSize : IsRobbinsMonroStepSize witnessStepSize := by
  rw [witnessStepSize_def]; exact isRobbinsMonroStepSize_one_div_succ

/-- Canonical path-space probability measure for the concrete `Fin 2` witness. -/
noncomputable def witnessMeasure : Measure (ℕ → Fin 2 × Fin 2) :=
  tamedQLearningMeasure witnessMDPKernel isMDPTransitionKernel_witnessMDPKernel
    witnessCost (1 / 2) witnessFeatures witnessExploration isProbDist_witnessExploration
    (1 / 2) (by norm_num) (by norm_num) 1
    (fun _ x u ↦ witnessFeatures (x, u)) witnessStepSize 0
    witnessInitState isProbDist_witnessInitState

/-- `witnessMeasure` is a probability measure on `ℕ → Fin 2 × Fin 2`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure :=
  isProbabilityMeasure_tamedQLearningMeasure isMDPTransitionKernel_witnessMDPKernel
    witnessCost (1 / 2) witnessFeatures isProbDist_witnessExploration
    (by norm_num) (by norm_num) 1
    (fun _ x u ↦ witnessFeatures (x, u)) witnessStepSize 0 isProbDist_witnessInitState

/-- The concrete `Fin 2` witness satisfies `IsTamedQLearningProcess` with respect to
`MeasureTheory.Filtration.piLE`. -/
theorem witness_isTamedQLearningProcess :
    IsTamedQLearningProcess witnessMDPKernel witnessCost (1 / 2) witnessFeatures
      witnessExploration (1 / 2) 1 (fun _ x u ↦ witnessFeatures (x, u)) witnessStepSize
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ Fin 2 × Fin 2))
      witnessMeasure
      (trajTheta witnessCost (1 / 2) witnessFeatures
        (fun _ x u ↦ witnessFeatures (x, u)) witnessStepSize 0)
      trajState trajAction :=
  isTamedQLearningProcess_trajMeasure isMDPTransitionKernel_witnessMDPKernel
    witnessCost (1 / 2) witnessFeatures isProbDist_witnessExploration
    (by norm_num) (by norm_num) 1
    (fun _ x u ↦ witnessFeatures (x, u)) witnessStepSize 0 isProbDist_witnessInitState

end ConcreteWitness

end Papers.arxiv_2602_06146
