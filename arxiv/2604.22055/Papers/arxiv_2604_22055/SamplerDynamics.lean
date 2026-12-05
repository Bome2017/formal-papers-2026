module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22055.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Algorithm 1 (Relaxed HMC) and Algorithm 2 (Constrained HMC) Kernels

Formalizes the penalized relaxed potential and Algorithm 1 transition kernel
targeting `relaxedMeasure V ξ ε`, together with Algorithm 2 cotangent-projected
reversibility-checked RATTLE Metropolis kernel on `↥(implicitManifold ξ)`.

## Main declarations

- `Papers.arxiv_2604_22055.relaxedPotential`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_acceptProb_eq`,
  `Papers.arxiv_2604_22055.isMarkovKernel_relaxedHmcKernel`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_isReversible`,
  `Papers.arxiv_2604_22055.relaxedHmcKernel_invariant`: Algorithm 1
  Markovity, detailed balance, and invariance with respect to `relaxedMeasure V ξ ε`.
- `Papers.arxiv_2604_22055.chmcReversibleLocus`,
  `Papers.arxiv_2604_22055.chmcCheckedProposal`,
  `Papers.arxiv_2604_22055.chmcSubtypeProposal`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel`,
  `Papers.arxiv_2604_22055.chmcKernel`,
  `Papers.arxiv_2604_22055.isMarkovKernel_chmcPhaseKernel`,
  `Papers.arxiv_2604_22055.isMarkovKernel_chmcKernel`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel_acceptProb_eq`,
  `Papers.arxiv_2604_22055.chmcPhaseKernel_abort_of_not_mem`: Algorithm 2
  reversibility check, involution proposal, acceptance probability, and abort behavior.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), `\label{alg:CHMC}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
downstream theorems.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal InnerProductSpace

section Algorithm1HMCAndAlgorithm2CHMC

variable {n m : ℕ}

private lemma measurable_gradient (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (gradient U) := by
  have heq : gradient U =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ U x) :=
    funext fun _ ↦ rfl
  rw [heq]
  borelize (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

/-- Penalized relaxed potential `U_ε(x) = V(x) + ‖ξ(x)‖² / ε` targeting `relaxedMeasure V ξ ε`. -/
noncomputable def relaxedPotential (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  V x + ‖ξ x‖ ^ 2 / ε

lemma relaxedPotential_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedPotential V ξ ε x = V x + ‖ξ x‖ ^ 2 / ε := by
  rfl

@[simp]
lemma hmcBoltzmannDensity_relaxedPotential_eq (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    ProbabilityTheory.hmcBoltzmannDensity (relaxedPotential V ξ ε) = relaxedWeight V ξ ε := by
  ext x
  rw [ProbabilityTheory.hmcBoltzmannDensity_def, relaxedPotential_def, relaxedWeight_def]
  congr 2
  ring

/-- Algorithm 1: standard HMC Markov kernel targeting `relaxedMeasure V ξ ε`
with identity mass matrix, leapfrog step size `δ`, and `L` leapfrog steps, constructed directly
from `ProbabilityTheory.hmcBoltzmannKernel`. -/
noncomputable def relaxedHmcKernel (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix (Fin n) (Fin n) ℝ)
    (relaxedPotential V ξ ε) (gradient (relaxedPotential V ξ ε)) δ L

lemma relaxedHmcKernel_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (L : ℕ) :
    relaxedHmcKernel V ξ ε δ L =
      ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix (Fin n) (Fin n) ℝ)
        (relaxedPotential V ξ ε) (gradient (relaxedPotential V ξ ε)) δ L := by
  rfl

/-- Algorithm 1's phase-space Metropolis–Hastings acceptance ratio equals
`min(1, exp(-H_ε(q', p') + H_ε(q, p)))` (`\label{alg:HMC}` line 10). -/
theorem relaxedHmcKernel_acceptProb_eq (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.hmcPhaseAcceptProb (1 : Matrix (Fin n) (Fin n) ℝ)
        (ProbabilityTheory.hmcBoltzmannDensity (relaxedPotential V ξ ε)) z z' =
      min 1 (ENNReal.ofReal (Real.exp
        (-hamiltonian (relaxedPotential V ξ ε) z'.1 z'.2 +
          hamiltonian (relaxedPotential V ξ ε) z.1 z.2))) := by
  rw [ProbabilityTheory.hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb
    Matrix.PosDef.one (relaxedPotential V ξ ε),
    ProbabilityTheory.hmcHamiltonianAcceptProb_def]
  congr 3
  have hz : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ)
      (relaxedPotential V ξ ε) z = hamiltonian (relaxedPotential V ξ ε) z.1 z.2 := rfl
  have hz' : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ)
      (relaxedPotential V ξ ε) z' = hamiltonian (relaxedPotential V ξ ε) z'.1 z'.2 := rfl
  rw [hz, hz']
  ring

/-- `relaxedHmcKernel V ξ ε δ L` is a Markov kernel whenever `V` and `ξ` are measurable. -/
theorem isMarkovKernel_relaxedHmcKernel {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    IsMarkovKernel (relaxedHmcKernel V ξ ε δ L) := by
  have hU : Measurable (relaxedPotential V ξ ε) :=
    hV.add ((hξ.norm.pow_const 2).div_const ε)
  exact ProbabilityTheory.isMarkovKernel_hmcBoltzmannKernel _ hU
    (measurable_gradient (relaxedPotential V ξ ε)) δ L

/-- **Algorithm 1 detailed balance** (`.tex:186`, `.tex:1045-1046`):
`relaxedHmcKernel V ξ ε δ L` is reversible with respect to `relaxedMeasure V ξ ε`. -/
theorem relaxedHmcKernel_isReversible {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    (relaxedHmcKernel V ξ ε δ L).IsReversible (relaxedMeasure V ξ ε) := by
  have hU : Measurable (relaxedPotential V ξ ε) :=
    hV.add ((hξ.norm.pow_const 2).div_const ε)
  have hrev_unnorm := ProbabilityTheory.isReversible_hmcBoltzmannKernel Matrix.PosDef.one hU
    (measurable_gradient (relaxedPotential V ξ ε)) δ L
  rw [hmcBoltzmannDensity_relaxedPotential_eq] at hrev_unnorm
  rw [relaxedMeasure_def, normalizedDensityMeasure_def]
  exact ProbabilityTheory.isReversible_smul_measure hrev_unnorm _

/-- **Algorithm 1 stationarity** (`.tex:186`, `.tex:1045-1046`):
`relaxedMeasure V ξ ε` is invariant under `relaxedHmcKernel V ξ ε δ L`. -/
theorem relaxedHmcKernel_invariant {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε δ : ℝ) (L : ℕ)
    (hV : Measurable V) (hξ : Measurable ξ) :
    (relaxedHmcKernel V ξ ε δ L).Invariant (relaxedMeasure V ξ ε) := by
  have : IsMarkovKernel (relaxedHmcKernel V ξ ε δ L) :=
    isMarkovKernel_relaxedHmcKernel ε δ L hV hξ
  exact (relaxedHmcKernel_isReversible ε δ L hV hξ).invariant

/-- Reversibility-check domain (`\label{alg:CHMC}` line 7) for a constrained phase-space integrator
`Φ : ℝ^n × ℝ^n → ℝ^n × ℝ^n`: both `z` and `Φ(z)` lie in the cotangent bundle `T^* M`, and
running `Φ` backward via momentum flip `R ∘ Φ ∘ R` recovers `z`. -/
def chmcReversibleLocus
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
    (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
    ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z}

lemma chmcReversibleLocus_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcReversibleLocus ξ Φ =
      {z | z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
        (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
        ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z} := by
  rfl

@[simp]
lemma mem_chmcReversibleLocus_iff
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ chmcReversibleLocus ξ Φ ↔
      z.1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ z.1 z.2 = 0 ∧
      (Φ z).1 ∈ implicitManifold ξ ∧ fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0 ∧
      ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z := by
  rfl

theorem measurableSet_chmcReversibleLocus
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    MeasurableSet (chmcReversibleLocus ξ Φ) := by
  have hm_M : MeasurableSet (implicitManifold ξ) := by
    rw [implicitManifold_def]
    exact (measurableSet_singleton 0).preimage hξ
  have hm_fd : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ ξ z.1 z.2 := TauCeti.measurable_fderiv_apply ℝ ξ
  have hm_flip : Measurable
      (ProbabilityTheory.momentumFlip : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    measurable_fst.prodMk measurable_snd.neg
  have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      z.1 ∈ implicitManifold ξ} := hm_M.preimage measurable_fst
  have h2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      fderiv ℝ ξ z.1 z.2 = 0} := (measurableSet_singleton 0).preimage hm_fd
  have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      (Φ z).1 ∈ implicitManifold ξ} := hm_M.preimage (measurable_fst.comp hΦ)
  have h4 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      fderiv ℝ ξ (Φ z).1 (Φ z).2 = 0} :=
    (measurableSet_singleton 0).preimage (hm_fd.comp hΦ)
  have h5 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ProbabilityTheory.momentumFlip (Φ (ProbabilityTheory.momentumFlip (Φ z))) = z} :=
    measurableSet_eq_fun (hm_flip.comp (hΦ.comp (hm_flip.comp hΦ))) measurable_id
  simpa only [chmcReversibleLocus_def, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Reversibility-checked CHMC phase proposal (`\label{alg:CHMC}` lines 7 & 9): proposes
`momentumFlip (Φ z) = (q_L, -p_L)` when `z ∈ chmcReversibleLocus ξ Φ`, and aborts back to `z`
otherwise. -/
noncomputable def chmcCheckedProposal
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  @ite _ (z ∈ chmcReversibleLocus ξ Φ) (Classical.propDecidable _)
    (ProbabilityTheory.momentumFlip (Φ z)) z

lemma chmcCheckedProposal_def
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcCheckedProposal ξ Φ z =
      @ite _ (z ∈ chmcReversibleLocus ξ Φ) (Classical.propDecidable _)
        (ProbabilityTheory.momentumFlip (Φ z)) z := by
  rfl

private lemma momentumFlip_mem_chmcReversibleLocus_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ chmcReversibleLocus ξ Φ) :
    ProbabilityTheory.momentumFlip (Φ z) ∈ chmcReversibleLocus ξ Φ := by
  rcases hz with ⟨hzM, hzp, hΦM, hΦp, hrev⟩
  have hΦ_rev : Φ (ProbabilityTheory.momentumFlip (Φ z)) =
      ProbabilityTheory.momentumFlip z := by
    simpa [ProbabilityTheory.momentumFlip_momentumFlip] using
      congrArg ProbabilityTheory.momentumFlip hrev
  have hΦ_rev' : Φ ((Φ z).1, -(Φ z).2) = (z.1, -z.2) := hΦ_rev
  refine ⟨hΦM, ?_, ?_, ?_, ?_⟩
  · simp [ProbabilityTheory.momentumFlip_def, map_neg, hΦp]
  · change (Φ ((Φ z).1, -(Φ z).2)).1 ∈ implicitManifold ξ
    rw [hΦ_rev']
    exact hzM
  · change fderiv ℝ ξ (Φ ((Φ z).1, -(Φ z).2)).1 (Φ ((Φ z).1, -(Φ z).2)).2 = 0
    rw [hΦ_rev', map_neg, hzp, neg_zero]
  · simp [hΦ_rev]

theorem chmcCheckedProposal_involutive
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Function.Involutive (chmcCheckedProposal ξ Φ) := by
  intro z
  by_cases hz : z ∈ chmcReversibleLocus ξ Φ
  · have hz' : ProbabilityTheory.momentumFlip (Φ z) ∈ chmcReversibleLocus ξ Φ :=
      momentumFlip_mem_chmcReversibleLocus_of_mem hz
    have h1 : chmcCheckedProposal ξ Φ z = ProbabilityTheory.momentumFlip (Φ z) := by
      rw [chmcCheckedProposal_def, ite_eq_left hz]
    rw [h1, chmcCheckedProposal_def, ite_eq_left hz']
    exact hz.2.2.2.2
  · have h1 : chmcCheckedProposal ξ Φ z = z := by
      rw [chmcCheckedProposal_def, ite_eq_right hz]
    rw [h1, h1]

theorem measurable_chmcCheckedProposal
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    Measurable (chmcCheckedProposal ξ Φ) := by
  classical
  have hm_flip : Measurable
      (ProbabilityTheory.momentumFlip : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    measurable_fst.prodMk measurable_snd.neg
  have heq : chmcCheckedProposal ξ Φ =
      (chmcReversibleLocus ξ Φ).piecewise (ProbabilityTheory.momentumFlip ∘ Φ) id := by
    funext z
    by_cases hz : z ∈ chmcReversibleLocus ξ Φ
    · simp only [chmcCheckedProposal_def, ite_eq_left hz, Set.piecewise, Function.comp_apply]
    · simp only [chmcCheckedProposal_def, ite_eq_right hz, Set.piecewise, id_eq]
  rw [heq]
  exact Measurable.piecewise (measurableSet_chmcReversibleLocus hξ hΦ) (hm_flip.comp hΦ)
    measurable_id

/-- Subtype-valued reversibility-checked CHMC phase proposal on `↥(implicitManifold ξ) × ℝ^n`. -/
noncomputable def chmcSubtypeProposal
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :
    ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ then
    (⟨(Φ (z.1.1, z.2)).1, h.2.2.1⟩, -(Φ (z.1.1, z.2)).2)
  else z

lemma chmcSubtypeProposal_coe
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :
    ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) =
      chmcCheckedProposal ξ Φ (z.1.1, z.2) := by
  classical
  by_cases h : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ
  · simp [chmcSubtypeProposal, chmcCheckedProposal_def, h, ProbabilityTheory.momentumFlip_def]
  · simp [chmcSubtypeProposal, chmcCheckedProposal_def, h]

theorem chmcSubtypeProposal_involutive
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Function.Involutive (chmcSubtypeProposal ξ Φ) := by
  intro z
  have hcoe : ((chmcSubtypeProposal ξ Φ (chmcSubtypeProposal ξ Φ z)).1.1,
      (chmcSubtypeProposal ξ Φ (chmcSubtypeProposal ξ Φ z)).2) = (z.1.1, z.2) := by
    rw [chmcSubtypeProposal_coe, chmcSubtypeProposal_coe]
    exact chmcCheckedProposal_involutive ξ Φ (z.1.1, z.2)
  exact Prod.ext
    (Subtype.ext (congrArg
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1) hcoe))
    (congrArg (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2) hcoe)

theorem measurable_chmcSubtypeProposal
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    Measurable (chmcSubtypeProposal ξ Φ) := by
  have hm_coe : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      chmcCheckedProposal ξ Φ (z.1.1, z.2) :=
    (measurable_chmcCheckedProposal hξ hΦ).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      measurable_snd)
  have hfst_val : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).1.1 := by
    have heq : (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        (chmcSubtypeProposal ξ Φ z).1.1) =
        fun z ↦ (chmcCheckedProposal ξ Φ (z.1.1, z.2)).1 :=
      funext fun z ↦ congrArg
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1)
        (chmcSubtypeProposal_coe ξ Φ z)
    rw [heq]
    exact measurable_fst.comp hm_coe
  have hfst : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).1 :=
    hfst_val.subtype_mk
  have hsnd : Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (chmcSubtypeProposal ξ Φ z).2 := by
    have heq : (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
        (chmcSubtypeProposal ξ Φ z).2) =
        fun z ↦ (chmcCheckedProposal ξ Φ (z.1.1, z.2)).2 :=
      funext fun z ↦ congrArg
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2)
        (chmcSubtypeProposal_coe ξ Φ z)
    rw [heq]
    exact measurable_snd.comp hm_coe
  exact hfst.prodMk hsnd

/-- Phase-space CHMC Metropolis kernel on `↥(implicitManifold ξ) × ℝ^n` (`\label{alg:CHMC}`
lines 7–11), built via `ProbabilityTheory.involutionMetropolisKernel`. -/
noncomputable def chmcPhaseKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Kernel (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n))
      (↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.involutionMetropolisKernel (chmcSubtypeProposal ξ Φ)
    (fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2))

lemma chmcPhaseKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcPhaseKernel V ξ Φ =
      ProbabilityTheory.involutionMetropolisKernel (chmcSubtypeProposal ξ Φ)
        (fun z ↦ ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
          (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)) := by
  rfl

theorem measurable_chmcProj
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measurable fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      (z.1, momentumProj ξ z.1.1 z.2) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ momentumProj ξ p.1 p.2
  let f : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z ↦ (z.1.1, z.2)
  have hg : Measurable g := measurable_momentumProj_apply ξ
  have hf : Measurable f := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  exact measurable_fst.prodMk (hg.comp hf)

/-- Algorithm 2: full Constrained Hamiltonian Monte Carlo transition kernel
on `↥(implicitManifold ξ)` drawing `p̃ ~ 𝒩(0, I_n)`, projecting `p₀ = momentumProj ξ q p̃`,
running `chmcPhaseKernel V ξ Φ`, and marginalizing out momentum. -/
noncomputable def chmcKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)) :=
  ProbabilityTheory.marginalAuxKernel
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
    ((chmcPhaseKernel V ξ Φ).comp
      (Kernel.deterministic _ (measurable_chmcProj ξ)))

lemma chmcKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chmcKernel V ξ Φ =
      ProbabilityTheory.marginalAuxKernel
        (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
        ((chmcPhaseKernel V ξ Φ).comp
          (Kernel.deterministic _ (measurable_chmcProj ξ))) := by
  rfl

theorem isMarkovKernel_chmcPhaseKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    IsMarkovKernel (chmcPhaseKernel V ξ Φ) := by
  have hdens : Measurable (fun z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
      ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
        (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)) :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  exact ProbabilityTheory.isMarkovKernel_involutionMetropolisKernel
    (measurable_chmcSubtypeProposal hξ hΦ) hdens

/-- Algorithm 2's `chmcKernel V ξ Φ` is a Markov kernel on `↥(implicitManifold ξ)` whenever
`V`, `ξ`, and the RATTLE map `Φ` are measurable. -/
theorem isMarkovKernel_chmcKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ) :
    IsMarkovKernel (chmcKernel V ξ Φ) := by
  have : IsMarkovKernel (chmcPhaseKernel V ξ Φ) := isMarkovKernel_chmcPhaseKernel hV hξ hΦ
  rw [chmcKernel_def]
  exact ProbabilityTheory.isMarkovKernel_marginalAuxKernel _ _

/-- On `chmcReversibleLocus ξ Φ`, Algorithm 2's Metropolis–Hastings acceptance probability reduces
to `min(1, exp(-H(q', p') + H(q₀, p₀)))` (`\label{alg:CHMC}` line 10). -/
theorem chmcPhaseKernel_acceptProb_eq
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)}
    (hz : (z.1.1, z.2) ∈ chmcReversibleLocus ξ Φ) :
    ProbabilityTheory.targetRatioAcceptProb
        (fun w : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) ↦
          ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
            (ProbabilityTheory.hmcBoltzmannDensity V) (w.1.1, w.2))
        z (chmcSubtypeProposal ξ Φ z) =
      min 1 (ENNReal.ofReal (Real.exp
        (-hamiltonian V (Φ (z.1.1, z.2)).1 (-(Φ (z.1.1, z.2)).2) +
          hamiltonian V z.1.1 z.2))) := by
  have hcoe : ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) =
      ProbabilityTheory.momentumFlip (Φ (z.1.1, z.2)) := by
    rw [chmcSubtypeProposal_coe, chmcCheckedProposal_def, ite_eq_left hz]
  change ProbabilityTheory.hmcPhaseAcceptProb (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (z.1.1, z.2)
      ((chmcSubtypeProposal ξ Φ z).1.1, (chmcSubtypeProposal ξ Φ z).2) = _
  rw [hcoe, ProbabilityTheory.hmcPhaseAcceptProb_hmcBoltzmannDensity_eq_hmcHamiltonianAcceptProb
    Matrix.PosDef.one V, ProbabilityTheory.hmcHamiltonianAcceptProb_def,
    ProbabilityTheory.momentumFlip_def]
  congr 3
  have hz1 : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ) V
      (z.1.1, z.2) = hamiltonian V z.1.1 z.2 := rfl
  have hz2 : ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ) V
      ((Φ (z.1.1, z.2)).1, -(Φ (z.1.1, z.2)).2) =
      hamiltonian V (Φ (z.1.1, z.2)).1 (-(Φ (z.1.1, z.2)).2) := rfl
  rw [hz1, hz2]
  ring

/-- When `(q, momentumProj ξ q p̃)` fails the reversibility check (`∉ chmcReversibleLocus ξ Φ`),
`chmcPhaseKernel` aborts the trajectory and remains at `(q, momentumProj ξ q p̃)` with
probability `1` (`\label{alg:CHMC}` line 7). -/
theorem chmcPhaseKernel_abort_of_not_mem
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) (hΦ : Measurable Φ)
    {z : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n)}
    (hz : (z.1.1, z.2) ∉ chmcReversibleLocus ξ Φ) :
    chmcPhaseKernel V ξ Φ z = Measure.dirac z := by
  let ρ : ↥(implicitManifold ξ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦
    ProbabilityTheory.hmcPhaseDensity (1 : Matrix (Fin n) (Fin n) ℝ)
      (ProbabilityTheory.hmcBoltzmannDensity V) (w.1.1, w.2)
  have hdens : Measurable ρ :=
    (ProbabilityTheory.measurable_hmcPhaseDensity _
      (ProbabilityTheory.measurable_hmcBoltzmannDensity hV)).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hprop : chmcSubtypeProposal ξ Φ z = z := by
    classical
    simp [chmcSubtypeProposal, hz]
  have hz_top : ρ z ≠ ⊤ :=
    ProbabilityTheory.hmcPhaseDensity_ne_top _
      (ProbabilityTheory.hmcBoltzmannDensity_ne_top _ _)
  rw [chmcPhaseKernel_def,
    ProbabilityTheory.involutionMetropolisKernel_apply (measurable_chmcSubtypeProposal hξ hΦ)
      hdens z,
    hprop, ProbabilityTheory.targetRatioAcceptProb_self hz_top]
  simp

end Algorithm1HMCAndAlgorithm2CHMC

end Papers.arxiv_2604_22055
