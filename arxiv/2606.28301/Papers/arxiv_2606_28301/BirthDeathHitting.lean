module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.BalancedAOAR
public import Papers.arxiv_2606_28301.MomentumLift
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Depth Processes, Subharmonic Hitting Bounds, and Reflecting Birth-Death Chains

Formalization of the depth processes and first-leaf hitting times (`def:depth_process`),
a finite-state subharmonic lower bound `meanSetHittingTime_ge_of_subharmonic` and closed-subset
variants complementing `Kernel.meanSetHittingTime_le_of_superharmonic`, the exact and
`Θ_c(n^2)` hitting-time analysis of the biased reflecting birth-death walk
(`lem:biased_reflecting_walk_hitting`), and the quadratic lower/upper hitting bounds for
near-balanced no-momentum unit-step chains (`prop:no_momentum_near_balance_quadratic`).

## Main declarations

- `Papers.«arxiv-2606.28301».leafTargetSet`, `Papers.«arxiv-2606.28301».liftedLeafTargetSet`,
  `Papers.«arxiv-2606.28301».depthProcess`, `Papers.«arxiv-2606.28301».liftedDepthProcess`,
  `Papers.«arxiv-2606.28301».meanLeafHittingTime`,
  `Papers.«arxiv-2606.28301».liftedMeanLeafHittingTime`: depth processes and expected leaf
  hitting times on `MaskedState n V` and `LiftedState n V`.
- `Papers.«arxiv-2606.28301».meanSetHittingTime_ge_of_subharmonic_of_bounded`,
  `Papers.«arxiv-2606.28301».meanSetHittingTime_ge_of_subharmonic`,
  `Papers.«arxiv-2606.28301».meanSetHittingTime_ge_of_subharmonic_on_closed`,
  `Papers.«arxiv-2606.28301».meanSetHittingTime_le_of_superharmonic_on_closed`: subharmonic lower
  and superharmonic upper bounds for mean set hitting times on finite and closed subsets.
- `Papers.«arxiv-2606.28301».biasedReflectingWalk`,
  `Papers.«arxiv-2606.28301».biasedWalkHittingVal`,
  `Papers.«arxiv-2606.28301».biasedReflectingWalk_meanSetHittingTime_eq`,
  `Papers.«arxiv-2606.28301».biasedReflectingWalk_meanSetHittingTime_theta`: closed-form and
  `Θ_c(n^2)` hitting times for the biased reflecting birth-death walk.
- `Papers.«arxiv-2606.28301».no_momentum_near_balance_sandwich`,
  `Papers.«arxiv-2606.28301».no_momentum_near_balance_quadratic`,
  `Papers.«arxiv-2606.28301».no_momentum_near_balance_quadratic_of_ge`: `Θ_c(n^2)` leaf hitting
  times for unit-step no-momentum depth processes under directional near-balance.

## Source correspondence

From `appendix/momentum_balanced_aoar_vgb.tex`
(`arXiv:2606.28301v1`):
- `\label{def:depth_process}`: `leafTargetSet`, `liftedLeafTargetSet`, `depthProcess`,
  `liftedDepthProcess`, `meanLeafHittingTime`, `liftedMeanLeafHittingTime`.
- `\label{lem:biased_reflecting_walk_hitting}`: `biasedReflectingWalk`, `biasedWalkHittingVal`,
  `biasedReflectingWalk_meanSetHittingTime_eq`,
  `biasedReflectingWalk_meanSetHittingTime_zero_half`,
  `biasedReflectingWalk_meanSetHittingTime_zero_ne_half`,
  `biasedReflectingWalk_meanSetHittingTime_theta`,
  `biasedReflectingWalk_meanSetHittingTime_theta_asymptotic`.
- `\label{prop:no_momentum_near_balance_quadratic}`: `no_momentum_near_balance_sandwich`,
  `no_momentum_near_balance_quadratic`, `no_momentum_near_balance_quadratic_of_ge`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### 1. Depth Processes and First-Leaf Hitting Times (`def:depth_process`) -/

section DepthProcess

/-- Target set `{z | depth z = n}` of fully revealed leaves in `MaskedState n V`. -/
def leafTargetSet (n : ℕ) (V : Type*) : Set (MaskedState n V) :=
  {z | depth z = n}

theorem leafTargetSet_def (n : ℕ) (V : Type*) :
    leafTargetSet n V = {z : MaskedState n V | depth z = n} := by rfl

@[simp] theorem mem_leafTargetSet_iff {n : ℕ} {V : Type*} {z : MaskedState n V} :
    z ∈ leafTargetSet n V ↔ depth z = n := by rfl

theorem mem_leafTargetSet_iff_isLeaf {n : ℕ} {V : Type*} {z : MaskedState n V} :
    z ∈ leafTargetSet n V ↔ isLeaf z :=
  depth_eq_iff_isLeaf

theorem measurableSet_leafTargetSet {n : ℕ} {V : Type*} [Finite V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] :
    MeasurableSet (leafTargetSet n V) :=
  (Set.toFinite _).measurableSet

/-- Target set `{p | depth p.1 = n}` of lifted leaf configurations in `LiftedState n V`. -/
def liftedLeafTargetSet (n : ℕ) (V : Type*) : Set (LiftedState n V) :=
  {p | depth p.1 = n}

theorem liftedLeafTargetSet_def (n : ℕ) (V : Type*) :
    liftedLeafTargetSet n V = {p : LiftedState n V | depth p.1 = n} := by rfl

@[simp] theorem mem_liftedLeafTargetSet_iff {n : ℕ} {V : Type*} {p : LiftedState n V} :
    p ∈ liftedLeafTargetSet n V ↔ depth p.1 = n := by rfl

theorem measurableSet_liftedLeafTargetSet {n : ℕ} {V : Type*} [Finite V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] :
    MeasurableSet (liftedLeafTargetSet n V) :=
  (Set.toFinite _).measurableSet

/-- Depth process `τ_t = k(Z_t)` along a masked-state trajectory `ω : ℕ → MaskedState n V`. -/
def depthProcess {n : ℕ} {V : Type*} (ω : ℕ → MaskedState n V) (t : ℕ) : ℕ :=
  depth (ω t)

theorem depthProcess_def {n : ℕ} {V : Type*} (ω : ℕ → MaskedState n V) (t : ℕ) :
    depthProcess ω t = depth (ω t) := by rfl

@[simp] theorem depthProcess_apply {n : ℕ} {V : Type*} (ω : ℕ → MaskedState n V) (t : ℕ) :
    depthProcess ω t = depth (ω t) := by rfl

/-- Lifted depth process `τ_t = k(Z_t)` along a lifted trajectory `ω : ℕ → LiftedState n V`. -/
def liftedDepthProcess {n : ℕ} {V : Type*} (ω : ℕ → LiftedState n V) (t : ℕ) : ℕ :=
  depth (ω t).1

theorem liftedDepthProcess_def {n : ℕ} {V : Type*} (ω : ℕ → LiftedState n V) (t : ℕ) :
    liftedDepthProcess ω t = depth (ω t).1 := by rfl

@[simp] theorem liftedDepthProcess_apply {n : ℕ} {V : Type*} (ω : ℕ → LiftedState n V) (t : ℕ) :
    liftedDepthProcess ω t = depth (ω t).1 := by rfl

theorem hittingAfter_depthProcess_eq {n : ℕ} {V : Type*} (ω : ℕ → MaskedState n V) :
    hittingAfter (fun t (w : ℕ → MaskedState n V) ↦ depthProcess w t) {n} 0 ω =
      hittingAfter (fun t (w : ℕ → MaskedState n V) ↦ w t) (leafTargetSet n V) 0 ω := by
  rfl

theorem hittingAfter_liftedDepthProcess_eq {n : ℕ} {V : Type*} (ω : ℕ → LiftedState n V) :
    hittingAfter (fun t (w : ℕ → LiftedState n V) ↦ liftedDepthProcess w t) {n} 0 ω =
      hittingAfter (fun t (w : ℕ → LiftedState n V) ↦ w t) (liftedLeafTargetSet n V) 0 ω := by
  rfl

/-- Mean first-leaf hitting time `𝔼_z[T_n]` for a Markov kernel `K` on `MaskedState n V`. -/
noncomputable def meanLeafHittingTime {n : ℕ} {V : Type*} [MeasurableSpace (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (z : MaskedState n V) : ℝ≥0∞ :=
  K.meanSetHittingTime (leafTargetSet n V) z

theorem meanLeafHittingTime_def {n : ℕ} {V : Type*} [MeasurableSpace (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (z : MaskedState n V) :
    meanLeafHittingTime K z = K.meanSetHittingTime (leafTargetSet n V) z := by rfl

/-- Mean first-leaf hitting time `𝔼_p[T_n^{Mo}]` for a lifted Markov kernel `K̃` on
`LiftedState n V`. -/
noncomputable def liftedMeanLeafHittingTime {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)]
    (Ktilde : Kernel (LiftedState n V) (LiftedState n V)) [IsMarkovKernel Ktilde]
    (p : LiftedState n V) : ℝ≥0∞ :=
  Ktilde.meanSetHittingTime (liftedLeafTargetSet n V) p

theorem liftedMeanLeafHittingTime_def {n : ℕ} {V : Type*}
    [MeasurableSpace (MaskedState n V)]
    (Ktilde : Kernel (LiftedState n V) (LiftedState n V)) [IsMarkovKernel Ktilde]
    (p : LiftedState n V) :
    liftedMeanLeafHittingTime Ktilde p =
      Ktilde.meanSetHittingTime (liftedLeafTargetSet n V) p := by rfl

end DepthProcess

/-! ### 2. Subharmonic Lower Bounds and Closed-Subset Hitting Bounds -/

section SubharmonicBounds

private noncomputable def subharmonicTruncated {S : Type*} (A : Set S) (g : S → ℝ≥0∞)
    (n : ℕ) (ω : ℕ → S) : ℝ≥0∞ :=
  min (ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) A 0 ω)) (n : ℝ≥0∞) +
    {ω : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω}.indicator
      (fun ω ↦ g (ω n)) ω

private lemma measurable_min_hittingAfter {S : Type*} [MeasurableSpace S]
    {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun ω : ℕ → S ↦
      min (ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) A 0 ω)) (n : ℝ≥0∞) := by
  have hm : Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) := measurable_of_countable _
  have hτ : Measurable (hittingAfter (fun k (ω : ℕ → S) ↦ ω k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  exact (hm.comp hτ).min measurable_const

private lemma measurable_subharmonicTruncated {S : Type*} [MeasurableSpace S]
    {A : Set S} (hA : MeasurableSet A) {g : S → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (subharmonicTruncated A g n) := by
  have hτ : Measurable (hittingAfter (fun k (ω : ℕ → S) ↦ ω k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hev : MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} :=
    (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ
  exact (measurable_min_hittingAfter hA n).add ((hg.comp (measurable_pi_apply n)).indicator hev)

private lemma hittingAfter_zero_eq_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    hittingAfter (fun n ω ↦ ω n) A 0 ω = hittingAfter (fun n ω ↦ ω n) A 1 ω := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  constructor
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA hω
    · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    exact ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩

private lemma lintegral_subharmonicTruncated_zero {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) {g : S → ℝ≥0∞} (hg : Measurable g)
    (x : S) :
    ∫⁻ ω, subharmonicTruncated A g 0 ω ∂markovChainLaw (Measure.dirac x) κ = g x := by
  have h0 : ∀ ω : ℕ → S, subharmonicTruncated A g 0 ω = g (ω 0) := fun ω ↦ by
    have hmem : ω ∈ {ω : ℕ → S |
        ((0 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} := by simp
    dsimp only [subharmonicTruncated]
    rw [Nat.cast_zero, min_eq_right zero_le, zero_add, Set.indicator_of_mem hmem]
  simp_rw [h0]
  rw [← MeasureTheory.lintegral_map hg (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
    lintegral_dirac' x hg]

private lemma lintegral_subharmonicTruncated_succ_of_mem {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (g : S → ℝ≥0∞) (n : ℕ) {x : S} (hx : x ∈ A) :
    ∫⁻ ω, subharmonicTruncated A g (n + 1) ω ∂markovChainLaw (Measure.dirac x) κ = 0 := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      subharmonicTruncated A g (n + 1) ω = 0 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hA hx] with ω hω
    have h0 : hittingAfter (fun k ω ↦ ω k) A 0 ω = 0 :=
      le_bot_iff.mp (hittingAfter_le_of_mem le_rfl hω)
    have hnot : ω ∉ {ω : ℕ → S |
        ((n + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} := by simp [h0]
    dsimp only [subharmonicTruncated]
    have hcoe : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
    rw [Set.indicator_of_notMem hnot, h0, hcoe]
    simp
  simpa using lintegral_congr_ae hae

private lemma lintegral_subharmonicTruncated_succ_of_notMem {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) (n : ℕ) {x : S} (hx : x ∉ A) :
    ∫⁻ ω, subharmonicTruncated A g (n + 1) ω ∂markovChainLaw (Measure.dirac x) κ =
      1 + ∫⁻ y, (∫⁻ ω, subharmonicTruncated A g n ω ∂markovChainLaw (Measure.dirac y) κ)
        ∂(κ x) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      subharmonicTruncated A g (n + 1) ω =
        1 + subharmonicTruncated A g n ((shift S)^[1] ω) := by
    have hnot0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∉ A := by
      simpa using κ.ae_eval_zero_mem_of_mem hA.compl hx
    filter_upwards [hnot0] with ω hω
    set t : WithTop ℕ := hittingAfter (fun k ω ↦ ω k) A 0 (shift S ω)
    have hτ : hittingAfter (fun k ω ↦ ω k) A 0 ω = 1 + t := by
      rw [hittingAfter_zero_eq_one_of_notMem hω, Kernel.hittingAfter_one_eq_one_add_shift]
    have hle_iff : (((n + 1 : ℕ) : WithTop ℕ) ≤ 1 + t) ↔ ((n : WithTop ℕ) ≤ t) := by
      induction t using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        exact WithTop.coe_le_coe.trans
          ((show n + 1 ≤ 1 + k ↔ n ≤ k by omega).trans WithTop.coe_le_coe.symm)
    have hmin_eq : min (ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) A 0 ω))
        ((n + 1 : ℕ) : ℝ≥0∞) = 1 + min (ENat.toENNReal t) (n : ℝ≥0∞) := by
      have h1t : ENat.toENNReal ((1 : WithTop ℕ) + t) = 1 + ENat.toENNReal t :=
        (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
      rw [hτ, h1t, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ≥0∞) 1]
      rcases le_total (ENat.toENNReal t) (n : ℝ≥0∞) with htn | hnt
      · rw [min_eq_left htn, min_eq_left (add_le_add_right htn 1)]
      · rw [min_eq_right hnt, min_eq_right (add_le_add_right hnt 1)]
    have hind_eq : {ω' : ℕ → S |
          ((n + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω'}.indicator
            (fun ω' ↦ g (ω' (n + 1))) ω =
        {ω' : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω'}.indicator
          (fun ω' ↦ g (ω' n)) (shift S ω) := by
      have hmem_iff : ω ∈ {ω' : ℕ → S |
            ((n + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω'} ↔
          (n : WithTop ℕ) ≤ t := by
        simpa only [Set.mem_ofPred_eq, hτ] using hle_iff
      by_cases h : (n : WithTop ℕ) ≤ t
      · rw [Set.indicator_of_mem (hmem_iff.mpr h), Set.indicator_of_mem h, shift_apply]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp h), Set.indicator_of_notMem h]
    rw [Function.iterate_one]
    dsimp only [subharmonicTruncated]
    rw [hmin_eq, hind_eq, add_assoc]
  have hmeas := measurable_subharmonicTruncated hA hg n
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
    measure_univ, mul_one, ← MeasureTheory.lintegral_map hmeas (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hmeas.aemeasurable]
  exact congrArg (1 + ·) (lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply])

/-- **Bounded subharmonic lower bound for `meanSetHittingTime`.** If `g : S → ℝ≥0∞` is measurable,
uniformly bounded by `M ≠ ⊤`, vanishes on `A`, and satisfies `g y ≤ 1 + ∫⁻ z, g z ∂(κ y)` outside
`A`, and the chain started at `x` enters `A` almost surely, then `g x ≤ κ.meanSetHittingTime A x`.
-/
theorem meanSetHittingTime_ge_of_subharmonic_of_bounded {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbdd : ∀ y, g y ≤ M)
    (hzero : ∀ y ∈ A, g y = 0) (hstep : ∀ y ∉ A, g y ≤ 1 + ∫⁻ z, g z ∂(κ y)) {x : S}
    (hhit : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      hittingAfter (fun n ω ↦ ω n) A 0 ω ≠ ⊤) :
    g x ≤ κ.meanSetHittingTime A x := by
  have hbellman : ∀ (n : ℕ) (z : S),
      g z ≤ ∫⁻ ω, subharmonicTruncated A g n ω ∂markovChainLaw (Measure.dirac z) κ := by
    intro n z
    induction n generalizing z with
    | zero => exact (lintegral_subharmonicTruncated_zero κ A hg z).ge
    | succ n ih =>
      by_cases hz : z ∈ A
      · rw [lintegral_subharmonicTruncated_succ_of_mem κ hA g n hz, hzero z hz]
      · rw [lintegral_subharmonicTruncated_succ_of_notMem κ hA hg n hz]
        exact (hstep z hz).trans (add_le_add_right (lintegral_mono ih) 1)
  set P := markovChainLaw (Measure.dirac x) κ
  set τ : (ℕ → S) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) A 0
  have hτ : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  let E : ℕ → Set (ℕ → S) := fun n ↦ {ω | (n : WithTop ℕ) ≤ τ ω}
  have hEm : ∀ n, MeasurableSet (E n) :=
    fun n ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ
  have hbound : ∀ n : ℕ, g x ≤ κ.meanSetHittingTime A x + M * P (E n) := fun n ↦ by
    refine (hbellman n x).trans ?_
    have hmin_meas : Measurable fun ω : ℕ → S ↦ min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) :=
      measurable_min_hittingAfter hA n
    change ∫⁻ ω, (min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) +
        (E n).indicator (fun ω ↦ g (ω n)) ω) ∂P ≤ _
    rw [lintegral_add_left hmin_meas, Kernel.meanSetHittingTime_def]
    refine add_le_add (lintegral_mono fun ω ↦ min_le_left _ _) ?_
    calc ∫⁻ ω, (E n).indicator (fun ω ↦ g (ω n)) ω ∂P
        ≤ ∫⁻ ω, (E n).indicator (fun _ ↦ M) ω ∂P :=
          lintegral_mono fun ω ↦ Set.indicator_le_indicator (hbdd (ω n))
      _ = M * P (E n) := lintegral_indicator_const (hEm n) M
  have hInter : (⋂ n : ℕ, E n) = {ω | ¬ τ ω ≠ ⊤} := by
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, not_not]
    induction τ ω using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      simp only [WithTop.coe_ne_top, iff_false, not_forall, not_le]
      exact ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩
  have hnull : P (⋂ n : ℕ, E n) = 0 := by
    rw [hInter]
    exact ae_iff.mp hhit
  have hE_anti : Antitone E := fun i j hij ω hω ↦ le_trans (WithTop.coe_le_coe.mpr hij) hω
  have htend : Filter.Tendsto (fun n ↦ κ.meanSetHittingTime A x + M * P (E n))
      Filter.atTop (nhds (κ.meanSetHittingTime A x)) := by
    have hP := tendsto_measure_iInter_atTop (fun n ↦ (hEm n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P (E 0)⟩
    rw [hnull] at hP
    have hMP : Filter.Tendsto (fun n ↦ M * P (E n)) Filter.atTop (nhds (M * 0)) :=
      ENNReal.Tendsto.const_mul hP (Or.inr hM)
    rw [mul_zero] at hMP
    simpa only [add_zero] using tendsto_const_nhds.add hMP
  exact ge_of_tendsto' htend hbound

/-- **Finite-state subharmonic lower bound for `meanSetHittingTime`.** On a finite state space `S`
where `A` is accessible with positive probability from every state, any finite-valued subharmonic
function `g` vanishing on `A` satisfies `g x ≤ κ.meanSetHittingTime A x`. -/
theorem meanSetHittingTime_ge_of_subharmonic {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S}
    {g : S → ℝ≥0∞} (hfin : ∀ y, g y ≠ ⊤) (hzero : ∀ y ∈ A, g y = 0)
    (hstep : ∀ y ∉ A, g y ≤ 1 + ∫⁻ z, g z ∂(κ y))
    (hreach : ∀ y, ∃ m, 0 < (κ ^ m) y A) (x : S) :
    g x ≤ κ.meanSetHittingTime A x := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max g
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  exact meanSetHittingTime_ge_of_subharmonic_of_bounded κ hA (measurable_of_countable g)
    (hfin x₀) hx₀ hzero hstep (κ.ae_hittingAfter_ne_top_of_finite hA hreach (Measure.dirac x))

private lemma lintegral_eq_of_isClosedSet {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {s : Set S} (hclosed : κ.IsClosedSet s) {y : S} (hys : y ∈ s)
    (g g' : S → ℝ≥0∞) (heq : ∀ z ∈ s, g' z = g z) :
    ∫⁻ z, g' z ∂(κ y) = ∫⁻ z, g z ∂(κ y) := by
  have hae : ∀ᵐ z ∂(κ y), g' z = g z := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) ((Kernel.isClosedSet_def κ s).mp hclosed y hys)
    intro hzs
    exact hz (heq z hzs)
  exact lintegral_congr_ae hae

/-- **Closed-subset superharmonic upper bound.** If `s` is closed under `κ` and `g` satisfies
`1 + ∫⁻ y, g y ∂(κ x) ≤ g x` for all `x ∈ s \ A`, then `κ.meanSetHittingTime A x ≤ g x` for all
`x ∈ s`. -/
theorem meanSetHittingTime_le_of_superharmonic_on_closed {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {s A : Set S} (hclosed : κ.IsClosedSet s) {g : S → ℝ≥0∞}
    (hstep : ∀ x ∈ s, x ∉ A → 1 + ∫⁻ y, g y ∂(κ x) ≤ g x) {x : S} (hx : x ∈ s) :
    κ.meanSetHittingTime A x ≤ g x := by
  classical
  let g' : S → ℝ≥0∞ := fun y ↦ if y ∈ s then g y else ⊤
  have hstep' : ∀ y ∉ A, 1 + ∫⁻ z, g' z ∂(κ y) ≤ g' y := fun y hyA ↦ by
    by_cases hys : y ∈ s
    · simp only [g', hys, ↓reduceIte]
      rw [lintegral_eq_of_isClosedSet κ hclosed hys g g'
        (fun z hzs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hzs h)]
      exact hstep y hys hyA
    · simp [g', hys]
  have hle := κ.meanSetHittingTime_le_of_superharmonic (Set.toFinite A).measurableSet
    (measurable_of_countable g') hstep' x
  simpa [g', hx] using hle

/-- **Closed-subset subharmonic lower bound.** If `s` is finite and closed under `κ`, `A` is
accessible from every `y ∈ s`, and `g` is finite, vanishes on `s ∩ A`, and satisfies
`g y ≤ 1 + ∫⁻ z, g z ∂(κ y)` on `s \ A`, then `g x ≤ κ.meanSetHittingTime A x` for all `x ∈ s`.
-/
theorem meanSetHittingTime_ge_of_subharmonic_on_closed {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {s A : Set S} (hclosed : κ.IsClosedSet s) {g : S → ℝ≥0∞} (hfin : ∀ y ∈ s, g y ≠ ⊤)
    (hzero : ∀ y ∈ s, y ∈ A → g y = 0)
    (hstep : ∀ y ∈ s, y ∉ A → g y ≤ 1 + ∫⁻ z, g z ∂(κ y))
    (hreach : ∀ y ∈ s, ∃ m, 0 < (κ ^ m) y A) {x : S} (hx : x ∈ s) :
    g x ≤ κ.meanSetHittingTime A x := by
  classical
  let g' : S → ℝ≥0∞ := fun y ↦ if y ∈ s then g y else 0
  have hfin' : ∀ y, g' y ≠ ⊤ := fun y ↦ by
    by_cases hys : y ∈ s
    · simpa [g', hys] using hfin y hys
    · simp [g', hys]
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max g'
  have hzero' : ∀ y ∈ A, g' y = 0 := fun y hyA ↦ by
    by_cases hys : y ∈ s
    · simpa [g', hys] using hzero y hys hyA
    · simp [g', hys]
  have hstep' : ∀ y ∉ A, g' y ≤ 1 + ∫⁻ z, g' z ∂(κ y) := fun y hyA ↦ by
    by_cases hys : y ∈ s
    · simp only [g', hys, ↓reduceIte]
      rw [lintegral_eq_of_isClosedSet κ hclosed hys g g'
        (fun z hzs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hzs h)]
      exact hstep y hys hyA
    · simp [g', hys]
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have : IsMarkovKernel (κ.subtype hs) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed
  have hreach_sub : ∀ y : s, ∃ m, 0 < ((κ.subtype hs) ^ m) y (Subtype.val ⁻¹' A) := fun y ↦ by
    obtain ⟨m, hm⟩ := hreach y.1 y.2
    refine ⟨m, ?_⟩
    rw [Kernel.subtype_pow_apply κ hs hclosed m y (Subtype.val ⁻¹' A)]
    have hsplit : (κ ^ m) y.1 A ≤
        (κ ^ m) y.1 ((Subtype.val : s → S) '' ((Subtype.val : s → S) ⁻¹' A)) +
          (κ ^ m) y.1 sᶜ := by
      refine (measure_mono (fun z hz ↦ ?_)).trans (measure_union_le _ _)
      by_cases hzs : z ∈ s
      · exact Or.inl ⟨⟨z, hzs⟩, hz, rfl⟩
      · exact Or.inr hzs
    rw [Kernel.pow_apply_compl_eq_zero κ hs hclosed m y.2, add_zero] at hsplit
    exact lt_of_lt_of_le hm hsplit
  have hhit_sub := (κ.subtype hs).ae_hittingAfter_ne_top_of_finite
    (hA.preimage measurable_subtype_coe) hreach_sub (Measure.dirac ⟨x, hx⟩)
  have hmap := Kernel.map_hittingAfter_markovChainLaw_subtype κ hs (Measure.dirac ⟨x, hx⟩) hA 0
  rw [Measure.map_dirac' measurable_subtype_coe ⟨x, hx⟩] at hmap
  have hhit : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      hittingAfter (fun n ω ↦ ω n) A 0 ω ≠ ⊤ := by
    have hτ : Measurable (hittingAfter (fun n (ω : ℕ → S) ↦ ω n) A 0) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
    have hτ' : Measurable (hittingAfter (fun n (ω : ℕ → s) ↦ ω n) (Subtype.val ⁻¹' A) 0) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (n := 0) (hA.preimage measurable_subtype_coe)).measurable'
    rw [ae_iff,
      show {a : ℕ → S | ¬ hittingAfter (fun n ω ↦ ω n) A 0 a ≠ ⊤} =
        (hittingAfter (fun n ω ↦ ω n) A 0) ⁻¹' {⊤} from by ext; simp,
      ← Measure.map_apply hτ (measurableSet_singleton ⊤), ← hmap,
      Measure.map_apply hτ' (measurableSet_singleton ⊤),
      show (hittingAfter (fun n ω ↦ ω n) (Subtype.val ⁻¹' A) 0) ⁻¹' {⊤} =
          {a : ℕ → s | ¬ hittingAfter (fun n ω ↦ ω n) (Subtype.val ⁻¹' A) 0 a ≠ ⊤} from by
        ext; simp]
    exact ae_iff.mp hhit_sub
  have hge := meanSetHittingTime_ge_of_subharmonic_of_bounded κ hA (measurable_of_countable g')
    (hfin' x₀) hx₀ hzero' hstep' hhit
  simpa [g', hx] using hge

end SubharmonicBounds

/-! ### 3. Biased Reflecting Birth-Death Walk (`lem:biased_reflecting_walk_hitting`) -/

section BiasedReflectingWalk

/-- Biased reflecting birth-death Markov kernel on `Fin (n + 1)` with absorbing target `n`,
deterministic reflection `0 → 1`, and forward probability `p` on `1 ≤ k < n`. Totalizes to
`Measure.dirac k` outside `[0, 1]`. -/
noncomputable def biasedReflectingWalk (n : ℕ) (p : ℝ) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  Kernel.ofFunOfCountable fun k ↦
    if _ : k.1 = n then Measure.dirac k
    else if _ : k.1 = 0 then Measure.dirac ⟨1, by omega⟩
    else if p < 0 ∨ 1 < p then Measure.dirac k
    else ENNReal.ofReal p • Measure.dirac ⟨k.1 + 1, by omega⟩ +
      ENNReal.ofReal (1 - p) • Measure.dirac ⟨k.1 - 1, by omega⟩

theorem biasedReflectingWalk_def (n : ℕ) (p : ℝ) :
    biasedReflectingWalk n p = Kernel.ofFunOfCountable fun k ↦
      if _ : k.1 = n then Measure.dirac k
      else if _ : k.1 = 0 then Measure.dirac ⟨1, by omega⟩
      else if p < 0 ∨ 1 < p then Measure.dirac k
      else ENNReal.ofReal p • Measure.dirac ⟨k.1 + 1, by omega⟩ +
        ENNReal.ofReal (1 - p) • Measure.dirac ⟨k.1 - 1, by omega⟩ := by rfl

theorem biasedReflectingWalk_apply (n : ℕ) (p : ℝ) (k : Fin (n + 1)) :
    biasedReflectingWalk n p k =
      if _ : k.1 = n then Measure.dirac k
      else if _ : k.1 = 0 then Measure.dirac ⟨1, by omega⟩
      else if p < 0 ∨ 1 < p then Measure.dirac k
      else ENNReal.ofReal p • Measure.dirac ⟨k.1 + 1, by omega⟩ +
        ENNReal.ofReal (1 - p) • Measure.dirac ⟨k.1 - 1, by omega⟩ := by rfl

instance isMarkovKernel_biasedReflectingWalk (n : ℕ) (p : ℝ) :
    IsMarkovKernel (biasedReflectingWalk n p) := by
  refine ⟨fun k ↦ ⟨?_⟩⟩
  rw [biasedReflectingWalk_apply]
  split_ifs with hkn hk0 hp
  · simp
  · simp
  · simp
  · push Not at hp
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

theorem biasedReflectingWalk_apply_zero {n : ℕ} (hn : 0 < n) (p : ℝ) :
    biasedReflectingWalk n p 0 = Measure.dirac ⟨1, by omega⟩ := by
  rw [biasedReflectingWalk_apply]
  split_ifs with h1 h2
  · simp at h1; omega
  · rfl
  · simp at h2
  · simp at h2

theorem biasedReflectingWalk_apply_interior {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : Fin (n + 1)} (hk1 : 1 ≤ k.1) (hkn : k.1 < n) :
    biasedReflectingWalk n p k =
      ENNReal.ofReal p • Measure.dirac ⟨k.1 + 1, by omega⟩ +
        ENNReal.ofReal (1 - p) • Measure.dirac ⟨k.1 - 1, by omega⟩ := by
  rw [biasedReflectingWalk_apply]
  have hne : k.1 ≠ n := by omega
  have hk0 : k.1 ≠ 0 := by omega
  have hp : ¬ (p < 0 ∨ 1 < p) := by push Not; exact ⟨hp0, hp1⟩
  simp only [hne, hk0, hp, ↓reduceDIte, ↓reduceIte]

theorem lintegral_biasedReflectingWalk_zero {n : ℕ} (hn : 0 < n) (p : ℝ)
    (f : Fin (n + 1) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(biasedReflectingWalk n p 0) = f ⟨1, by omega⟩ := by
  rw [biasedReflectingWalk_apply_zero hn p, lintegral_dirac' _ (measurable_of_countable f)]

theorem lintegral_biasedReflectingWalk_interior {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : Fin (n + 1)} (hk1 : 1 ≤ k.1) (hkn : k.1 < n) (f : Fin (n + 1) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(biasedReflectingWalk n p k) =
      ENNReal.ofReal p * f ⟨k.1 + 1, by omega⟩ +
        ENNReal.ofReal (1 - p) * f ⟨k.1 - 1, by omega⟩ := by
  rw [biasedReflectingWalk_apply_interior hp0 hp1 hk1 hkn, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable f),
    lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul, smul_eq_mul]

/-- Closed-form hitting-time potential `h_k` for the biased reflecting birth-death walk on
`{0, ..., n}`. -/
noncomputable def biasedWalkHittingVal (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if p = 1 / 2 then (n : ℝ) ^ 2 - (k : ℝ) ^ 2
  else
    let q := 1 - p
    ((n : ℝ) - k) / (p - q) -
      (2 * p * q / (p - q) ^ 2) * ((q / p) ^ k - (q / p) ^ n)

theorem biasedWalkHittingVal_def (n : ℕ) (p : ℝ) (k : ℕ) :
    biasedWalkHittingVal n p k =
      if p = 1 / 2 then (n : ℝ) ^ 2 - (k : ℝ) ^ 2
      else
        let q := 1 - p
        ((n : ℝ) - k) / (p - q) -
          (2 * p * q / (p - q) ^ 2) * ((q / p) ^ k - (q / p) ^ n) := by rfl

@[simp] theorem biasedWalkHittingVal_self (n : ℕ) (p : ℝ) :
    biasedWalkHittingVal n p n = 0 := by
  rw [biasedWalkHittingVal_def]
  split_ifs <;> simp

theorem biasedWalkHittingVal_eq_half (n k : ℕ) :
    biasedWalkHittingVal n (1 / 2) k = (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
  rw [biasedWalkHittingVal_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem biasedWalkHittingVal_zero_eq_ne_half (n : ℕ) {p : ℝ} (hp : p ≠ 1 / 2) :
    biasedWalkHittingVal n p 0 =
      (n : ℝ) / (p - (1 - p)) -
        (2 * p * (1 - p) / (p - (1 - p)) ^ 2) * (1 - ((1 - p) / p) ^ n) := by
  rw [biasedWalkHittingVal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  simp

private lemma sum_range_two_mul_add_one (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 + 2 * (m : ℝ)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_Ico_eq_sub_of_step {f : ℕ → ℝ} {k n : ℕ} (hk : k ≤ n) :
    ∑ m ∈ Finset.Ico k n, (f m - f (m + 1)) = f k - f n := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      ring

/-- Unified positive-summand expansion of `biasedWalkHittingVal` for all `0 < p` and `k ≤ n`. -/
theorem biasedWalkHittingVal_eq_sum (n : ℕ) {p : ℝ} (hp0 : 0 < p) {k : ℕ} (hk : k ≤ n) :
    biasedWalkHittingVal n p k =
      ∑ m ∈ Finset.Ico k n,
        (((1 - p) / p) ^ m + p⁻¹ * ∑ j ∈ Finset.range m, ((1 - p) / p) ^ j) := by
  by_cases hp : p = 1 / 2
  · subst hp
    rw [biasedWalkHittingVal_eq_half]
    have hterm : ∀ m : ℕ,
        (((1 - (1 / 2 : ℝ)) / (1 / 2)) ^ m +
          (1 / 2 : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ((1 - (1 / 2 : ℝ)) / (1 / 2)) ^ j) =
        1 + 2 * (m : ℝ) := fun m ↦ by
      have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
      have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      rw [h1, h2]
      simp
    simp_rw [hterm]
    have hcon : ∑ m ∈ Finset.Ico 0 k, (1 + 2 * (m : ℝ)) +
        ∑ m ∈ Finset.Ico k n, (1 + 2 * (m : ℝ)) =
        ∑ m ∈ Finset.Ico 0 n, (1 + 2 * (m : ℝ)) :=
      Finset.sum_Ico_consecutive (fun m ↦ 1 + 2 * (m : ℝ)) (Nat.zero_le k) hk
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, sum_range_two_mul_add_one,
      sum_range_two_mul_add_one] at hcon
    linarith
  · set q := 1 - p
    set r := q / p
    have hpq : p - q ≠ 0 := by dsimp [q]; intro h; apply hp; linarith
    have h1r : 1 - r = (p - q) / p := by
      dsimp [r, q]; rw [one_sub_div hp0.ne']
    have h1r_ne : 1 - r ≠ 0 := by rw [h1r]; exact div_ne_zero hpq hp0.ne'
    let F : ℕ → ℝ := fun m ↦
      ((n : ℝ) - m) / (p - q) - (2 * p * q / (p - q) ^ 2) * (r ^ m - r ^ n)
    have hstep : ∀ m : ℕ, F m - F (m + 1) = r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j :=
      fun m ↦ by
        have hsum : ∑ j ∈ Finset.range m, r ^ j = (1 - r ^ m) / (1 - r) :=
          eq_div_of_mul_eq h1r_ne (geom_sum_mul_neg r m)
        have hFdiff : F m - F (m + 1) =
            1 / (p - q) - (2 * p * q / (p - q) ^ 2) * (1 - r) * r ^ m := by
          dsimp only [F]
          rw [Nat.cast_succ, pow_succ']
          ring
        rw [hFdiff, hsum, h1r]
        field_simp [hp0.ne', hpq]
        dsimp [q]
        ring
    rw [← Finset.sum_congr rfl fun m _ ↦ hstep m, sum_Ico_eq_sub_of_step hk]
    have hFn : F n = 0 := by simp [F]
    rw [hFn, sub_zero, biasedWalkHittingVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

theorem biasedWalkHittingVal_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {k : ℕ} (hk : k ≤ n) : 0 ≤ biasedWalkHittingVal n p k := by
  rw [biasedWalkHittingVal_eq_sum n hp0 hk]
  have hr_nn : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp0.le
  exact Finset.sum_nonneg fun m _ ↦ add_nonneg (pow_nonneg hr_nn m)
    (mul_nonneg (inv_pos.mpr hp0).le (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_nn j))

theorem biasedWalkHittingVal_succ_lt (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {k : ℕ} (hk : k < n) :
    biasedWalkHittingVal n p (k + 1) < biasedWalkHittingVal n p k := by
  rw [biasedWalkHittingVal_eq_sum n hp0 hk.le, biasedWalkHittingVal_eq_sum n hp0 hk,
    Finset.sum_eq_sum_Ico_succ_bot hk, lt_add_iff_pos_left]
  have hr_nn : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp0.le
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hsum_pos : 0 < ∑ j ∈ Finset.range k, ((1 - p) / p) ^ j := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hk0)]
      exact add_pos_of_pos_of_nonneg (by simp)
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_nn j)
    exact add_pos_of_nonneg_of_pos (pow_nonneg hr_nn k) (mul_pos (inv_pos.mpr hp0) hsum_pos)

theorem biasedWalkHittingVal_antitoneOn (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    AntitoneOn (biasedWalkHittingVal n p) (Set.Iic n) := by
  intro k₁ _ k₂ hk₂ hle
  have hk2n : k₂ ≤ n := Set.mem_Iic.mp hk₂
  have hstep : ∀ d : ℕ, k₁ + d ≤ n →
      biasedWalkHittingVal n p (k₁ + d) ≤ biasedWalkHittingVal n p k₁ := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega]
      exact (biasedWalkHittingVal_succ_lt n hp0 hp1 (k := k₁ + d) (by omega)).le.trans
        (ih (by omega))
  simpa [Nat.add_sub_cancel' hle] using hstep (k₂ - k₁) (by omega)

theorem biasedWalkHittingVal_zero_eq {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) :
    biasedWalkHittingVal n p 0 = 1 + biasedWalkHittingVal n p 1 := by
  rw [biasedWalkHittingVal_eq_sum n hp0 (Nat.zero_le n),
    biasedWalkHittingVal_eq_sum n hp0 hn, Finset.sum_eq_sum_Ico_succ_bot hn]
  simp

theorem biasedWalkHittingVal_step {n : ℕ} {p : ℝ} (hp0 : 0 < p) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    biasedWalkHittingVal n p k =
      1 + p * biasedWalkHittingVal n p (k + 1) +
        (1 - p) * biasedWalkHittingVal n p (k - 1) := by
  set r := (1 - p) / p
  let δ : ℕ → ℝ := fun m ↦ r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j
  have hk_eq : biasedWalkHittingVal n p k - biasedWalkHittingVal n p (k + 1) = δ k := by
    rw [biasedWalkHittingVal_eq_sum n hp0 hkn.le, biasedWalkHittingVal_eq_sum n hp0 hkn,
      Finset.sum_eq_sum_Ico_succ_bot hkn]
    ring
  have hkm_eq : biasedWalkHittingVal n p (k - 1) - biasedWalkHittingVal n p k = δ (k - 1) := by
    rw [biasedWalkHittingVal_eq_sum n hp0 (by omega : k - 1 ≤ n),
      biasedWalkHittingVal_eq_sum n hp0 hkn.le,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k - 1 < n), Nat.sub_add_cancel hk1]
    ring
  have hδ : p * δ k = 1 + (1 - p) * δ (k - 1) := by
    have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    dsimp only [δ]
    rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1]
    nth_rw 1 [hk_succ, pow_succ']
    rw [Finset.sum_range_succ']
    have hpr : p * r = 1 - p := mul_div_cancel₀ (1 - p) hp0.ne'
    have hmul : ∑ x ∈ Finset.range (k - 1), r ^ (x + 1) =
        r * ∑ x ∈ Finset.range (k - 1), r ^ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ pow_succ' r x
    rw [hmul, pow_zero]
    have h1 : p * (r * r ^ (k - 1) + p⁻¹ * (r * ∑ x ∈ Finset.range (k - 1), r ^ x + 1)) =
        p * r * r ^ (k - 1) + (p * p⁻¹) * r * ∑ x ∈ Finset.range (k - 1), r ^ x +
          p * p⁻¹ := by ring
    rw [h1, hpr, mul_inv_cancel₀ hp0.ne', one_mul]
    have hr_def : r = (1 - p) * p⁻¹ := div_eq_mul_inv (1 - p) p
    rw [hr_def]
    ring
  linear_combination hδ + p * hk_eq - (1 - p) * hkm_eq

/-- Exact Poisson solution for `biasedReflectingWalk n p` (`lem:biased_reflecting_walk_hitting`).
-/
theorem biasedReflectingWalk_meanSetHittingTime_eq {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (k : Fin (n + 1)) :
    (biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} k =
      ENNReal.ofReal (biasedWalkHittingVal n p k.1) := by
  let g : Fin (n + 1) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (biasedWalkHittingVal n p m.1)
  have hfin : ∀ m : Fin (n + 1), g m ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hzero : ∀ m ∈ ({Fin.last n} : Set (Fin (n + 1))), g m = 0 := fun m hm ↦ by
    subst hm
    simp [g]
  have heq : ∀ m ∉ ({Fin.last n} : Set (Fin (n + 1))),
      g m = 1 + ∫⁻ y, g y ∂(biasedReflectingWalk n p m) := fun m hm ↦ by
    have hmn : m.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) fun h ↦
      hm (Set.mem_singleton_iff.mpr (Fin.ext h))
    rcases eq_or_ne m.1 0 with hm0 | hm0
    · obtain rfl : m = 0 := Fin.ext hm0
      rw [lintegral_biasedReflectingWalk_zero hn p g]
      dsimp only [g]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (biasedWalkHittingVal_nonneg n hp0 hp1.le hn), ← biasedWalkHittingVal_zero_eq hn hp0]
      simp
    · have hm1 : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
      rw [lintegral_biasedReflectingWalk_interior hp0.le hp1.le hm1 hmn g]
      dsimp only [g]
      have hnn1 := biasedWalkHittingVal_nonneg n hp0 hp1.le (by omega : m.1 + 1 ≤ n)
      have hnn2 := biasedWalkHittingVal_nonneg n hp0 hp1.le (by omega : m.1 - 1 ≤ n)
      rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le),
        ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (mul_nonneg hp0.le hnn1) (mul_nonneg (sub_nonneg.mpr hp1.le) hnn2),
        ← ENNReal.ofReal_add zero_le_one (add_nonneg (mul_nonneg hp0.le hnn1)
          (mul_nonneg (sub_nonneg.mpr hp1.le) hnn2)),
        ← add_assoc, ← biasedWalkHittingVal_step hp0 hm1 hmn]
  have hreach : ∀ m : Fin (n + 1), ∃ t, 0 < ((biasedReflectingWalk n p) ^ t) m {Fin.last n} := by
    intro m
    suffices h : ∀ d : ℕ, ∀ m : Fin (n + 1), n - m.1 = d →
        ∃ t, 0 < ((biasedReflectingWalk n p) ^ t) m {Fin.last n} from h (n - m.1) m rfl
    intro d
    induction d with
    | zero =>
      intro m hm
      have hmn : m = Fin.last n := Fin.ext (by have := m.isLt; rw [Fin.val_last]; omega)
      subst hmn
      refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      simp
    | succ d ih =>
      intro m hm
      have hmn : m.1 < n := by omega
      rcases eq_or_ne m.1 0 with hm0 | hm0
      · obtain rfl : m = 0 := Fin.ext hm0
        obtain ⟨t, ht⟩ := ih ⟨1, by omega⟩ (by simp; omega)
        refine ⟨t + 1, ?_⟩
        rw [add_comm t 1]
        refine Kernel.pow_add_apply_pos (y := ⟨1, by omega⟩) ?_ ht
        rw [pow_one, biasedReflectingWalk_apply_zero hn p,
          Measure.dirac_apply_of_mem (Set.mem_singleton _)]
        exact zero_lt_one
      · obtain ⟨t, ht⟩ := ih ⟨m.1 + 1, by omega⟩ (by simp; omega)
        refine ⟨t + 1, ?_⟩
        rw [add_comm t 1]
        refine Kernel.pow_add_apply_pos (y := ⟨m.1 + 1, by omega⟩) ?_ ht
        rw [pow_one, biasedReflectingWalk_apply_interior hp0.le hp1.le (Nat.pos_of_ne_zero hm0) hmn]
        simp only [add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp0) le_self_add
  exact (Kernel.eq_meanSetHittingTime_of_finite (biasedReflectingWalk n p)
    (measurableSet_singleton _) (measurable_of_countable g) hfin hzero heq hreach k).symm

theorem biasedReflectingWalk_meanSetHittingTime_zero_half {n : ℕ} (hn : 0 < n) :
    (biasedReflectingWalk n (1 / 2)).meanSetHittingTime {Fin.last n} 0 =
      ((n ^ 2 : ℕ) : ℝ≥0∞) := by
  rw [biasedReflectingWalk_meanSetHittingTime_eq hn (by norm_num) (by norm_num) 0,
    Fin.val_zero, biasedWalkHittingVal_eq_half]
  simp [← Nat.cast_pow]

theorem biasedReflectingWalk_meanSetHittingTime_zero_ne_half {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    (biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} 0 =
      ENNReal.ofReal ((n : ℝ) / (p - (1 - p)) -
        (2 * p * (1 - p) / (p - (1 - p)) ^ 2) * (1 - ((1 - p) / p) ^ n)) := by
  rw [biasedReflectingWalk_meanSetHittingTime_eq hn hp0 hp1 0,
    Fin.val_zero, biasedWalkHittingVal_zero_eq_ne_half n hp]

private lemma exp_bound_ratio {d : ℝ} (hd : |d| ≤ 1 / 2) :
    Real.exp (-4 * |d|) ≤ (1 - d) / (1 + d) ∧
      (1 - d) / (1 + d) ≤ Real.exp (4 * |d|) := by
  have habs := abs_le.mp hd
  have h1md : 0 < 1 - d := by linarith
  have h1pd : 0 < 1 + d := by linarith
  have hub : ∀ t : ℝ, |t| ≤ 1 / 2 → (1 - t) / (1 + t) ≤ Real.exp (4 * |t|) := fun t ht ↦ by
    have ht_b := abs_le.mp ht
    have hpos : 0 < 1 + t := by linarith
    have hquad : (1 - t) ≤ (1 + 4 * |t|) * (1 + t) := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]; nlinarith
      · rw [abs_of_nonpos ht0]; nlinarith
    exact ((div_le_iff₀ hpos).mpr hquad).trans
      ((by linarith : 1 + 4 * |t| = 4 * |t| + 1) ▸ Real.add_one_le_exp (4 * |t|))
  refine ⟨?_, hub d hd⟩
  have hinv := hub (-d) (by simpa [abs_neg] using hd)
  rw [abs_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hinv
  rw [show -4 * |d| = -(4 * |d|) by ring, Real.exp_neg, ← one_div]
  refine (div_le_div_iff₀ (Real.exp_pos _) h1pd).mpr ?_
  rw [one_mul, mul_comm]
  exact (div_le_iff₀ h1md).mp hinv

private lemma sum_range_nat_add_one (k : ℕ) :
    ∑ m ∈ Finset.range k, ((m : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Quantitative `Θ_c(n^2)` upper and lower bounds on `biasedWalkHittingVal n p 0` when
`|p - 1/2| ≤ min (c / (2n)) (1/4)`. -/
theorem biasedWalkHittingVal_zero_bounds {c : ℝ} (_hc : 0 < c) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp_near : |p - 1 / 2| ≤ c / (2 * (n : ℝ))) (hp_mid : |p - 1 / 2| ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤ biasedWalkHittingVal n p 0 ∧
      biasedWalkHittingVal n p 0 ≤ 4 * Real.exp (4 * c) * (n : ℝ) ^ 2 := by
  have hp_b := abs_le.mp hp_mid
  have hp0 : 0 < p := by linarith
  have hp_le : p ≤ 1 := by linarith
  set d : ℝ := 2 * p - 1
  have hd_abs : |d| = 2 * |p - 1 / 2| := by
    rw [show d = 2 * (p - 1 / 2) by dsimp [d]; ring, abs_mul, abs_of_pos two_pos]
  have hd_half : |d| ≤ 1 / 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_cn : |d| ≤ c / (n : ℝ) := by
    rw [hd_abs]
    calc 2 * |p - 1 / 2| ≤ 2 * (c / (2 * (n : ℝ))) := by linarith
      _ = c / (n : ℝ) := by field_simp [hn_pos.ne']
  set r : ℝ := (1 - p) / p
  have hr_eq : r = (1 - d) / (1 + d) := by
    dsimp [r, d]; field_simp [hp0.ne', (by linarith : 1 + (2 * p - 1) ≠ 0)]; ring
  have hr_pos : 0 < r := div_pos (by linarith) hp0
  obtain ⟨hr_lb, hr_ub⟩ := exp_bound_ratio hd_half
  rw [← hr_eq] at hr_lb hr_ub
  have hr_pow : ∀ j : ℕ, j ≤ n → Real.exp (-4 * c) ≤ r ^ j ∧ r ^ j ≤ Real.exp (4 * c) :=
    fun j hj ↦ by
      have hjc : 4 * |d| * (j : ℝ) ≤ 4 * c :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity)).trans
          (by rw [mul_assoc]; calc 4 * (|d| * n) ≤ 4 * (c / n * n) := by gcongr
            _ = 4 * c := by field_simp [hn_pos.ne'])
      refine ⟨?_, ?_⟩
      · calc Real.exp (-4 * c) ≤ Real.exp (-(4 * |d| * (j : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-4 * |d|)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ r ^ j := pow_le_pow_left₀ (Real.exp_pos _).le hr_lb j
      · calc r ^ j ≤ (Real.exp (4 * |d|)) ^ j := pow_le_pow_left₀ hr_pos.le hr_ub j
          _ = Real.exp (4 * |d| * (j : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (4 * c) := Real.exp_le_exp.mpr hjc
  rw [biasedWalkHittingVal_eq_sum n hp0 (Nat.zero_le n), Nat.Ico_zero_eq_range n]
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnn_half : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by nlinarith
  have hnn_double : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  constructor
  · have hterm : ∀ m ∈ Finset.range n,
        Real.exp (-4 * c) * ((m : ℝ) + 1) ≤ r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j := by
      intro m hm
      have hmn := Finset.mem_range.mp hm
      have hm_lb := (hr_pow m hmn.le).1
      have hsum_lb : (m : ℝ) * Real.exp (-4 * c) ≤ ∑ j ∈ Finset.range m, r ^ j :=
        (Finset.sum_const _).symm.trans_le
          (Finset.sum_le_sum fun j hj ↦ (hr_pow j ((Finset.mem_range.mp hj).le.trans hmn.le)).1)
          |>.trans_eq' (by rw [Finset.card_range, nsmul_eq_mul])
      have hpinv : 1 ≤ p⁻¹ := (one_le_inv₀ hp0).mpr hp_le
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, r ^ j :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_pos.le j
      calc Real.exp (-4 * c) * ((m : ℝ) + 1)
          = Real.exp (-4 * c) + (m : ℝ) * Real.exp (-4 * c) := by ring
        _ ≤ r ^ m + 1 * ∑ j ∈ Finset.range m, r ^ j := by linarith
        _ ≤ r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j := by gcongr
    calc (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2
        = Real.exp (-4 * c) * ((n : ℝ) ^ 2 / 2) := by ring
      _ ≤ Real.exp (-4 * c) * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) := by
          rw [sum_range_nat_add_one]; exact mul_le_mul_of_nonneg_left hnn_half (Real.exp_pos _).le
      _ = ∑ m ∈ Finset.range n, Real.exp (-4 * c) * ((m : ℝ) + 1) := by rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range n, (r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j) :=
          Finset.sum_le_sum hterm
  · have hterm : ∀ m ∈ Finset.range n,
        r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j ≤ 4 * Real.exp (4 * c) * ((m : ℝ) + 1) := by
      intro m hm
      have hmn := Finset.mem_range.mp hm
      have hm_ub := (hr_pow m hmn.le).2
      have hsum_ub : ∑ j ∈ Finset.range m, r ^ j ≤ (m : ℝ) * Real.exp (4 * c) :=
        (Finset.sum_le_sum fun j hj ↦
          (hr_pow j ((Finset.mem_range.mp hj).le.trans hmn.le)).2).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hpinv : p⁻¹ ≤ 4 := (inv_le_comm₀ hp0 (by norm_num)).mpr (by linarith)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, r ^ j :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg hr_pos.le j
      calc r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j
          ≤ Real.exp (4 * c) + 4 * ((m : ℝ) * Real.exp (4 * c)) := by nlinarith
        _ ≤ 4 * Real.exp (4 * c) + 4 * ((m : ℝ) * Real.exp (4 * c)) := by
            linarith [Real.exp_pos (4 * c)]
        _ = 4 * Real.exp (4 * c) * ((m : ℝ) + 1) := by ring
    calc ∑ m ∈ Finset.range n, (r ^ m + p⁻¹ * ∑ j ∈ Finset.range m, r ^ j)
        ≤ ∑ m ∈ Finset.range n, 4 * Real.exp (4 * c) * ((m : ℝ) + 1) := Finset.sum_le_sum hterm
      _ = 4 * Real.exp (4 * c) * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) := by rw [← Finset.mul_sum]
      _ ≤ 4 * Real.exp (4 * c) * (n : ℝ) ^ 2 := by
          rw [sum_range_nat_add_one]; exact mul_le_mul_of_nonneg_left hnn_double (by positivity)

/-- Explicit `Θ_c(n^2)` hitting-time theorem (`lem:biased_reflecting_walk_hitting`) under
`|p - 1/2| ≤ min (c / (2n)) (1/4)`. -/
theorem biasedReflectingWalk_meanSetHittingTime_theta {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 0 < n) {p : ℝ} (hp_near : |p - 1 / 2| ≤ c / (2 * (n : ℝ)))
    (hp_mid : |p - 1 / 2| ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        ((biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} 0).toReal ∧
      ((biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} 0).toReal ≤
        4 * Real.exp (4 * c) * (n : ℝ) ^ 2 := by
  have hp_b := abs_le.mp hp_mid
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  rw [biasedReflectingWalk_meanSetHittingTime_eq hn hp0 hp1 0, Fin.val_zero,
    ENNReal.toReal_ofReal (biasedWalkHittingVal_nonneg n hp0 hp1.le (Nat.zero_le n))]
  exact biasedWalkHittingVal_zero_bounds hc hn hp_near hp_mid

/-- Asymptotic `Θ_c(n^2)` hitting-time theorem (`lem:biased_reflecting_walk_hitting`) for
`n ≥ 2c`. -/
theorem biasedReflectingWalk_meanSetHittingTime_theta_asymptotic {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 0 < n) (hn2c : 2 * c ≤ (n : ℝ)) {p : ℝ}
    (hp_near : |p - 1 / 2| ≤ c / (2 * (n : ℝ))) :
    (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        ((biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} 0).toReal ∧
      ((biasedReflectingWalk n p).meanSetHittingTime {Fin.last n} 0).toReal ≤
        4 * Real.exp (4 * c) * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcn : c / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact biasedReflectingWalk_meanSetHittingTime_theta hc hn hp_near (hp_near.trans hcn)

end BiasedReflectingWalk

/-! ### 4. Quadratic Hitting Time for No-Momentum Near-Balanced Chains
(`prop:no_momentum_near_balance_quadratic`) -/

section NoMomentumQuadratic

private lemma lintegral_ofReal_comp_depth {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K] {z : MaskedState n V}
    (hz_step : ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1)
    (φ : ℕ → ℝ) (hφ : ∀ k ≤ n, 0 ≤ φ k) :
    ∫⁻ u, ENNReal.ofReal (φ (depth u)) ∂(K z) =
      ENNReal.ofReal
        (fwdMass K z * φ (depth z + 1) + bwdMass K z * φ (depth z - 1)) := by
  rw [lintegral_fintype]
  have hterm : ∀ u : MaskedState n V,
      ENNReal.ofReal (φ (depth u)) * K z {u} =
        ENNReal.ofReal ((K z).real {u} * φ (depth u)) := fun u ↦ by
    rw [← ofReal_measureReal (μ := K z) (s := {u}) (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (hφ (depth u) (depth_le u)), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg
      (fun u _ ↦ mul_nonneg measureReal_nonneg (hφ (depth u) (depth_le u)))]
  congr 1
  have hsplit : ∀ u : MaskedState n V,
      (K z).real {u} * φ (depth u) =
        (if depth z < depth u then (K z).real {u} * φ (depth z + 1) else 0) +
          (if depth u < depth z then (K z).real {u} * φ (depth z - 1) else 0) := fun u ↦ by
    by_cases h0 : (K z).real {u} = 0
    · simp [h0]
    · have hpos : 0 < (K z).real {u} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      rcases hz_step u hpos with hup | hdn
      · have h1 : depth z < depth u := by omega
        have h2 : ¬ depth u < depth z := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hup, add_zero]
      · have h1 : ¬ depth z < depth u := by omega
        have h2 : depth u < depth z := by omega
        have hdu : depth u = depth z - 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hdu, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul,
    ← fwdMass_def, ← bwdMass_def]

private lemma fwdMass_eq_one_of_depth_zero {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K] {z : MaskedState n V}
    (hz0 : depth z = 0)
    (hz_step : ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1) :
    fwdMass K z = 1 := by
  have hb0 : bwdMass K z = 0 := by
    rw [bwdMass_def]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have := (Finset.mem_filter.mp hq).2
    omega
  have hsum := fwdMass_add_bwdMass_eq_one K (fun u hu ↦ by
    rcases hz_step u hu with hup | hdn <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  linarith

private lemma dir_bounds_of_abs_sub {f b eps : ℝ} (hsum : f + b = 1)
    (hdiff : |f - b| ≤ eps) :
    (1 - eps) / 2 ≤ f ∧ f ≤ (1 + eps) / 2 ∧ b = 1 - f := by
  have hb : b = 1 - f := by linarith
  rw [hb] at hdiff
  have habs := abs_le.mp hdiff
  exact ⟨by linarith, by linarith, hb⟩

/-- **Sandwich comparison (`prop:no_momentum_near_balance_quadratic`)**: for any unit-step
Markov kernel `K` closed on `S` with `rootState n V ∈ S` and interior directional imbalance at
most `eps ∈ [0, 1)`, the first-leaf hitting time started from `rootState n V` lies between the
biased reflecting walk hitting times `H_0^{(p_+)}` and `H_0^{(p_-)}` with
`p_± = (1 ± eps) / 2`. -/
theorem no_momentum_near_balance_sandwich {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hroot : rootState n V ∈ S)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    biasedWalkHittingVal n ((1 + eps) / 2) 0 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤
        biasedWalkHittingVal n ((1 - eps) / 2) 0 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤ := by
  let pPlus : ℝ := (1 + eps) / 2
  let pMinus : ℝ := (1 - eps) / 2
  have hpPlus0 : 0 < pPlus := by dsimp [pPlus]; linarith
  have hpPlus1 : pPlus < 1 := by dsimp [pPlus]; linarith
  have hpMinus0 : 0 < pMinus := by dsimp [pMinus]; linarith
  have hpMinus1 : pMinus < 1 := by dsimp [pMinus]; linarith
  have hKclosed : K.IsClosedSet S := by
    rw [Kernel.isClosedSet_def]
    intro z hzS
    refine (measure_null_iff_singleton (Set.toFinite Sᶜ).countable).mpr fun u hu ↦ ?_
    by_contra hne
    have hpos : 0 < (K z).real {u} := by
      rw [Measure.real_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hne, measure_lt_top _ _⟩
    exact hu (hclosed z hzS u hpos)
  have hreach : ∀ z ∈ S, ∃ m, 0 < (K ^ m) z (leafTargetSet n V) := by
    intro z hzS
    suffices h : ∀ d : ℕ, ∀ z ∈ S, n - depth z = d →
        ∃ m, 0 < (K ^ m) z (leafTargetSet n V) from h (n - depth z) z hzS rfl
    intro d
    induction d with
    | zero =>
      intro z _ hdn
      refine ⟨0, ?_⟩
      have hleaf : z ∈ leafTargetSet n V := by
        rw [mem_leafTargetSet_iff]
        have := depth_le z
        omega
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply_of_mem hleaf]
      exact zero_lt_one
    | succ d ih =>
      intro z hzS hdn
      have hzlt : depth z < n := by omega
      have hfwd_pos : 0 < fwdMass K z := by
        rcases eq_or_ne (depth z) 0 with h0 | h0
        · rw [fwdMass_eq_one_of_depth_zero K h0 (hunit z hzS hzlt)]
          exact zero_lt_one
        · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
          have hkn : depth z ≤ n - 1 := by omega
          have hsum := fwdMass_add_bwdMass_eq_one K (fun u hu ↦ by
            rcases hunit z hzS hzlt u hu with h1 | h2 <;>
              [exact Or.inl (by omega); exact Or.inr (by omega)])
          have hbd := (dir_bounds_of_abs_sub hsum (hp z hzS hk1 hkn)).1
          linarith
      have hex : ∃ c : MaskedState n V, depth z < depth c ∧ 0 < (K z).real {c} := by
        by_contra hnone
        push Not at hnone
        have hf0 : fwdMass K z = 0 := by
          rw [fwdMass_def]
          exact Finset.sum_eq_zero fun c hc ↦
            le_antisymm (hnone c (Finset.mem_filter.mp hc).2) measureReal_nonneg
        linarith
      obtain ⟨c, hlt_c, hc_pos⟩ := hex
      have hcS : c ∈ S := hclosed z hzS c hc_pos
      have hdc : depth c = depth z + 1 := by
        rcases hunit z hzS hzlt c hc_pos with h1 | h2
        · exact h1
        · omega
      obtain ⟨m, hm⟩ := ih c hcS (by omega)
      refine ⟨m + 1, ?_⟩
      rw [add_comm m 1]
      refine Kernel.pow_add_apply_pos (y := c) ?_ hm
      rw [pow_one]
      rw [Measure.real_def, ENNReal.toReal_pos_iff] at hc_pos
      exact hc_pos.1
  let gSub : MaskedState n V → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (biasedWalkHittingVal n pPlus (depth z))
  let gSup : MaskedState n V → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (biasedWalkHittingVal n pMinus (depth z))
  have hSub : gSub (rootState n V) ≤ meanLeafHittingTime K (rootState n V) := by
    rw [meanLeafHittingTime_def]
    refine meanSetHittingTime_ge_of_subharmonic_on_closed K (g := gSub) hKclosed
      (fun _ _ ↦ ENNReal.ofReal_ne_top)
      (fun z _ hzA ↦ by
        dsimp only [gSub]
        rw [mem_leafTargetSet_iff.mp hzA, biasedWalkHittingVal_self, ENNReal.ofReal_zero])
      (fun z hzS hzA ↦ ?_) hreach hroot
    have hzlt : depth z < n := lt_of_le_of_ne (depth_le z) (by simpa using hzA)
    change ENNReal.ofReal (biasedWalkHittingVal n pPlus (depth z)) ≤
      1 + ∫⁻ u, ENNReal.ofReal (biasedWalkHittingVal n pPlus (depth u)) ∂(K z)
    rw [lintegral_ofReal_comp_depth K (hunit z hzS hzlt) (biasedWalkHittingVal n pPlus)
      (fun k hk ↦ biasedWalkHittingVal_nonneg n hpPlus0 hpPlus1.le hk)]
    rcases eq_or_ne (depth z) 0 with h0 | h0
    · rw [h0]
      have hfwd1 := fwdMass_eq_one_of_depth_zero K h0 (hunit z hzS hzlt)
      have hbwd0 : bwdMass K z = 0 := by
        rw [bwdMass_def]
        exact Finset.sum_eq_zero fun q hq ↦ by
          have := (Finset.mem_filter.mp hq).2; omega
      rw [hfwd1, hbwd0, zero_add, one_mul, zero_mul, add_zero, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one
          (biasedWalkHittingVal_nonneg n hpPlus0 hpPlus1.le hn),
        ← biasedWalkHittingVal_zero_eq hn hpPlus0]
    · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
      have hkn : depth z ≤ n - 1 := by omega
      have hsum := fwdMass_add_bwdMass_eq_one K (fun u hu ↦ by
        rcases hunit z hzS hzlt u hu with h1 | h2 <;>
          [exact Or.inl (by omega); exact Or.inr (by omega)])
      obtain ⟨_, hf_ub, hb_eq⟩ := dir_bounds_of_abs_sub hsum (hp z hzS hk1 hkn)
      have hanti : biasedWalkHittingVal n pPlus (depth z + 1) ≤
          biasedWalkHittingVal n pPlus (depth z - 1) :=
        biasedWalkHittingVal_antitoneOn n hpPlus0 hpPlus1.le
          (show depth z - 1 ≤ n by omega) (show depth z + 1 ≤ n by omega) (by omega)
      have hpP : fwdMass K z ≤ pPlus := hf_ub
      have hcomb : pPlus * biasedWalkHittingVal n pPlus (depth z + 1) +
            (1 - pPlus) * biasedWalkHittingVal n pPlus (depth z - 1) ≤
          fwdMass K z * biasedWalkHittingVal n pPlus (depth z + 1) +
            bwdMass K z * biasedWalkHittingVal n pPlus (depth z - 1) := by
        rw [hb_eq]
        nlinarith [hpP, hanti]
      have hstep_eq := biasedWalkHittingVal_step hpPlus0 hk1 hzlt
      have hnn := add_nonneg (mul_nonneg (fwdMass_nonneg K z)
        (biasedWalkHittingVal_nonneg n hpPlus0 hpPlus1.le (by omega : depth z + 1 ≤ n)))
        (mul_nonneg (bwdMass_nonneg K z)
          (biasedWalkHittingVal_nonneg n hpPlus0 hpPlus1.le (by omega : depth z - 1 ≤ n)))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hnn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSup : meanLeafHittingTime K (rootState n V) ≤ gSup (rootState n V) := by
    rw [meanLeafHittingTime_def]
    refine meanSetHittingTime_le_of_superharmonic_on_closed K (g := gSup) hKclosed
      (fun z hzS hzA ↦ ?_) hroot
    have hzlt : depth z < n := lt_of_le_of_ne (depth_le z) (by simpa using hzA)
    change 1 + ∫⁻ u, ENNReal.ofReal (biasedWalkHittingVal n pMinus (depth u)) ∂(K z) ≤
      ENNReal.ofReal (biasedWalkHittingVal n pMinus (depth z))
    rw [lintegral_ofReal_comp_depth K (hunit z hzS hzlt) (biasedWalkHittingVal n pMinus)
      (fun k hk ↦ biasedWalkHittingVal_nonneg n hpMinus0 hpMinus1.le hk)]
    rcases eq_or_ne (depth z) 0 with h0 | h0
    · rw [h0]
      have hfwd1 := fwdMass_eq_one_of_depth_zero K h0 (hunit z hzS hzlt)
      have hbwd0 : bwdMass K z = 0 := by
        rw [bwdMass_def]
        exact Finset.sum_eq_zero fun q hq ↦ by
          have := (Finset.mem_filter.mp hq).2; omega
      rw [hfwd1, hbwd0, zero_add, one_mul, zero_mul, add_zero, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one
          (biasedWalkHittingVal_nonneg n hpMinus0 hpMinus1.le hn),
        ← biasedWalkHittingVal_zero_eq hn hpMinus0]
    · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
      have hkn : depth z ≤ n - 1 := by omega
      have hsum := fwdMass_add_bwdMass_eq_one K (fun u hu ↦ by
        rcases hunit z hzS hzlt u hu with h1 | h2 <;>
          [exact Or.inl (by omega); exact Or.inr (by omega)])
      obtain ⟨hf_lb, _, hb_eq⟩ := dir_bounds_of_abs_sub hsum (hp z hzS hk1 hkn)
      have hanti : biasedWalkHittingVal n pMinus (depth z + 1) ≤
          biasedWalkHittingVal n pMinus (depth z - 1) :=
        biasedWalkHittingVal_antitoneOn n hpMinus0 hpMinus1.le
          (show depth z - 1 ≤ n by omega) (show depth z + 1 ≤ n by omega) (by omega)
      have hpM : pMinus ≤ fwdMass K z := hf_lb
      have hcomb : fwdMass K z * biasedWalkHittingVal n pMinus (depth z + 1) +
            bwdMass K z * biasedWalkHittingVal n pMinus (depth z - 1) ≤
          pMinus * biasedWalkHittingVal n pMinus (depth z + 1) +
            (1 - pMinus) * biasedWalkHittingVal n pMinus (depth z - 1) := by
        rw [hb_eq]
        nlinarith [hpM, hanti]
      have hstep_eq := biasedWalkHittingVal_step hpMinus0 hk1 hzlt
      have hnn := add_nonneg (mul_nonneg (fwdMass_nonneg K z)
        (biasedWalkHittingVal_nonneg n hpMinus0 hpMinus1.le (by omega : depth z + 1 ≤ n)))
        (mul_nonneg (bwdMass_nonneg K z)
          (biasedWalkHittingVal_nonneg n hpMinus0 hpMinus1.le (by omega : depth z - 1 ≤ n)))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hnn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hne_top : meanLeafHittingTime K (rootState n V) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSup
  have hSub_real : biasedWalkHittingVal n pPlus 0 ≤
      (meanLeafHittingTime K (rootState n V)).toReal := by
    have h1 := ENNReal.toReal_mono hne_top hSub
    simpa [gSub, depth_rootState,
      ENNReal.toReal_ofReal (biasedWalkHittingVal_nonneg n hpPlus0 hpPlus1.le (Nat.zero_le n))]
      using h1
  have hSup_real : (meanLeafHittingTime K (rootState n V)).toReal ≤
      biasedWalkHittingVal n pMinus 0 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup
    simpa [gSup, depth_rootState,
      ENNReal.toReal_ofReal (biasedWalkHittingVal_nonneg n hpMinus0 hpMinus1.le (Nat.zero_le n))]
      using h1
  exact ⟨hSub_real, hSup_real, hne_top⟩

/-- **Proposition (`prop:no_momentum_near_balance_quadratic`)**: for any unit-step Markov kernel
`K` closed on `S` with `rootState n V ∈ S` and interior directional imbalance at most
`eps ≤ min (c / n) (1 / 2)` (`c > 0`, `0 ≤ eps`), the expected first-leaf hitting time started at
`rootState n V` satisfies `C₁ c * n^2 ≤ E[T_n] ≤ C₂ c * n^2` with explicit constants
`C₁ c = (1 / 2) * exp (-4 c)` and `C₂ c = 4 * exp (4 c)`. -/
theorem no_momentum_near_balance_quadratic {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hroot : rootState n V ∈ S)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c eps : ℝ} (hc : 0 < c) (heps0 : 0 ≤ eps) (heps_c : eps ≤ c / (n : ℝ))
    (heps_half : eps ≤ 1 / 2)
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤
        4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤ := by
  have heps1 : eps < 1 := by linarith
  obtain ⟨hlb, hub, hne⟩ :=
    no_momentum_near_balance_sandwich hn S K hroot hclosed hunit heps0 heps1 hp
  have hpPlus_near : |(1 + eps) / 2 - 1 / 2| ≤ c / (2 * (n : ℝ)) := by
    rw [show (1 + eps) / 2 - 1 / 2 = eps / 2 by ring, abs_of_nonneg (by linarith)]
    linarith [div_le_div_of_nonneg_right heps_c (by norm_num : (0 : ℝ) ≤ 2),
      show c / (n : ℝ) / 2 = c / (2 * (n : ℝ)) by ring]
  have hpPlus_mid : |(1 + eps) / 2 - 1 / 2| ≤ 1 / 4 := by
    rw [show (1 + eps) / 2 - 1 / 2 = eps / 2 by ring, abs_of_nonneg (by linarith)]
    linarith
  have hpMinus_near : |(1 - eps) / 2 - 1 / 2| ≤ c / (2 * (n : ℝ)) := by
    rw [show (1 - eps) / 2 - 1 / 2 = -(eps / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
    linarith [div_le_div_of_nonneg_right heps_c (by norm_num : (0 : ℝ) ≤ 2),
      show c / (n : ℝ) / 2 = c / (2 * (n : ℝ)) by ring]
  have hpMinus_mid : |(1 - eps) / 2 - 1 / 2| ≤ 1 / 4 := by
    rw [show (1 - eps) / 2 - 1 / 2 = -(eps / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
    linarith
  have hlb_val := (biasedWalkHittingVal_zero_bounds hc hn hpPlus_near hpPlus_mid).1
  have hub_val := (biasedWalkHittingVal_zero_bounds hc hn hpMinus_near hpMinus_mid).2
  exact ⟨hlb_val.trans hlb, hub.trans hub_val, hne⟩

/-- Asymptotic regime (`n ≥ 2c`) version of `no_momentum_near_balance_quadratic` requiring only
`0 ≤ eps`, `eps < 1`, and `eps ≤ c / n`. -/
theorem no_momentum_near_balance_quadratic_of_ge {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hroot : rootState n V ∈ S)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c eps : ℝ} (hc : 0 < c) (hn2c : 2 * c ≤ (n : ℝ)) (heps0 : 0 ≤ eps)
    (heps_c : eps ≤ c / (n : ℝ))
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    (1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤
        4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf : eps ≤ 1 / 2 := by
    refine heps_c.trans ?_
    rw [div_le_iff₀ hn_pos]
    linarith
  exact no_momentum_near_balance_quadratic hn S K hroot hclosed hunit hc heps0 heps_c hhalf hp

end NoMomentumQuadratic

end Papers.arxiv_2606_28301
