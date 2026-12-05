module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Channel Capacity and Input Identifiability

This module formalizes single-letter Markov channel capacity, constrained capacity, input
identifiability, and capacity-achieving input-distribution uniqueness from Sections 2 and 3 of
Aolin Xu, *Optimal Feedback Communication with Information Maximization and Distortion
Minimization*, `arXiv:2606.09698v1`.

## Main declarations

* `Papers.«arxiv-2606.09698».channelCapacity`, `Papers.«arxiv-2606.09698».IsCapacityAchieving`,
  `Papers.«arxiv-2606.09698».constrainedChannelCapacity`,
  `Papers.«arxiv-2606.09698».IsConstrainedCapacityAchieving`: unconstrained and
  input-constrained Markov channel capacity $C = \sup_{P_X} I(P_X, P_{Y \mid X})$, with
  finiteness and attainment on finite alphabets (`channelCapacity_ne_top`,
  `exists_isCapacityAchieving`).
* `Papers.«arxiv-2606.09698».IsInjectiveChannel`,
  `Papers.«arxiv-2606.09698».IsInputIdentifiableChannel`,
  `Papers.«arxiv-2606.09698».IsLawIdentifiableChannel`: injectivity of $x \mapsto \kappa(x)$,
  linear independence of output event probabilities $((\kappa(x))_{\mathbb{R}}(B))_{x \in X}$,
  and injectivity of $\mu \mapsto \kappa \circ_m \mu$ on input probability laws, with
  `IsInputIdentifiableChannel.isInjectiveChannel`,
  `IsLawIdentifiableChannel.isInjectiveChannel`,
  `IsLawIdentifiableChannel.isInputIdentifiableChannel`,
  `isLawIdentifiableChannel_iff_isInputIdentifiableChannel`,
  `eq_of_isCapacityAchieving_of_isLawIdentifiableChannel`,
  `eq_of_isCapacityAchieving_of_isInputIdentifiableChannel`,
  `eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel`, and
  `eq_of_isConstrainedCapacityAchieving_of_isInputIdentifiableChannel`.

## Source correspondence

* `\eqref{eq:info_C_def}` (`arXiv:2606.09698v1`, lines 196–201): `channelCapacity`,
  `IsCapacityAchieving`, `constrainedChannelCapacity`, `IsConstrainedCapacityAchieving`,
  `channelCapacity_ne_top`, `exists_isCapacityAchieving`.
* Definition 1 (`arXiv:2606.09698v1`, lines 220–222): `IsInjectiveChannel`.
* Definition 2 and input-law uniqueness (`arXiv:2606.09698v1`, lines 223–228):
  `IsInputIdentifiableChannel`, `IsLawIdentifiableChannel`,
  `IsInputIdentifiableChannel.isInjectiveChannel`,
  `IsLawIdentifiableChannel.isInjectiveChannel`,
  `IsLawIdentifiableChannel.isInputIdentifiableChannel`,
  `isLawIdentifiableChannel_iff_isInputIdentifiableChannel`,
  `eq_of_isCapacityAchieving_of_isLawIdentifiableChannel`,
  `eq_of_isCapacityAchieving_of_isInputIdentifiableChannel`,
  `eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel`,
  `eq_of_isConstrainedCapacityAchieving_of_isInputIdentifiableChannel`.

## Formalization notes

* For infinite input alphabets, algebraic `LinearIndependent` (`IsInputIdentifiableChannel`) is
  strictly weaker than `IsLawIdentifiableChannel` and does not imply uniqueness of the output-law
  preimage (`arXiv:2606.09698v1`, line 227) or Lemma 2; see
  `IdentifiabilityCounterexample.lean`. On finite discrete input alphabets, the two notions
  coincide (`isLawIdentifiableChannel_iff_isInputIdentifiableChannel`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

/-! ### Private measure-sum helpers -/

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

private lemma lintegral_finset_sum_measure' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, lintegral_add_measure, ih]

private lemma measure_fintype_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) (s : Set X) :
    μ s = ∑ x : X, s.indicator (fun x ↦ μ {x}) x := by
  classical
  have hs : s = ⋃ x : X, if x ∈ s then ({x} : Set X) else ∅ := by ext x; simp
  have hdisj : Pairwise fun x₁ x₂ : X ↦
      Disjoint (if x₁ ∈ s then ({x₁} : Set X) else ∅) (if x₂ ∈ s then {x₂} else ∅) := by
    intro x₁ x₂ hne
    by_cases h₁ : x₁ ∈ s <;> by_cases h₂ : x₂ ∈ s <;> simp [h₁, h₂, hne]
  conv_lhs => rw [hs]
  rw [measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma measure_eq_sum_real_dirac {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ = ∑ x : X, ENNReal.ofReal (μ.real {x}) • Measure.dirac x := by
  ext s _
  rw [measure_fintype_eq_sum μ s, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s <;>
    simp [hxs, smul_apply, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {x})]

private lemma sum_real_dirac_apply_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {s : Finset X} (w : X → ℝ) {x₀ : X} (hx₀ : x₀ ∈ s) :
    (∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x) {x₀} = ENNReal.ofReal (w x₀) := by
  rw [finset_sum_measure_apply, Finset.sum_eq_single x₀
    (fun x _ hx ↦ by
      rw [smul_apply, Measure.dirac_apply' x (measurableSet_singleton x₀),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hx), smul_zero])
    (fun h ↦ absurd hx₀ h)]
  simp [smul_apply]

/-! ### Channel capacity and capacity-achieving input distributions -/

section ChannelCapacity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Unconstrained single-letter **Markov channel capacity** $C(\kappa) = \sup_\mu I(\mu, \kappa)$
over all input probability measures $\mu$ on $X$. -/
noncomputable def channelCapacity (κ : Kernel X Y) : ℝ≥0∞ :=
  ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ), channelMutualInfo μ κ

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def (κ : Kernel X Y) :
    channelCapacity κ = ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ), channelMutualInfo μ κ := by
  rfl

/-- Every input probability measure achieves mutual information at most `channelCapacity κ`. -/
theorem channelMutualInfo_le_channelCapacity (κ : Kernel X Y) (μ : Measure X)
    [hμ : IsProbabilityMeasure μ] : channelMutualInfo μ κ ≤ channelCapacity κ := by
  rw [channelCapacity_def]
  exact le_iSup₂ (f := fun (ν : Measure X) (_ : IsProbabilityMeasure ν) ↦ channelMutualInfo ν κ)
    μ hμ

/-- An input measure $\mu$ on $X$ is **capacity-achieving** for $\kappa$ if it is a probability
measure attaining `channelCapacity κ`. -/
def IsCapacityAchieving (κ : Kernel X Y) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ channelMutualInfo μ κ = channelCapacity κ

/-- Definitional unfolding of `IsCapacityAchieving`. -/
theorem isCapacityAchieving_def (κ : Kernel X Y) (μ : Measure X) :
    IsCapacityAchieving κ μ =
      (IsProbabilityMeasure μ ∧ channelMutualInfo μ κ = channelCapacity κ) := by rfl

/-- Characterization of `IsCapacityAchieving`. -/
@[simp, grind =]
theorem isCapacityAchieving_iff {κ : Kernel X Y} {μ : Measure X} :
    IsCapacityAchieving κ μ ↔
      IsProbabilityMeasure μ ∧ channelMutualInfo μ κ = channelCapacity κ := by rfl

/-- An input measure is capacity-achieving iff it is a probability measure maximizing
`channelMutualInfo · κ` over all input probability measures. -/
theorem isCapacityAchieving_iff_forall_le {κ : Kernel X Y} {μ : Measure X} :
    IsCapacityAchieving κ μ ↔ IsProbabilityMeasure μ ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → channelMutualInfo ν κ ≤ channelMutualInfo μ κ := by
  rw [isCapacityAchieving_iff, channelCapacity_def]
  exact ⟨fun ⟨hμ, heq⟩ ↦ ⟨hμ, fun ν hν ↦ heq ▸ le_iSup₂
    (f := fun (ν : Measure X) (_ : IsProbabilityMeasure ν) ↦ channelMutualInfo ν κ) ν hν⟩,
    fun ⟨hμ, hmax⟩ ↦ ⟨hμ, le_antisymm (le_iSup₂
      (f := fun (ν : Measure X) (_ : IsProbabilityMeasure ν) ↦ channelMutualInfo ν κ) μ hμ)
      (iSup₂_le hmax)⟩⟩

/-- **Input-constrained Markov channel capacity** $C_S(\kappa) = \sup_{\mu \in S} I(\mu, \kappa)$
over all input probability measures $\mu \in S$. -/
noncomputable def constrainedChannelCapacity (S : Set (Measure X)) (κ : Kernel X Y) : ℝ≥0∞ :=
  ⨆ (μ : Measure X) (_ : μ ∈ S) (_ : IsProbabilityMeasure μ), channelMutualInfo μ κ

/-- Definitional unfolding of `constrainedChannelCapacity`. -/
theorem constrainedChannelCapacity_def (S : Set (Measure X)) (κ : Kernel X Y) :
    constrainedChannelCapacity S κ =
      ⨆ (μ : Measure X) (_ : μ ∈ S) (_ : IsProbabilityMeasure μ), channelMutualInfo μ κ := by rfl

/-- Every admissible input probability measure $\mu \in S$ achieves mutual information at most
`constrainedChannelCapacity S κ`. -/
theorem channelMutualInfo_le_constrainedChannelCapacity {S : Set (Measure X)} (κ : Kernel X Y)
    {μ : Measure X} (hμ : μ ∈ S) [hprob : IsProbabilityMeasure μ] :
    channelMutualInfo μ κ ≤ constrainedChannelCapacity S κ := by
  rw [constrainedChannelCapacity_def]
  exact le_iSup₂_of_le μ hμ (le_iSup (fun _ : IsProbabilityMeasure μ ↦ channelMutualInfo μ κ) hprob)

/-- An input measure $\mu$ is **constrained-capacity-achieving** on $S$ for $\kappa$ if $\mu \in S$
is a probability measure attaining `constrainedChannelCapacity S κ`. -/
def IsConstrainedCapacityAchieving (S : Set (Measure X)) (κ : Kernel X Y) (μ : Measure X) : Prop :=
  μ ∈ S ∧ IsProbabilityMeasure μ ∧ channelMutualInfo μ κ = constrainedChannelCapacity S κ

/-- Definitional unfolding of `IsConstrainedCapacityAchieving`. -/
theorem isConstrainedCapacityAchieving_def (S : Set (Measure X)) (κ : Kernel X Y)
    (μ : Measure X) :
    IsConstrainedCapacityAchieving S κ μ =
      (μ ∈ S ∧ IsProbabilityMeasure μ ∧
        channelMutualInfo μ κ = constrainedChannelCapacity S κ) := by rfl

/-- Characterization of `IsConstrainedCapacityAchieving`. -/
@[simp, grind =]
theorem isConstrainedCapacityAchieving_iff {S : Set (Measure X)} {κ : Kernel X Y} {μ : Measure X} :
    IsConstrainedCapacityAchieving S κ μ ↔
      μ ∈ S ∧ IsProbabilityMeasure μ ∧ channelMutualInfo μ κ = constrainedChannelCapacity S κ := by
  rfl

/-- An input measure is constrained-capacity-achieving on `S` iff `μ ∈ S` is a probability measure
maximizing `channelMutualInfo · κ` over all probability measures in `S`. -/
theorem isConstrainedCapacityAchieving_iff_forall_le {S : Set (Measure X)} {κ : Kernel X Y}
    {μ : Measure X} :
    IsConstrainedCapacityAchieving S κ μ ↔ μ ∈ S ∧ IsProbabilityMeasure μ ∧
      ∀ ν ∈ S, IsProbabilityMeasure ν → channelMutualInfo ν κ ≤ channelMutualInfo μ κ := by
  rw [isConstrainedCapacityAchieving_iff, constrainedChannelCapacity_def]
  refine ⟨fun ⟨hμS, hμP, heq⟩ ↦ ⟨hμS, hμP, fun ν hνS hνP ↦ heq ▸
    le_iSup₂_of_le ν hνS (le_iSup (fun _ : IsProbabilityMeasure ν ↦ channelMutualInfo ν κ) hνP)⟩,
    fun ⟨hμS, hμP, hmax⟩ ↦ ⟨hμS, hμP, le_antisymm
      (le_iSup₂_of_le μ hμS (le_iSup (fun _ : IsProbabilityMeasure μ ↦ channelMutualInfo μ κ) hμP))
      (iSup₂_le fun ν hνS ↦ iSup_le fun hνP ↦ hmax ν hνS hνP)⟩⟩

/-- Over `Set.univ`, `constrainedChannelCapacity` reduces to `channelCapacity`. -/
@[simp]
theorem constrainedChannelCapacity_univ (κ : Kernel X Y) :
    constrainedChannelCapacity Set.univ κ = channelCapacity κ := by
  simp [constrainedChannelCapacity_def, channelCapacity_def]

/-- Over `Set.univ`, `IsConstrainedCapacityAchieving` reduces to `IsCapacityAchieving`. -/
theorem isConstrainedCapacityAchieving_univ_iff {κ : Kernel X Y} {μ : Measure X} :
    IsConstrainedCapacityAchieving Set.univ κ μ ↔ IsCapacityAchieving κ μ := by simp

private lemma mutualInfo_le_ofReal_log_card_fst [Fintype X] [DiscreteMeasurableSpace X]
    [Nonempty X] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  let u : Measure X := (PMF.uniformFintype X).toMeasure
  let c : ℝ≥0 := (Fintype.card X : ℝ≥0)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hdom : (c : ℝ≥0∞) • ρ ≤ u.prod ρ.snd := by
    refine Measure.le_iff.2 fun E hE ↦ ?_
    let S : X → Set (X × Y) := fun x ↦ ({x} : Set X) ×ˢ (Prod.mk x ⁻¹' E)
    have hS_meas : ∀ x : X, MeasurableSet (S x) :=
      fun x ↦ (measurableSet_singleton x).prod (measurable_prodMk_left hE)
    have hS_disj : Pairwise fun x₁ x₂ ↦ Disjoint (S x₁) (S x₂) := fun _ _ hne ↦
      Set.disjoint_left.2 fun _ hp₁ hp₂ ↦
        hne ((Set.mem_singleton_iff.1 hp₁.1).symm.trans (Set.mem_singleton_iff.1 hp₂.1))
    have hE_eq : (⋃ x : X, S x) = E := by ext ⟨x, y⟩; simp [S]
    rw [← hE_eq, smul_apply, smul_eq_mul, measure_iUnion hS_disj hS_meas,
      measure_iUnion hS_disj hS_meas, tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Measure.prod_prod, (PMF.uniformFintype X).toMeasure_apply_singleton x
      (measurableSet_singleton x), PMF.uniformFintype_apply,
      show ((Fintype.card X : ℝ≥0∞)⁻¹) = c by simp [c]]
    gcongr
    rw [Measure.snd_apply (measurable_prodMk_left hE)]
    exact measure_mono fun _ hp ↦ hp.2
  have hkl := klDiv_le_of_smul_le_right (Q := ρ) (P := ρ) (R := u.prod ρ.snd) hc_pos hdom
  rw [klDiv_self, add_zero, show -Real.log (c : ℝ) = Real.log (Fintype.card X) by
    simp [c, Real.log_inv]] at hkl
  exact (le_self_add.trans (klDiv_prod_snd_eq_mutualInfo_add ρ u).symm.le).trans hkl

/-- On any finite discrete input alphabet $X$, `channelCapacity κ` is finite. -/
theorem channelCapacity_ne_top [Finite X] [DiscreteMeasurableSpace X]
    (κ : Kernel X Y) [IsMarkovKernel κ] : channelCapacity κ ≠ ∞ := by
  by_cases hX : IsEmpty X
  · have hno : ∀ μ : Measure X, ¬ IsProbabilityMeasure μ := fun μ hμ ↦
      IsProbabilityMeasure.ne_zero μ (Subsingleton.elim μ 0)
    rw [channelCapacity_def]
    simp [hno]
  · rw [not_isEmpty_iff] at hX
    cases nonempty_fintype X
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.log (Fintype.card X)))
      ENNReal.ofReal_ne_top ?_
    rw [channelCapacity_def]
    refine iSup₂_le fun μ _ ↦ ?_
    rw [channelMutualInfo_def]
    exact mutualInfo_le_ofReal_log_card_fst (μ ⊗ₘ κ)

/-- On nonempty finite discrete input and output alphabets, every Markov channel admits a
capacity-achieving input probability measure. -/
theorem exists_isCapacityAchieving [Finite X] [DiscreteMeasurableSpace X] [Nonempty X]
    [Finite Y] [DiscreteMeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∃ μ : Measure X, IsCapacityAchieving κ μ := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  let Φ : (X → ℝ) → ℝ := fun p ↦ (∑ x : X, Real.negMulLog (p x)) +
    (∑ y : Y, Real.negMulLog (∑ x : X, p x * (κ x).real {y})) -
    ∑ x : X, ∑ y : Y, Real.negMulLog (p x * (κ x).real {y})
  have hΦ_cont : Continuous Φ := by fun_prop
  let Δ : Set (X → ℝ) := (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {p | ∑ x : X, p x = 1}
  have hΔ_comp : IsCompact Δ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hΔ_ne : Δ.Nonempty := by
    classical
    exact ⟨Pi.single x₀ 1, ⟨fun x _ ↦ by by_cases h : x = x₀ <;> simp [h], by simp⟩⟩
  obtain ⟨p_star, hp_star_mem, hp_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hΦ_cont.continuousOn
  let mkMeas : (X → ℝ) → Measure X := fun p ↦ ∑ x : X, ENNReal.ofReal (p x) • Measure.dirac x
  have hprob_of_mem : ∀ {p : X → ℝ}, p ∈ Δ → IsProbabilityMeasure (mkMeas p) := by
    intro p ⟨hp_box, hp_sum⟩
    refine ⟨?_⟩
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hp_box x trivial).1), hp_sum, ENNReal.ofReal_one]
  have hreal_singleton : ∀ {p : X → ℝ}, p ∈ Δ → ∀ x : X, (mkMeas p).real {x} = p x := by
    intro p ⟨hp_box, _⟩ x
    rw [Measure.real, sum_real_dirac_apply_singleton p (Finset.mem_univ x),
      ENNReal.toReal_ofReal (hp_box x trivial).1]
  have hmut_eq_Φ : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      channelMutualInfo μ κ = ENNReal.ofReal (Φ fun x ↦ μ.real {x}) := by
    intro μ _
    rw [channelMutualInfo_def, ← ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype (μ ⊗ₘ κ)),
      toReal_mutualInfo_eq (μ ⊗ₘ κ)]
    congr 1
    have hjoint : ∀ (x : X) (y : Y), (μ ⊗ₘ κ).real {(x, y)} = μ.real {x} * (κ x).real {y} := by
      intro x y
      have hset : ∫⁻ z in ({x} : Set X), κ z {y} ∂μ = ∫⁻ _ in ({x} : Set X), κ x {y} ∂μ :=
        setLIntegral_congr_fun (measurableSet_singleton x) fun z hz ↦ by
          rw [Set.mem_singleton_iff.1 hz]
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.compProd_apply_prod
        (measurableSet_singleton x) (measurableSet_singleton y), hset, setLIntegral_const,
        ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
    have hsnd : ∀ y : Y, (μ ⊗ₘ κ).snd.real {y} = ∑ x : X, μ.real {x} * (κ x).real {y} := fun y ↦ by
      rw [Measure.snd_compProd, Measure.real,
        Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
    rw [Measure.fst_compProd, shannonEntropyReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [hsnd, hjoint]; rfl
  let μ_star : Measure X := mkMeas p_star
  have hμ_star_prob : IsProbabilityMeasure μ_star := hprob_of_mem hp_star_mem
  refine ⟨μ_star, isCapacityAchieving_iff_forall_le.2 ⟨hμ_star_prob, fun ν hν ↦ ?_⟩⟩
  have hq_mem : (fun x ↦ ν.real {x}) ∈ Δ := by
    refine ⟨fun x _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩
    have h := congrArg (fun m : Measure X ↦ (m Set.univ).toReal) (measure_eq_sum_real_dirac ν)
    simp only [finset_sum_measure_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg), measure_univ,
      ENNReal.toReal_one] at h
    exact h.symm
  rw [@hmut_eq_Φ ν hν, @hmut_eq_Φ μ_star hμ_star_prob, funext (hreal_singleton hp_star_mem)]
  exact ENNReal.ofReal_le_ofReal (hp_max hq_mem)

end ChannelCapacity

/-! ### Injective, input-identifiable, and law-identifiable channels -/

section Identifiability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A channel $\kappa : \mathrm{Kernel}\,X\,Y$ is **injective** if distinct inputs induce distinct
output measures: $\kappa(x_1) = \kappa(x_2) \implies x_1 = x_2$. -/
def IsInjectiveChannel (κ : Kernel X Y) : Prop := Function.Injective κ

/-- Definitional unfolding of `IsInjectiveChannel`. -/
theorem isInjectiveChannel_def (κ : Kernel X Y) :
    IsInjectiveChannel κ = Function.Injective κ := by rfl

/-- Characterization of `IsInjectiveChannel`. -/
@[simp, grind =]
theorem isInjectiveChannel_iff {κ : Kernel X Y} :
    IsInjectiveChannel κ ↔ Function.Injective κ := by rfl

/-- A channel $\kappa : \mathrm{Kernel}\,X\,Y$ is **input-identifiable** if the family of real
output probability functions $B \mapsto (\kappa(x))_{\mathbb{R}}(B)$ on measurable events
$B \subseteq Y$ is linearly independent over $\mathbb{R}$. -/
def IsInputIdentifiableChannel (κ : Kernel X Y) : Prop :=
  LinearIndependent ℝ (fun (x : X) (B : {B : Set Y // MeasurableSet B}) ↦ (κ x).real B.1)

/-- Definitional unfolding of `IsInputIdentifiableChannel`. -/
theorem isInputIdentifiableChannel_def (κ : Kernel X Y) :
    IsInputIdentifiableChannel κ =
      LinearIndependent ℝ (fun (x : X) (B : {B : Set Y // MeasurableSet B}) ↦ (κ x).real B.1) := by
  rfl

/-- Characterization of `IsInputIdentifiableChannel`. -/
@[simp, grind =]
theorem isInputIdentifiableChannel_iff {κ : Kernel X Y} :
    IsInputIdentifiableChannel κ ↔
      LinearIndependent ℝ (fun (x : X) (B : {B : Set Y // MeasurableSet B}) ↦ (κ x).real B.1) := by
  rfl

/-- A channel $\kappa : \mathrm{Kernel}\,X\,Y$ is **law-identifiable** if distinct input probability
measures induce distinct output measures: $\kappa \circ_m \mu_1 = \kappa \circ_m \mu_2 \implies
\mu_1 = \mu_2$. -/
def IsLawIdentifiableChannel (κ : Kernel X Y) : Prop :=
  ∀ ⦃μ₁ μ₂ : Measure X⦄,
    IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ → κ ∘ₘ μ₁ = κ ∘ₘ μ₂ → μ₁ = μ₂

/-- Definitional unfolding of `IsLawIdentifiableChannel`. -/
theorem isLawIdentifiableChannel_def (κ : Kernel X Y) :
    IsLawIdentifiableChannel κ = ∀ ⦃μ₁ μ₂ : Measure X⦄,
      IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ → κ ∘ₘ μ₁ = κ ∘ₘ μ₂ → μ₁ = μ₂ := by rfl

/-- Characterization of `IsLawIdentifiableChannel`. -/
@[simp, grind =]
theorem isLawIdentifiableChannel_iff {κ : Kernel X Y} :
    IsLawIdentifiableChannel κ ↔ ∀ ⦃μ₁ μ₂ : Measure X⦄,
      IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ → κ ∘ₘ μ₁ = κ ∘ₘ μ₂ → μ₁ = μ₂ := by rfl

/-- Every input-identifiable channel is injective. -/
theorem IsInputIdentifiableChannel.isInjectiveChannel {κ : Kernel X Y}
    (h : IsInputIdentifiableChannel κ) : IsInjectiveChannel κ := by
  rw [isInjectiveChannel_iff]
  intro x₁ x₂ hx
  exact (isInputIdentifiableChannel_iff.1 h).injective (by ext B; rw [hx])

/-- Every law-identifiable Markov channel on a measurable-singleton input space is injective. -/
theorem IsLawIdentifiableChannel.isInjectiveChannel [MeasurableSingletonClass X]
    {κ : Kernel X Y} (h : IsLawIdentifiableChannel κ) :
    IsInjectiveChannel κ := by
  rw [isInjectiveChannel_iff]
  intro x₁ x₂ hx
  by_contra hne
  have hcomp : κ ∘ₘ Measure.dirac x₁ = κ ∘ₘ Measure.dirac x₂ := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      lintegral_dirac' x₁ (Kernel.measurable_coe κ hs),
      lintegral_dirac' x₂ (Kernel.measurable_coe κ hs), hx]
  have h1 := isLawIdentifiableChannel_iff.1 h inferInstance inferInstance hcomp
  have h2 := congrArg (fun μ : Measure X ↦ μ {x₁}) h1
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.2 (Ne.symm hne))] at h2

/-- On a countable output space with measurable singletons, input identifiability of a Markov
channel is equivalent to linear independence of $y \mapsto (\kappa(x))_{\mathbb{R}}(\{y\})$. -/
theorem isInputIdentifiableChannel_iff_singleton [Countable Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} [IsMarkovKernel κ] :
    IsInputIdentifiableChannel κ ↔ LinearIndependent ℝ (fun (x : X) (y : Y) ↦ (κ x).real {y}) := by
  rw [isInputIdentifiableChannel_iff, linearIndependent_iff', linearIndependent_iff']
  refine ⟨fun h s g hg x hx ↦ h s g ?_ x hx, fun h s g hg x hx ↦ h s g ?_ x hx⟩
  · ext ⟨B, _⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hdisj : Pairwise fun b₁ b₂ : B ↦ Disjoint ({b₁.1} : Set Y) {b₂.1} :=
      fun _ _ hne ↦ Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hne)
    have hsum_B : ∀ x' : X, (κ x').real B = ∑' b : B, (κ x').real {b.1} := fun x' ↦ by
      have heq : κ x' B = ∑' b : B, κ x' {b.1} := by
        conv_lhs => rw [show B = ⋃ b : B, ({b.1} : Set Y) by ext y; simp]
        exact measure_iUnion hdisj fun b ↦ measurableSet_singleton b.1
      rw [Measure.real, heq, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]; rfl
    have hsumm : ∀ x' : X, Summable fun b : B ↦ g x' * (κ x').real {b.1} := fun x' ↦
      Summable.mul_left (g x') <| ENNReal.summable_toReal <|
        ne_top_of_le_ne_top (measure_ne_top (κ x') Set.univ) <| by
          rw [← measure_iUnion hdisj fun b ↦ measurableSet_singleton b.1]
          exact measure_mono (Set.subset_univ _)
    simp_rw [hsum_B, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun x' _ ↦ hsumm x')]
    have hzero_fun : (fun b : B ↦ ∑ i ∈ s, g i * (κ i).real {b.1}) = fun _ ↦ 0 := by
      ext b; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg b.1
    rw [hzero_fun, tsum_zero]
  · ext y
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg ⟨{y}, measurableSet_singleton y⟩

/-- Every law-identifiable Markov channel on a measurable-singleton input space is
input-identifiable. -/
theorem IsLawIdentifiableChannel.isInputIdentifiableChannel [MeasurableSingletonClass X]
    {κ : Kernel X Y} [IsMarkovKernel κ] (h : IsLawIdentifiableChannel κ) :
    IsInputIdentifiableChannel κ := by
  rw [isLawIdentifiableChannel_iff] at h
  rw [isInputIdentifiableChannel_iff, linearIndependent_iff']
  intro s g hg x₀ hx₀
  by_contra hx₀_ne
  have hsum_zero : ∑ x ∈ s, g x = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, probReal_univ] using
      congrFun hg ⟨Set.univ, MeasurableSet.univ⟩
  let gp : X → ℝ := fun x ↦ max (g x) 0
  let gn : X → ℝ := fun x ↦ max (-g x) 0
  have hsub : ∀ x : X, gp x - gn x = g x := fun x ↦ max_zero_sub_eq_self (g x)
  have hgp_nn : ∀ x : X, 0 ≤ gp x := fun x ↦ le_max_right (g x) 0
  have hgn_nn : ∀ x : X, 0 ≤ gn x := fun x ↦ le_max_right (-g x) 0
  have hsum_eq : ∑ x ∈ s, gp x = ∑ x ∈ s, gn x := by
    have h1 : ∑ x ∈ s, (gp x - gn x) = 0 := by simp_rw [hsub]; exact hsum_zero
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h1
  let S : ℝ := ∑ x ∈ s, gp x
  have hS_pos : 0 < S := by
    rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
    · exact (lt_max_of_lt_left (neg_pos.2 hlt)).trans_le
        ((Finset.single_le_sum (fun x _ ↦ hgn_nn x) hx₀).trans_eq hsum_eq.symm)
    · exact (lt_max_of_lt_left hgt).trans_le (Finset.single_le_sum (fun x _ ↦ hgp_nn x) hx₀)
  let μ₁ : Measure X := ∑ x ∈ s, ENNReal.ofReal (gp x / S) • Measure.dirac x
  let μ₂ : Measure X := ∑ x ∈ s, ENNReal.ofReal (gn x / S) • Measure.dirac x
  have hprob_of_sum : ∀ (w : X → ℝ), (∀ x, 0 ≤ w x) → ∑ x ∈ s, w x = S →
      IsProbabilityMeasure (∑ x ∈ s, ENNReal.ofReal (w x / S) • Measure.dirac x) := by
    intro w hw hws
    refine ⟨?_⟩
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hw x) hS_pos.le),
      ← Finset.sum_div, hws, div_self hS_pos.ne', ENNReal.ofReal_one]
  have hprob₁ : IsProbabilityMeasure μ₁ := hprob_of_sum gp hgp_nn rfl
  have hprob₂ : IsProbabilityMeasure μ₂ := hprob_of_sum gn hgn_nn hsum_eq.symm
  have hcomp : κ ∘ₘ μ₁ = κ ∘ₘ μ₂ := by
    ext B hB
    have hbind : ∀ (w : X → ℝ), (∀ x, 0 ≤ w x) →
        (κ ∘ₘ ∑ x ∈ s, ENNReal.ofReal (w x / S) • Measure.dirac x) B =
          ENNReal.ofReal (∑ x ∈ s, w x / S * (κ x).real B) := fun w hw ↦ by
      rw [Measure.bind_apply hB κ.aemeasurable, lintegral_finset_sum_measure']
      simp_rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe κ hB), smul_eq_mul]
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun x _ ↦ mul_nonneg (div_nonneg (hw x) hS_pos.le) measureReal_nonneg)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [ENNReal.ofReal_mul (div_nonneg (hw x) hS_pos.le), Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hbind gp hgp_nn, hbind gn hgn_nn]
    congr 1
    have hB0 : ∑ x ∈ s, g x * (κ x).real B = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg ⟨B, hB⟩
    have hdiff : (∑ x ∈ s, gp x / S * (κ x).real B) - ∑ x ∈ s, gn x / S * (κ x).real B =
        S⁻¹ * ∑ x ∈ s, g x * (κ x).real B := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← hsub x]; ring
    rw [hB0, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  have hval := congrArg (fun m : Measure X ↦ (m {x₀}).toReal) (h hprob₁ hprob₂ hcomp)
  simp only [μ₁, μ₂, sum_real_dirac_apply_singleton _ hx₀,
    ENNReal.toReal_ofReal (div_nonneg (hgp_nn x₀) hS_pos.le),
    ENNReal.toReal_ofReal (div_nonneg (hgn_nn x₀) hS_pos.le)] at hval
  have hp_eq_n : gp x₀ = gn x₀ := (div_left_inj₀ hS_pos.ne').1 hval
  exact hx₀_ne (by linarith [hsub x₀])

/-- On a finite discrete input space, law identifiability and linear-algebraic input
identifiability of a Markov channel are equivalent. -/
theorem isLawIdentifiableChannel_iff_isInputIdentifiableChannel [Finite X]
    [DiscreteMeasurableSpace X] {κ : Kernel X Y} [IsMarkovKernel κ] :
    IsLawIdentifiableChannel κ ↔ IsInputIdentifiableChannel κ := by
  cases nonempty_fintype X
  refine ⟨fun h ↦ h.isInputIdentifiableChannel, ?_⟩
  rw [isLawIdentifiableChannel_iff, isInputIdentifiableChannel_iff, Fintype.linearIndependent_iff]
  intro h μ₁ μ₂ h₁ h₂ hcomp
  have hreal_bind : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (B : Set Y),
      MeasurableSet B → (κ ∘ₘ μ).real B = ∑ x : X, μ.real {x} * (κ x).real B := fun μ _ B hB ↦ by
    rw [Measure.real, Measure.bind_apply hB κ.aemeasurable, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
  have hzero : ∑ x : X, (μ₁.real {x} - μ₂.real {x}) •
      (fun B : {B : Set Y // MeasurableSet B} ↦ (κ x).real B.1) = 0 := by
    ext ⟨B, hB⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← @hreal_bind μ₁ h₁ B hB, ← @hreal_bind μ₂ h₂ B hB, hcomp, sub_self]
  have coeff_eq : ∀ x : X, μ₁.real {x} = μ₂.real {x} :=
    fun x ↦ sub_eq_zero.1 (h (fun x' ↦ μ₁.real {x'} - μ₂.real {x'}) hzero x)
  rw [measure_eq_sum_real_dirac μ₁, measure_eq_sum_real_dirac μ₂]
  simp_rw [coeff_eq]

/-- For a law-identifiable Markov channel of finite capacity, the capacity-achieving input
probability distribution is unique whenever it exists. -/
theorem eq_of_isCapacityAchieving_of_isLawIdentifiableChannel
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {κ : Kernel X Y} [IsMarkovKernel κ]
    (hId : IsLawIdentifiableChannel κ) (hfin : channelCapacity κ ≠ ∞)
    {μ₁ μ₂ : Measure X} (h₁ : IsCapacityAchieving κ μ₁) (h₂ : IsCapacityAchieving κ μ₂) :
    μ₁ = μ₂ := by
  obtain ⟨hprob₁, hmax₁⟩ := isCapacityAchieving_iff_forall_le.1 h₁
  obtain ⟨hprob₂, heq₂⟩ := isCapacityAchieving_iff.1 h₂
  have heq₁ : channelMutualInfo μ₁ κ = channelCapacity κ := (isCapacityAchieving_iff.1 h₁).2
  exact isLawIdentifiableChannel_iff.1 hId hprob₁ hprob₂
    (@eq_comp_of_achieves_capacity_of_forall X Y _ _ _ κ _ μ₁ μ₂ hprob₁ hprob₂
      (heq₁.symm ▸ hfin) hmax₁ (heq₂.trans heq₁.symm))

/-- On a finite discrete input alphabet, an input-identifiable Markov channel of finite capacity
has at most one capacity-achieving input probability distribution. -/
theorem eq_of_isCapacityAchieving_of_isInputIdentifiableChannel [Finite X]
    [DiscreteMeasurableSpace X] {κ : Kernel X Y} [IsMarkovKernel κ]
    (hId : IsInputIdentifiableChannel κ) (hfin : channelCapacity κ ≠ ∞)
    {μ₁ μ₂ : Measure X} (h₁ : IsCapacityAchieving κ μ₁) (h₂ : IsCapacityAchieving κ μ₂) :
    μ₁ = μ₂ :=
  eq_of_isCapacityAchieving_of_isLawIdentifiableChannel
    (isLawIdentifiableChannel_iff_isInputIdentifiableChannel.2 hId) hfin h₁ h₂

/-- Over a convex input constraint set `S`, a law-identifiable Markov channel of finite constrained
capacity has at most one constrained-capacity-achieving input probability distribution. -/
theorem eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {S : Set (Measure X)}
    {κ : Kernel X Y} [IsMarkovKernel κ]
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure X⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    (hId : IsLawIdentifiableChannel κ) (hfin : constrainedChannelCapacity S κ ≠ ∞)
    {μ₁ μ₂ : Measure X} (h₁ : IsConstrainedCapacityAchieving S κ μ₁)
    (h₂ : IsConstrainedCapacityAchieving S κ μ₂) :
    μ₁ = μ₂ := by
  obtain ⟨hS₁, hprob₁, hmax₁⟩ := isConstrainedCapacityAchieving_iff_forall_le.1 h₁
  obtain ⟨hS₂, hprob₂, heq₂⟩ := isConstrainedCapacityAchieving_iff.1 h₂
  have heq₁ : channelMutualInfo μ₁ κ = constrainedChannelCapacity S κ :=
    (isConstrainedCapacityAchieving_iff.1 h₁).2.2
  exact isLawIdentifiableChannel_iff.1 hId hprob₁ hprob₂
    (@eq_comp_of_achieves_capacity X Y _ _ _ κ _ S hS_conv μ₁ μ₂ hprob₁ hprob₂ hS₁ hS₂
      (heq₁.symm ▸ hfin) hmax₁ (heq₂.trans heq₁.symm))

/-- Finite-input specialization of
`eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel`. -/
theorem eq_of_isConstrainedCapacityAchieving_of_isInputIdentifiableChannel [Finite X]
    [DiscreteMeasurableSpace X] {S : Set (Measure X)} {κ : Kernel X Y} [IsMarkovKernel κ]
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure X⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    (hId : IsInputIdentifiableChannel κ) (hfin : constrainedChannelCapacity S κ ≠ ∞)
    {μ₁ μ₂ : Measure X} (h₁ : IsConstrainedCapacityAchieving S κ μ₁)
    (h₂ : IsConstrainedCapacityAchieving S κ μ₂) :
    μ₁ = μ₂ :=
  eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel hS_conv
    (isLawIdentifiableChannel_iff_isInputIdentifiableChannel.2 hId) hfin h₁ h₂

end Identifiability

end Papers.arxiv_2606_09698
