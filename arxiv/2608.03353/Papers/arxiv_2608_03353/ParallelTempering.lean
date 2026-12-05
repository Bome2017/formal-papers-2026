module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03353.EventualDensity
public import Papers.arxiv_2608_03353.ParallelTemperingKernels

/-!
# Parallel Tempering: Singularity, Total-Variation Convergence, and Scope

This module formalizes the singularity of replica exchange (parallel tempering), quantitative
minorization and total-variation convergence for parallel tempering and general indexed-family
convex perturbations of the parallel update kernel, and the zero swap-weight scope analysis on a
`K`-replica product measurable space `(𝓨^K, 𝓑_𝓨^{⊗ K})` under standard Lean axioms.

Because an accepted swap deposits a Dirac atom at a permuted configuration `ς_{kl} x` rather than
at the starting configuration `x`, when the reference measure `λ_0` is singleton-free and `ω > 0`
every positive iterate `T^n_x` retains strictly positive singular mass relative to `π = ⨂_k π_k`
and violates all three density hypotheses `(D)`, `(M)`, and `(E)`. Nevertheless, telescoping
monotonicity of finite product measures supplies a global one-step `π`-minorant from the parallel
update component alone, yielding `(P)`, `(S)`, geometric decay `(1 - c)^n` of singular mass with
`c = (1 - ω) (θ^-)^K`, uniqueness of `π`, and total-variation convergence from every initial
probability measure, both for parallel tempering and for arbitrary invariant indexed-family convex
perturbations `(1 - ω) R + ∑_i ϖ_i V_i` of the parallel update kernel.

## Main declarations

* `Papers.arxiv_2608_03353.pow_parallelTemperingKernel_singleton_ge`,
  `Papers.arxiv_2608_03353.pow_parallelTemperingKernel_singleton_pos`,
  `Papers.arxiv_2608_03353.singularMass_parallelTempering_pow_pos`,
  `Papers.arxiv_2608_03353.not_hasPositiveDensity_parallelTempering`,
  `Papers.arxiv_2608_03353.not_hasAtomPlusDensity_parallelTempering`,
  `Papers.arxiv_2608_03353.not_hasEventualPositiveDensity_parallelTempering`, and
  `Papers.arxiv_2608_03353.parallelTempering_singular`: quantitative swap-trajectory lower bound,
  positivity of singular mass along all iterates, and simultaneous failure of `(D)`, `(M)`, and
  `(E)` for `ω ∈ (0, 1)` on atomless spaces.
* `Papers.arxiv_2608_03353.temperingMinorant`,
  `Papers.arxiv_2608_03353.perturbedProductKernel`,
  `Papers.arxiv_2608_03353.convergence_of_minorized_parallelUpdate`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_perturbedProductKernel`: product minorant
  density and general single-kernel perturbed product convergence theorem.
* `Papers.arxiv_2608_03353.familyPerturbedProductKernel`,
  `Papers.arxiv_2608_03353.isMarkovKernel_familyPerturbedProductKernel`,
  `Papers.arxiv_2608_03353.familyPerturbedProductKernel_invariant`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_familyPerturbedProductKernel`:
  indexed-family convex perturbation `(1 - ω) R + ∑_i ϖ_i V_i` and its invariance, singular-mass
  bound, uniqueness, and total-variation convergence.
* `Papers.arxiv_2608_03353.minorant_and_ae_slice_of_hasAtomPlusDensityWith`,
  `Papers.arxiv_2608_03353.singularMass_parallelTempering_pow_le`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_parallelTempering`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity`:
  bridge from `(M)` to minorant hypotheses and specialization to parallel tempering.
* `Papers.arxiv_2608_03353.parallelTempering_zero_weight_hasPositiveDensity`,
  `Papers.arxiv_2608_03353.halfResetKernel`, and
  `Papers.arxiv_2608_03353.not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval`: zero
  swap-weight `(D)` preservation and two-replica `[0, 1]^2` counterexample showing `R = R_0 ⊗ R_1`
  need not satisfy `(M)`.

## Source correspondence

* `\label{lem:temperingsingular}` — `pow_parallelTemperingKernel_singleton_ge`,
  `pow_parallelTemperingKernel_singleton_pos`, `singularMass_parallelTempering_pow_pos`,
  `not_hasPositiveDensity_parallelTempering`, `not_hasAtomPlusDensity_parallelTempering`,
  `not_hasEventualPositiveDensity_parallelTempering`, and `parallelTempering_singular`.
* `\label{cor:tempering}`, and `\label{eq:temperingmass}` —
  `temperingMinorant`, `convergence_of_minorized_parallelUpdate`, `perturbedProductKernel`,
  `tendsto_supTVDist_and_unique_perturbedProductKernel`,
  `minorant_and_ae_slice_of_hasAtomPlusDensityWith`, `singularMass_parallelTempering_pow_le`,
  `tendsto_supTVDist_and_unique_parallelTempering`, and
  `tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity`.
* `\label{rem:temperingtheta}` — `familyPerturbedProductKernel`,
  `isMarkovKernel_familyPerturbedProductKernel`, `familyPerturbedProductKernel_invariant`, and
  `tendsto_supTVDist_and_unique_familyPerturbedProductKernel`.
* `\label{rem:temperingsingularscope}` — `parallelTempering_zero_weight_hasPositiveDensity`,
  `halfResetKernel`, `halfResetKernel_hasAtomPlusDensityWith`, and
  `not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval`.

## Formalization Notes

* In Remark `\label{rem:temperingsingularscope}` (`arXiv:2608.03353v2`, Subsection 7.2), the main
  observation that `ω > 0` is required in Lemma `\label{lem:temperingsingular}` holds (as verified
  when the within-chain moves have unit moving probability `θ_k ≡ 1`, formalized in
  `parallelTempering_zero_weight_hasPositiveDensity`). However, the parenthetical remark that for
  `ω = 0` the `K`-fold product `R = ⨂_{k=1}^K R_k` of kernels of shape `(M)` is itself of shape
  `(M)` with an atom at the starting point does not hold when `K ≥ 2`, `λ_0` is singleton-free, and
  `0 < θ_k < 1`: expanding `⨂_{k=1}^K (κ_k π_k + (1 - θ_k) δ_{x_k})` produces lower-dimensional
  coordinate-slice singular components (such as `κ_1 π_1 ⊗ (1 - θ_2) δ_{x_2}`), which assign
  positive mass to `π`-null sets avoiding `x`. This is demonstrated on `[0, 1]^2` under all
  standing assumptions of Subsection 7.2 in
  `not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval`; convergence at `ω = 0` is instead
  covered directly by Corollary `\label{cor:tempering}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Singularity of Parallel Tempering and Failure of `(D)`, `(M)`, `(E)` -/

section SingularityOfParallelTempering

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

theorem temperingTarget_singleton_zero {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (z : Fin K → 𝓨) :
    temperingTarget lam₀ p {z} = 0 := by
  have hnull : ∀ k : Fin K, NullSingletonClass (replicaTarget lam₀ p k) := fun k ↦ ⟨fun y ↦ by
    rw [replicaTarget_def, withDensity_apply _ (measurableSet_singleton y),
      Measure.restrict_singleton', lintegral_zero_measure]⟩
  have hsf : ∀ k : Fin K, SigmaFinite (replicaTarget lam₀ p k) := fun k ↦ by
    rw [replicaTarget_def]
    infer_instance
  rw [temperingTarget_def, Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin K))
    (NullSingletonClass.measure_singleton (z 0))

private theorem replicaSwapKernel_singleton_ge {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) (z : Fin K → 𝓨)
    [MeasurableSingletonClass (Fin K → 𝓨)] :
    (swapAcceptance p k l z : ℝ≥0∞) ≤
      replicaSwapKernel p hp_meas k l z {replicaSwap k l z} := by
  rw [replicaSwapKernel_apply_measurable _ _ _ _ _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _), Pi.one_apply, mul_one]
  exact le_self_add

private theorem symSwapKernel_singleton_ge {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) (z : Fin K → 𝓨)
    [MeasurableSingletonClass (Fin K → 𝓨)] :
    (swapAcceptance p k l z : ℝ≥0∞) ≤
      symSwapKernel p hp_meas s(k, l) z {replicaSwap k l z} := by
  rw [symSwapKernel_mk]
  exact replicaSwapKernel_singleton_ge p hp_meas k l z

private theorem one_step_swap_singleton_ge {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    {𝓢 : Finset (Sym2 (Fin K))} {k l : Fin K} (hkl : s(k, l) ∈ 𝓢)
    {ω : ℝ} (z : Fin K → 𝓨) [MeasurableSingletonClass (Fin K → 𝓨)] :
    ENNReal.ofReal (ω / (𝓢.card : ℝ)) * (swapAcceptance p k l z : ℝ≥0∞) ≤
      parallelTemperingKernel R p hp_meas 𝓢 ω z {replicaSwap k l z} := by
  rw [parallelTemperingKernel_apply_set]
  refine le_trans ?_ le_add_self
  refine mul_le_mul_right ?_ _
  calc
    (swapAcceptance p k l z : ℝ≥0∞) ≤
        symSwapKernel p hp_meas s(k, l) z {replicaSwap k l z} :=
      symSwapKernel_singleton_ge p hp_meas k l z
    _ ≤ ∑ e ∈ 𝓢, symSwapKernel p hp_meas e z {replicaSwap k l z} :=
      Finset.single_le_sum (f := fun e ↦ symSwapKernel p hp_meas e z {replicaSwap k l z})
        (fun _ _ ↦ bot_le) hkl

private theorem exists_ne_of_nullSingletonClass_prob
    (lam₀ : Measure 𝓨) [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : 𝓨 → ℝ≥0) (hp_int : ∫⁻ y, (p y : ℝ≥0∞) ∂lam₀ = 1) :
    ∃ y₀ y₁ : 𝓨, y₀ ≠ y₁ := by
  have hprob : IsProbabilityMeasure (lam₀.withDensity fun y ↦ (p y : ℝ≥0∞)) :=
    isProbabilityMeasure_withDensity hp_int
  have hnull : NullSingletonClass (lam₀.withDensity fun y ↦ (p y : ℝ≥0∞)) := ⟨fun y ↦ by
    rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton',
      lintegral_zero_measure]⟩
  have hne : (Set.univ : Set 𝓨).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : (lam₀.withDensity fun y ↦ (p y : ℝ≥0∞)) Set.univ = 0 := by rw [h, measure_empty]
    simp at h0
  obtain ⟨y₀, _⟩ := hne
  have hcompl_ne : ({y₀}ᶜ : Set 𝓨).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have huniv : (Set.univ : Set 𝓨) = {y₀} := by
      ext y
      simp only [mem_univ, mem_singleton_iff, true_iff]
      by_contra hy
      have hmem : y ∈ ({y₀}ᶜ : Set 𝓨) := hy
      rw [h] at hmem
      exact hmem
    have h1 : (lam₀.withDensity fun y ↦ (p y : ℝ≥0∞)) Set.univ = 0 := by
      rw [huniv, measure_singleton]
    simp at h1
  obtain ⟨y₁, hy₁⟩ := hcompl_ne
  exact ⟨y₀, y₁, Ne.symm hy₁⟩

/-- Quantitative lower bound along the alternating swap trajectory `z_n = (ς_{kl})^n x`:
`T^n({z_n} | x) ≥ (ω / |𝓢|)^n ∏_{m < n} a_{kl}(z_m)` whenever `{k, l} ∈ 𝓢`. -/
theorem pow_parallelTemperingKernel_singleton_ge {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    {𝓢 : Finset (Sym2 (Fin K))} {k l : Fin K} (hkl : s(k, l) ∈ 𝓢)
    (ω : ℝ) [MeasurableSingletonClass 𝓨] (x : Fin K → 𝓨) (n : ℕ) :
    ENNReal.ofReal (ω / (𝓢.card : ℝ)) ^ n *
        (∏ m ∈ Finset.range n,
          (swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0∞)) ≤
      ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x)
        {(replicaSwap k l)^[n] x} := by
  have _ : MeasurableSingletonClass (Fin K → 𝓨) := inferInstance
  set T := parallelTemperingKernel R p hp_meas 𝓢 ω
  induction n with
  | zero =>
    simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    let z : Fin K → 𝓨 := (replicaSwap k l)^[n] x
    let z' : Fin K → 𝓨 := replicaSwap k l z
    have hz' : (replicaSwap k l)^[n + 1] x = z' := Function.iterate_succ_apply' _ n x
    rw [hz', pow_succ, Finset.prod_range_succ]
    have hstep_eq : (T ^ (n + 1) : Kernel _ _) x = T ∘ₘ ((T ^ n : Kernel _ _) x) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
    have hbind_ge : ((T ^ n : Kernel _ _) x) {z} * T z {z'} ≤
        ((T ^ (n + 1) : Kernel _ _) x) {z'} := by
      rw [hstep_eq, Measure.bind_apply (measurableSet_singleton z') T.aemeasurable]
      calc
        ((T ^ n : Kernel _ _) x) {z} * T z {z'} =
            T z {z'} * ((T ^ n : Kernel _ _) x) {z} := mul_comm _ _
        _ = ∫⁻ _u in {z}, T z {z'} ∂((T ^ n : Kernel _ _) x) := (setLIntegral_const {z} _).symm
        _ = ∫⁻ u in {z}, T u {z'} ∂((T ^ n : Kernel _ _) x) :=
            setLIntegral_congr_fun (measurableSet_singleton z) fun u hu ↦ by
              rw [mem_singleton_iff.mp hu]
        _ ≤ ∫⁻ u, T u {z'} ∂((T ^ n : Kernel _ _) x) :=
            setLIntegral_le_lintegral _ _
    have hone : ENNReal.ofReal (ω / (𝓢.card : ℝ)) * (swapAcceptance p k l z : ℝ≥0∞) ≤ T z {z'} :=
      one_step_swap_singleton_ge R p hp_meas hkl z
    calc
      (ENNReal.ofReal (ω / (𝓢.card : ℝ)) ^ n * ENNReal.ofReal (ω / (𝓢.card : ℝ))) *
          ((∏ m ∈ Finset.range n, (swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0∞)) *
            (swapAcceptance p k l z : ℝ≥0∞)) =
          (ENNReal.ofReal (ω / (𝓢.card : ℝ)) ^ n *
              ∏ m ∈ Finset.range n, (swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0∞)) *
            (ENNReal.ofReal (ω / (𝓢.card : ℝ)) * (swapAcceptance p k l z : ℝ≥0∞)) := by
        ac_rfl
      _ ≤ ((T ^ n : Kernel _ _) x) {z} * T z {z'} := mul_le_mul' ih hone
      _ ≤ ((T ^ (n + 1) : Kernel _ _) x) {z'} := hbind_ge

/-- Along the alternating swap trajectory `z_n = (ς_{kl})^n x`, `T^n( {z_n} | x )` is strictly
positive whenever `ω > 0` and `{k, l} ∈ 𝓢`. -/
theorem pow_parallelTemperingKernel_singleton_pos {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    {𝓢 : Finset (Sym2 (Fin K))} {k l : Fin K} (hkl : s(k, l) ∈ 𝓢)
    {ω : ℝ} (hω₀ : 0 < ω)
    [MeasurableSingletonClass 𝓨] (x : Fin K → 𝓨) (n : ℕ) :
    0 < ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x)
      {(replicaSwap k l)^[n] x} := by
  have hcard_pos : (0 : ℝ) < (𝓢.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(k, l), hkl⟩)
  have hweight_pos : 0 < ENNReal.ofReal (ω / (𝓢.card : ℝ)) ^ n :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (div_pos hω₀ hcard_pos)) n
  have hprod_pos : 0 < ∏ m ∈ Finset.range n,
      (swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0∞) := by
    have hcast : (∏ m ∈ Finset.range n,
          (swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0∞)) =
        ((∏ m ∈ Finset.range n,
          swapAcceptance p k l ((replicaSwap k l)^[m] x) : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      rfl
    rw [hcast]
    exact ENNReal.coe_pos.mpr (Finset.prod_pos fun m _ ↦ swapAcceptance_pos hp_pos k l _)
  exact (ENNReal.mul_pos hweight_pos.ne' hprod_pos.ne').trans_le
    (pow_parallelTemperingKernel_singleton_ge R p hp_meas hkl ω x n)

/-- Positivity of singular mass along every iterate of parallel tempering: for `ω ∈ (0, 1)`,
`𝓢` nonempty, and `λ_0` singleton-free, `singularMass ((T ^ n) x) π > 0` for all `n` and `x`. -/
theorem singularMass_parallelTempering_pow_pos {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω < 1)
    (x : Fin K → 𝓨) (n : ℕ) :
    0 < singularMass (((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x))
      (temperingTarget lam₀ p) := by
  have _ : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
    isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀.le hω₁
  obtain ⟨e₀, he₀⟩ := h𝓢
  induction e₀ using Sym2.inductionOn with
  | _ k l =>
    let z : Fin K → 𝓨 := (replicaSwap k l)^[n] x
    have hsing_pos : 0 < ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x) {z} :=
      pow_parallelTemperingKernel_singleton_pos R p hp_meas hp_pos he₀ hω₀ x n
    have hπz : temperingTarget lam₀ p {z} = 0 :=
      temperingTarget_singleton_zero lam₀ p z
    have hle : (((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x).real {z}) ≤
        singularMass ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x)
          (temperingTarget lam₀ p) :=
      measureReal_le_singularMass_of_null hπz
    have hreal_pos :
        0 < ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x).real {z} :=
      ENNReal.toReal_pos hsing_pos.ne' (measure_ne_top _ _)
    exact hreal_pos.trans_le hle

/-- Failure of `(D)` (everywhere positive transition density) for parallel tempering on atomless
spaces when `ω ∈ (0, 1)`. -/
theorem not_hasPositiveDensity_parallelTempering {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    ¬ HasPositiveDensity (parallelTemperingKernel R p hp_meas 𝓢 ω) (temperingTarget lam₀ p) := by
  intro hD
  have _ : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
    isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀.le hω₁
  obtain ⟨y₀, _⟩ := exists_ne_of_nullSingletonClass_prob lam₀ (p 0) (hp_int 0)
  let x₀ : Fin K → 𝓨 := fun _ ↦ y₀
  have hsing : 0 < singularMass
      (((parallelTemperingKernel R p hp_meas 𝓢 ω ^ 1 : Kernel _ _) x₀))
      (temperingTarget lam₀ p) :=
    singularMass_parallelTempering_pow_pos lam₀ p hp_meas hp_pos hp_int R h𝓢 hω₀ hω₁ x₀ 1
  obtain ⟨t, _, _, hker⟩ := hD
  have hac : parallelTemperingKernel R p hp_meas 𝓢 ω x₀ ≪ temperingTarget lam₀ p :=
    Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ by
      rw [hker x₀ A hA, setLIntegral_measure_zero _ _ hπA]
  have h0 : singularMass ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ 1 : Kernel _ _) x₀)
      (temperingTarget lam₀ p) = 0 := by
    rw [pow_one, singularMass_eq_zero_iff]
    exact hac
  linarith

/-- Failure of `(E)` (eventually positive transition density) for parallel tempering on atomless
spaces when `ω ∈ (0, 1)`. -/
theorem not_hasEventualPositiveDensity_parallelTempering {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    ¬ HasEventualPositiveDensity (parallelTemperingKernel R p hp_meas 𝓢 ω)
      (temperingTarget lam₀ p) := by
  intro hE
  have _ : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
    isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀.le hω₁
  obtain ⟨y₀, _⟩ := exists_ne_of_nullSingletonClass_prob lam₀ (p 0) (hp_int 0)
  let x₀ : Fin K → 𝓨 := fun _ ↦ y₀
  obtain ⟨n, _, hmut⟩ := hE.forall_exists_mutualAbsCont x₀
  have hsing := singularMass_parallelTempering_pow_pos lam₀ p hp_meas hp_pos hp_int R h𝓢
    hω₀ hω₁ x₀ n
  have h0 : singularMass ((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x₀)
      (temperingTarget lam₀ p) = 0 :=
    (singularMass_eq_zero_iff _ _).mpr hmut.1
  linarith

/-- Failure of `(M)` (atom-plus-density at the starting state) for parallel tempering on atomless
spaces whenever `ω > 0` and `𝓢` contains at least one non-diagonal pair `{k, l}`. -/
theorem not_hasAtomPlusDensity_parallelTempering {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) (hdiag : ∀ e ∈ 𝓢, ¬ e.IsDiag)
    {ω : ℝ} (hω₀ : 0 < ω) :
    ¬ HasAtomPlusDensity (parallelTemperingKernel R p hp_meas 𝓢 ω)
      (temperingTarget lam₀ p) := by
  intro hM
  obtain ⟨e₀, he₀⟩ := h𝓢
  have hndiag : ¬ e₀.IsDiag := hdiag e₀ he₀
  induction e₀ using Sym2.inductionOn with
  | _ k l =>
    have hkl : k ≠ l := by simpa using hndiag
    obtain ⟨y₀, y₁, hy_ne⟩ := exists_ne_of_nullSingletonClass_prob lam₀ (p 0) (hp_int 0)
    let x : Fin K → 𝓨 := fun i ↦ if i = k then y₀ else y₁
    have hxk_ne_xl : x k ≠ x l := by
      simp [x, hkl.symm, hy_ne]
    have hswap_ne : replicaSwap k l x ≠ x := replicaSwap_ne_of_ne hxk_ne_xl
    let A : Set (Fin K → 𝓨) := {replicaSwap k l x}
    have hA_meas : MeasurableSet A := measurableSet_singleton _
    have hπA : temperingTarget lam₀ p A = 0 :=
      temperingTarget_singleton_zero lam₀ p (replicaSwap k l x)
    have hind0 : A.indicator (1 : (Fin K → 𝓨) → ℝ≥0∞) x = 0 :=
      indicator_of_notMem (by simp [A, hswap_ne.symm]) _
    obtain ⟨κ, hMκ⟩ := hM
    have hTA_zero : parallelTemperingKernel R p hp_meas 𝓢 ω x A = 0 := by
      rw [hMκ.apply_eq x hA_meas, setLIntegral_measure_zero _ _ hπA, zero_add, hind0, mul_zero]
    have hcard_pos : (0 : ℝ) < (𝓢.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(k, l), he₀⟩)
    have hweight_pos : 0 < ENNReal.ofReal (ω / (𝓢.card : ℝ)) :=
      ENNReal.ofReal_pos.mpr (div_pos hω₀ hcard_pos)
    have ha_pos : (0 : ℝ≥0∞) < (swapAcceptance p k l x : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (swapAcceptance_pos hp_pos k l x)
    have hTA_pos : 0 < parallelTemperingKernel R p hp_meas 𝓢 ω x A :=
      (ENNReal.mul_pos hweight_pos.ne' ha_pos.ne').trans_le
        (one_step_swap_singleton_ge R p hp_meas he₀ x)
    exact hTA_pos.ne' hTA_zero

/-- Combined singularity theorem for parallel tempering: for `ω ∈ (0, 1)` on an atomless
singleton-measurable space with a nonempty off-diagonal exchange set `𝓢`, every iterate `(T ^ n) x`
retains strictly positive singular mass relative to `π` and `T` satisfies none of `(D)`, `(M)`,
or `(E)`. -/
theorem parallelTempering_singular {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    [MeasurableSingletonClass 𝓨] [NullSingletonClass lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) (hdiag : ∀ e ∈ 𝓢, ¬ e.IsDiag)
    {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    (∀ (n : ℕ) (x : Fin K → 𝓨),
      0 < singularMass (((parallelTemperingKernel R p hp_meas 𝓢 ω ^ n : Kernel _ _) x))
        (temperingTarget lam₀ p)) ∧
      ¬ HasPositiveDensity (parallelTemperingKernel R p hp_meas 𝓢 ω)
          (temperingTarget lam₀ p) ∧
      ¬ HasAtomPlusDensity (parallelTemperingKernel R p hp_meas 𝓢 ω)
          (temperingTarget lam₀ p) ∧
      ¬ HasEventualPositiveDensity (parallelTemperingKernel R p hp_meas 𝓢 ω)
          (temperingTarget lam₀ p) :=
  ⟨fun n x ↦ singularMass_parallelTempering_pow_pos lam₀ p hp_meas hp_pos hp_int R h𝓢 hω₀ hω₁ x n,
   not_hasPositiveDensity_parallelTempering lam₀ p hp_meas hp_pos hp_int R h𝓢 hω₀ hω₁,
   not_hasAtomPlusDensity_parallelTempering lam₀ p hp_meas hp_pos hp_int R h𝓢 hdiag hω₀,
   not_hasEventualPositiveDensity_parallelTempering lam₀ p hp_meas hp_pos hp_int R h𝓢 hω₀ hω₁⟩

end SingularityOfParallelTempering

/-! ### Minorant Construction and Convergence of Perturbed Product Kernels -/

section ConvergenceOfParallelTempering

variable {𝓨 : Type*}

/-- Product minorant kernel density `κ_T(x, x') = (1 - ω) ∏_k κ_k(x_k, x'_k)` on `Fin K → 𝓨`. -/
noncomputable def temperingMinorant {K : ℕ} (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) (ω : ℝ)
    (x x' : Fin K → 𝓨) : ℝ≥0 :=
  Real.toNNReal (1 - ω) * ∏ k : Fin K, κ k (x k) (x' k)

theorem temperingMinorant_def {K : ℕ} (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) (ω : ℝ)
    (x x' : Fin K → 𝓨) :
    temperingMinorant κ ω x x' = Real.toNNReal (1 - ω) * ∏ k : Fin K, κ k (x k) (x' k) := rfl

variable [MeasurableSpace 𝓨]

@[fun_prop]
theorem measurable_temperingMinorant {K : ℕ} {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k))) (ω : ℝ) :
    Measurable (Function.uncurry (temperingMinorant κ ω)) := by
  have hprod : Measurable fun q : (Fin K → 𝓨) × (Fin K → 𝓨) ↦
      ∏ k : Fin K, κ k (q.1 k) (q.2 k) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ by
      change Measurable fun q : (Fin K → 𝓨) × (Fin K → 𝓨) ↦
        Function.uncurry (κ k) (q.1 k, q.2 k)
      exact (hκ_meas k).comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  exact measurable_const.mul hprod

/-- Convex combination `T = (1 - ω) R + ω Q` of the parallel update kernel `R` with an arbitrary
Markov kernel `Q`. -/
noncomputable def perturbedProductKernel {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ω : ℝ) :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := ENNReal.ofReal (1 - ω) • parallelUpdateKernel R x + ENNReal.ofReal ω • Q x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun _ hA ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (((parallelUpdateKernel R).measurable_coe hA).const_mul _).add
      ((Q.measurable_coe hA).const_mul _)

theorem perturbedProductKernel_def {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ω : ℝ)
    (x : Fin K → 𝓨) :
    perturbedProductKernel R Q ω x =
      ENNReal.ofReal (1 - ω) • parallelUpdateKernel R x + ENNReal.ofReal ω • Q x := rfl

theorem perturbedProductKernel_apply_set {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ω : ℝ)
    (x : Fin K → 𝓨) (A : Set (Fin K → 𝓨)) :
    perturbedProductKernel R Q ω x A =
      ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A + ENNReal.ofReal ω * Q x A := by
  simp [perturbedProductKernel_def]

theorem isMarkovKernel_perturbedProductKernel {K : ℕ} (R : ∀ _k : Fin K, Kernel 𝓨 𝓨)
    [∀ k, IsMarkovKernel (R k)] (Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)) [IsMarkovKernel Q]
    {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    IsMarkovKernel (perturbedProductKernel R Q ω) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [perturbedProductKernel_apply_set, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

theorem perturbedProductKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)} (hQ : Q.Invariant (temperingTarget lam₀ p))
    {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    (perturbedProductKernel R Q ω).Invariant (temperingTarget lam₀ p) := by
  have hR_inv := parallelUpdateKernel_invariant lam₀ hp_int hR
  ext A hA
  rw [Measure.bind_apply hA (perturbedProductKernel R Q ω).aemeasurable]
  simp_rw [perturbedProductKernel_apply_set]
  have hmR : Measurable fun x ↦ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A :=
    ((parallelUpdateKernel R).measurable_coe hA).const_mul _
  rw [lintegral_add_left hmR, lintegral_const_mul _ ((parallelUpdateKernel R).measurable_coe hA),
    lintegral_const_mul _ (Q.measurable_coe hA),
    ← Measure.bind_apply hA (parallelUpdateKernel R).aemeasurable,
    ← Measure.bind_apply hA Q.aemeasurable, hR_inv.def, hQ.def, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

private theorem measurable_snd_slice {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable (Function.uncurry f)) (a : α) :
    Measurable (f a) := by
  change Measurable fun b : β ↦ Function.uncurry f (a, b)
  exact hf.comp (measurable_const.prodMk measurable_id)

private theorem measurable_fst_slice {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable (Function.uncurry f)) (b : β) :
    Measurable fun a : α ↦ f a b := by
  change Measurable fun a : α ↦ Function.uncurry f (a, b)
  exact hf.comp (measurable_id.prodMk measurable_const)

private theorem lintegral_temperingMinorant_eq {K : ℕ} (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (ω : ℝ) (x : Fin K → 𝓨) :
    (∫⁻ x', (temperingMinorant κ ω x x' : ℝ≥0∞) ∂temperingTarget lam₀ p) =
      ENNReal.ofReal (1 - ω) *
        ∏ k : Fin K, movingProb (replicaTarget lam₀ p k) (κ k) (x k) := by
  have _ : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have heq : (fun x' : Fin K → 𝓨 ↦ (temperingMinorant κ ω x x' : ℝ≥0∞)) =
      fun x' ↦ ENNReal.ofReal (1 - ω) * ∏ k : Fin K, (κ k (x k) (x' k) : ℝ≥0∞) := by
    ext x'
    simp [temperingMinorant, ENNReal.ofReal]
  have hprod_meas : Measurable fun x' : Fin K → 𝓨 ↦ ∏ k : Fin K, (κ k (x k) (x' k) : ℝ≥0∞) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_snd_slice (hκ_meas k) (x k)).coe_nnreal_ennreal.comp (measurable_pi_apply k)
  rw [heq, lintegral_const_mul _ hprod_meas, temperingTarget_def]
  congr 1
  exact lintegral_fintype_prod_eq_prod (replicaTarget lam₀ p)
    (fun k y ↦ (κ k (x k) y : ℝ≥0∞))
    fun k ↦ (measurable_snd_slice (hκ_meas k) (x k)).coe_nnreal_ennreal

/-- One-step minorization of `(1 - ω) R + ω Q` by `temperingMinorant κ ω`, yielding `(P)` and
lower bound `(1 - ω) (θ^-)^K` on the moving probability. -/
theorem convergence_of_minorized_parallelUpdate {K : ℕ} [NeZero K]
    (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨))
    {ω : ℝ} (hω₁ : ω < 1) :
    (∀ (x : Fin K → 𝓨) {A : Set (Fin K → 𝓨)}, MeasurableSet A →
      (temperingTarget lam₀ p).withDensity (fun x' ↦ (temperingMinorant κ ω x x' : ℝ≥0∞)) A ≤
        perturbedProductKernel R Q ω x A) ∧
      (∀ (x : Fin K → 𝓨),
        ENNReal.ofReal ((1 - ω) *
            (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K) ≤
          movingProb (temperingTarget lam₀ p) (temperingMinorant κ ω) x) ∧
      HasMinorantDensity (perturbedProductKernel R Q ω) (temperingTarget lam₀ p) := by
  have _ : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have _ : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have hminor : ∀ (x : Fin K → 𝓨) {A : Set (Fin K → 𝓨)}, MeasurableSet A →
      (temperingTarget lam₀ p).withDensity (fun x' ↦ (temperingMinorant κ ω x x' : ℝ≥0∞)) A ≤
        perturbedProductKernel R Q ω x A := by
    intro x A hA
    let ν : ∀ k : Fin K, Measure 𝓨 := fun k ↦
      (replicaTarget lam₀ p k).withDensity fun y' ↦ (κ k (x k) y' : ℝ≥0∞)
    have hν_le : ∀ k : Fin K, ν k ≤ R k (x k) := fun k ↦
      Measure.le_iff.mpr fun B hB ↦ hR_minor k (x k) hB
    have hprod_le : Measure.pi ν ≤ parallelUpdateKernel R x := by
      rw [parallelUpdateKernel_apply]
      exact measure_pi_mono hν_le
    have hν_eq : Measure.pi ν = (temperingTarget lam₀ p).withDensity
        fun x' ↦ ∏ k : Fin K, (κ k (x k) (x' k) : ℝ≥0∞) :=
      measure_pi_withDensity_eq (replicaTarget lam₀ p) (fun k y' ↦ κ k (x k) y')
        fun k ↦ measurable_snd_slice (hκ_meas k) (x k)
    have hκ_scale :
        (temperingTarget lam₀ p).withDensity (fun x' ↦ (temperingMinorant κ ω x x' : ℝ≥0∞)) =
          ENNReal.ofReal (1 - ω) • Measure.pi ν := by
      rw [hν_eq]
      ext B hB
      have hm_prod : Measurable fun x' : Fin K → 𝓨 ↦ ∏ k : Fin K, (κ k (x k) (x' k) : ℝ≥0∞) :=
        Finset.measurable_prod Finset.univ fun k _ ↦
          (measurable_snd_slice (hκ_meas k) (x k)).coe_nnreal_ennreal.comp (measurable_pi_apply k)
      rw [withDensity_apply _ hB, smul_apply, smul_eq_mul, withDensity_apply _ hB,
        ← lintegral_const_mul _ hm_prod]
      refine setLIntegral_congr_fun hB fun x' _ ↦ ?_
      simp [temperingMinorant, ENNReal.ofReal]
    calc
      (temperingTarget lam₀ p).withDensity (fun x' ↦ (temperingMinorant κ ω x x' : ℝ≥0∞)) A =
          ENNReal.ofReal (1 - ω) * Measure.pi ν A := by
        rw [hκ_scale, smul_apply, smul_eq_mul]
      _ ≤ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A :=
        mul_le_mul_right (hprod_le A) _
      _ ≤ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A + ENNReal.ofReal ω * Q x A :=
        le_self_add
      _ = perturbedProductKernel R Q ω x A := (perturbedProductKernel_apply_set R Q ω x A).symm
  have hθ_lb : ∀ (x : Fin K → 𝓨),
      ENNReal.ofReal ((1 - ω) *
          (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K) ≤
        movingProb (temperingTarget lam₀ p) (temperingMinorant κ ω) x := by
    intro x
    rw [movingProb_def, lintegral_temperingMinorant_eq lam₀ hp_int hκ_meas ω x]
    have hθ_nn : 0 ≤ temperingMinMovingProb (replicaTarget lam₀ p) κ :=
      temperingMinMovingProb_nonneg (replicaTarget lam₀ p) κ
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr hω₁.le), ENNReal.ofReal_pow hθ_nn]
    refine mul_le_mul_right ?_ _
    calc
      (ENNReal.ofReal (temperingMinMovingProb (replicaTarget lam₀ p) κ)) ^ K =
          ∏ _k : Fin K, ENNReal.ofReal (temperingMinMovingProb (replicaTarget lam₀ p) κ) := by
        simp [Finset.prod_const]
      _ ≤ ∏ k : Fin K, movingProb (replicaTarget lam₀ p k) (κ k) (x k) := by
        refine Finset.prod_le_prod fun k _ ↦ ?_
        have hfin : movingProb (replicaTarget lam₀ p k) (κ k) (x k) ≠ ⊤ := by
          have hle1 : movingProb (replicaTarget lam₀ p k) (κ k) (x k) ≤ 1 := by
            rw [movingProb_def]
            have hle_R : (replicaTarget lam₀ p k).withDensity
                  (fun y' ↦ (κ k (x k) y' : ℝ≥0∞)) Set.univ ≤
                R k (x k) Set.univ :=
              hR_minor k (x k) MeasurableSet.univ
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hle_R
            exact hle_R.trans_eq measure_univ
          exact (hle1.trans_lt ENNReal.one_lt_top).ne
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal
          (temperingMinMovingProb_le (replicaTarget lam₀ p) κ k (x k))
  refine ⟨hminor, hθ_lb, ?_⟩
  rw [hasMinorantDensity_iff]
  intro ε hε_pos _
  let Y' : Set (Fin K → 𝓨) :=
    {x' : Fin K → 𝓨 | ∀ k : Fin K, (replicaTarget lam₀ p k) {y | κ k y (x' k) = 0} = 0}
  have hY'_ae : ∀ᵐ x' ∂temperingTarget lam₀ p, x' ∈ Y' := by
    have hcoord : ∀ k : Fin K, ∀ᵐ x' ∂temperingTarget lam₀ p,
        (replicaTarget lam₀ p k) {y | κ k y (x' k) = 0} = 0 := fun k ↦ by
      let qmp : MeasurePreserving (Function.eval k : (Fin K → 𝓨) → 𝓨)
          (temperingTarget lam₀ p) (replicaTarget lam₀ p k) :=
        measurePreserving_eval (replicaTarget lam₀ p) k
      exact qmp.quasiMeasurePreserving.ae (hκ_pos k)
    exact ae_all_iff.mpr hcoord
  have hY'_meas : MeasurableSet Y' := by
    have hset : Y' = ⋂ k : Fin K, (Function.eval k) ⁻¹'
        {y' | (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0} := by
      ext x'
      simp [Y']
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) ?_
    have hmeas_fn : Measurable fun y' : 𝓨 ↦
        (replicaTarget lam₀ p k) {y | κ k y y' = 0} := by
      have hker_eq : (fun y' : 𝓨 ↦ (replicaTarget lam₀ p k) {y | κ k y y' = 0}) =
          fun y' ↦ ∫⁻ y, {q : 𝓨 × 𝓨 | κ k q.1 q.2 = 0}.indicator 1 (y, y')
            ∂replicaTarget lam₀ p k := by
        ext y'
        have hslice_meas : MeasurableSet {y | κ k y y' = 0} :=
          (measurable_fst_slice (hκ_meas k) y') (measurableSet_singleton 0)
        rw [← lintegral_indicator_one hslice_meas]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : κ k y y' = 0 <;> simp [hy]
      rw [hker_eq]
      exact (measurable_const.indicator
        ((hκ_meas k) (measurableSet_singleton 0))).lintegral_prod_left'
    exact hmeas_fn (measurableSet_singleton 0)
  have hY'c_null : (temperingTarget lam₀ p) Y'ᶜ = 0 := ae_iff.mp hY'_ae
  refine ⟨1, le_rfl, Set.univ, Y', MeasurableSet.univ, hY'_meas,
    temperingMinorant κ ω, measurable_temperingMinorant hκ_meas ω,
    by simp [Measure.real, hε_pos.le], by simp [Measure.real, hY'c_null, hε_pos.le], ?_, ?_⟩
  · intro x _ A hA
    rw [pow_one, ← withDensity_apply _ hA]
    exact hminor x hA
  · intro x' hx'
    have hle_empty : {x : Fin K → 𝓨 | temperingMinorant κ ω x x' = 0} ⊆
        ⋃ k : Fin K, (Function.eval k) ⁻¹' {y | κ k y (x' k) = 0} := by
      intro x hx
      have hmul0 : Real.toNNReal (1 - ω) = 0 ∨ ∏ k : Fin K, κ k (x k) (x' k) = 0 := by
        simpa [temperingMinorant] using hx
      have hpos1 : 0 < Real.toNNReal (1 - ω) := Real.toNNReal_pos.mpr (sub_pos.mpr hω₁)
      have hprod0 : ∏ k : Fin K, κ k (x k) (x' k) = 0 := hmul0.resolve_left hpos1.ne'
      rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨k, _, hk0⟩ := hprod0
      exact Set.mem_iUnion.mpr ⟨k, hk0⟩
    have hnull_pi : (temperingTarget lam₀ p) {x : Fin K → 𝓨 | temperingMinorant κ ω x x' = 0} =
        0 := by
      refine measure_mono_null hle_empty (measure_iUnion_null fun k ↦ ?_)
      let qmp : MeasurePreserving (Function.eval k : (Fin K → 𝓨) → 𝓨)
          (temperingTarget lam₀ p) (replicaTarget lam₀ p k) :=
        measurePreserving_eval (replicaTarget lam₀ p) k
      have hslice_meas : MeasurableSet {y | κ k y (x' k) = 0} :=
        (measurable_fst_slice (hκ_meas k) (x' k)) (measurableSet_singleton 0)
      rw [← Measure.map_apply (measurable_pi_apply k) hslice_meas, qmp.map_eq]
      exact hx' k
    simp [Measure.real, hnull_pi, hε_pos.le]

/-- **Perturbed product convergence theorem**: any invariant convex perturbation `(1 - ω) R + ω Q`
of a product kernel `R = ⨂_k R_k` whose coordinate components admit minorants `κ_k` with
`θ^- = min_k inf_y θ_k(y) > 0` satisfies `(P)`, `(S)` with singular-mass decay `(1 - c)^n`,
unique invariant distribution `π`, and total-variation convergence from every initial probability
measure. -/
theorem tendsto_supTVDist_and_unique_perturbedProductKernel {K : ℕ} [NeZero K]
    (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨)} [IsMarkovKernel Q]
    (hQ_inv : Q.Invariant (temperingTarget lam₀ p))
    {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    let T := perturbedProductKernel R Q ω
    let π := temperingTarget lam₀ p
    let c : ℝ := (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K
    (0 < c ∧ c ≤ 1) ∧ HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ → ∀ n : ℕ,
        singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - c) ^ n) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n) ∘ₘ μ) π) atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin K → 𝓨), IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  intro T π c
  have _ : IsProbabilityMeasure π := temperingTarget_isProbabilityMeasure lam₀ hp_int
  have _ : IsMarkovKernel T := isMarkovKernel_perturbedProductKernel R Q hω₀ hω₁
  have hT_inv : T.Invariant π := perturbedProductKernel_invariant lam₀ hp_int hR_inv hQ_inv hω₀ hω₁
  obtain ⟨hminor, hθ_lb, hP⟩ :=
    convergence_of_minorized_parallelUpdate (R := R) lam₀ hp_int hκ_meas hR_minor hκ_pos Q hω₁
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hω₁) (pow_pos hθ_pos K)
  have hθ_le1_k : ∀ (k : Fin K) (y : 𝓨),
      movingProb (replicaTarget lam₀ p k) (κ k) y ≤ 1 := fun k y ↦ by
    have _ : IsProbabilityMeasure (replicaTarget lam₀ p k) :=
      replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
    have hle_R := hR_minor k y MeasurableSet.univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hle_R
    exact hle_R.trans_eq measure_univ
  have _ : Nonempty 𝓨 := by
    have _ : IsProbabilityMeasure (replicaTarget lam₀ p 0) :=
      replicaTarget_isProbabilityMeasure lam₀ p 0 (hp_int 0)
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set 𝓨) = ∅ := Set.univ_eq_empty_iff.mpr h
    have h1 : (replicaTarget lam₀ p 0) Set.univ = 0 := by rw [huniv, measure_empty]
    simp at h1
  have hθ_le1 : temperingMinMovingProb (replicaTarget lam₀ p) κ ≤ 1 :=
    temperingMinMovingProb_le_one hθ_le1_k
  have hc_le1 : c ≤ 1 := by
    have hmul := mul_le_mul (sub_le_self 1 hω₀) (pow_le_one₀ hθ_pos.le hθ_le1)
      (pow_nonneg hθ_pos.le K) zero_le_one
    linarith
  have hu_meas : Measurable (Function.uncurry (temperingMinorant κ ω)) :=
    measurable_temperingMinorant hκ_meas ω
  have hminor_set : ∀ (x : Fin K → 𝓨) (A : Set (Fin K → 𝓨)), MeasurableSet A →
      ∫⁻ x' in A, (temperingMinorant κ ω x x' : ℝ≥0∞) ∂π ≤ (T ^ 1 : Kernel _ _) x A := by
    intro x A hA
    rw [pow_one, ← withDensity_apply _ hA]
    exact hminor x hA
  have hmass_ge : ∀ x : Fin K → 𝓨,
      ENNReal.ofReal c ≤ ∫⁻ x', (temperingMinorant κ ω x x' : ℝ≥0∞) ∂π := fun x ↦ by
    simpa only [movingProb_def] using hθ_lb x
  have hsing_decay : ∀ (μ : Measure (Fin K → 𝓨)), IsProbabilityMeasure μ → ∀ n : ℕ,
      singularMass ((T ^ n : Kernel _ _) ∘ₘ μ) π ≤ (1 - c) ^ n := by
    intro μ _ n
    simpa only [Nat.div_one] using singularMass_comp_pow_le_of_uniform_minorant hT_inv
      (N := 1) le_rfl hc_pos hc_le1 hu_meas hminor_set hmass_ge μ n
  have hS : HasAsymptoticAbsCont T π :=
    hasAsymptoticAbsCont_of_uniform_minorant hT_inv (N := 1) le_rfl hc_pos hc_le1
      hu_meas hminor_set hmass_ge
  obtain ⟨htv, huniq⟩ := tendsto_supTVDist_and_unique_of_PS hT_inv hP hS
  exact ⟨⟨hc_pos, hc_le1⟩, hP, hS, hsing_decay, htv, huniq⟩

/-! ### Indexed-Family Perturbations and Parallel Tempering Convergence -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  refine Finset.cons_induction (by simp) ?_ s
  intro a t _ ih
  rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private theorem lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  revert hf
  refine Finset.cons_induction (by simp) ?_ s
  intro a t hat ih hf
  simp_rw [Finset.sum_cons]
  rw [lintegral_add_left (hf a (Finset.mem_cons_self a t)),
    ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Indexed-family convex perturbation `T = (1 - ∑ i, ϖ i) R + ∑ i, ϖ i V_i` of the parallel
update kernel `R` by a finite family `V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)` of kernels with
weights `ϖ : ι → ℝ`. -/
noncomputable def familyPerturbedProductKernel {K : ℕ} {ι : Type*} [Fintype ι]
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ϖ : ι → ℝ) :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := ENNReal.ofReal (1 - ∑ i : ι, ϖ i) • parallelUpdateKernel R x +
    ∑ i : ι, ENNReal.ofReal (ϖ i) • V i x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun x ↦ (ENNReal.ofReal (1 - ∑ i : ι, ϖ i) • parallelUpdateKernel R x +
          ∑ i : ι, ENNReal.ofReal (ϖ i) • V i x) A) =
        fun x ↦ ENNReal.ofReal (1 - ∑ i : ι, ϖ i) * parallelUpdateKernel R x A +
          ∑ i : ι, ENNReal.ofReal (ϖ i) * V i x A := by
      ext x
      rw [add_apply, smul_apply, smul_eq_mul, finset_sum_measure_apply]
      simp [smul_apply]
    rw [heq]
    exact (((parallelUpdateKernel R).measurable_coe hA).const_mul _).add
      (Finset.measurable_sum Finset.univ fun i _ ↦ ((V i).measurable_coe hA).const_mul _)

theorem familyPerturbedProductKernel_def {K : ℕ} {ι : Type*} [Fintype ι]
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ϖ : ι → ℝ) (x : Fin K → 𝓨) :
    familyPerturbedProductKernel R V ϖ x =
      ENNReal.ofReal (1 - ∑ i : ι, ϖ i) • parallelUpdateKernel R x +
        ∑ i : ι, ENNReal.ofReal (ϖ i) • V i x := rfl

theorem familyPerturbedProductKernel_apply_set {K : ℕ} {ι : Type*} [Fintype ι]
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)) (ϖ : ι → ℝ)
    (x : Fin K → 𝓨) (A : Set (Fin K → 𝓨)) :
    familyPerturbedProductKernel R V ϖ x A =
      ENNReal.ofReal (1 - ∑ i : ι, ϖ i) * parallelUpdateKernel R x A +
        ∑ i : ι, ENNReal.ofReal (ϖ i) * V i x A := by
  rw [familyPerturbedProductKernel_def, add_apply, smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  simp [smul_apply]

/-- `familyPerturbedProductKernel R V ϖ` is a Markov kernel whenever each `V i` is Markov and
`ϖ` consists of nonnegative weights with total sum `ω < 1`. -/
theorem isMarkovKernel_familyPerturbedProductKernel {K : ℕ} {ι : Type*} [Fintype ι]
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)) [∀ i, IsMarkovKernel (V i)]
    {ϖ : ι → ℝ} (hϖ_nn : ∀ i : ι, 0 ≤ ϖ i) {ω : ℝ} (hϖ_sum : ∑ i : ι, ϖ i = ω)
    (hω₁ : ω < 1) :
    IsMarkovKernel (familyPerturbedProductKernel R V ϖ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hω₀ : 0 ≤ ω := hϖ_sum ▸ Finset.sum_nonneg fun i _ ↦ hϖ_nn i
  rw [familyPerturbedProductKernel_apply_set, hϖ_sum, measure_univ, mul_one]
  have hsum : (∑ i : ι, ENNReal.ofReal (ϖ i) * V i x Set.univ) = ENNReal.ofReal ω := by
    calc
      (∑ i : ι, ENNReal.ofReal (ϖ i) * V i x Set.univ) =
          ∑ i : ι, ENNReal.ofReal (ϖ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [measure_univ, mul_one]
      _ = ENNReal.ofReal (∑ i : ι, ϖ i) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hϖ_nn i).symm
      _ = ENNReal.ofReal ω := by rw [hϖ_sum]
  rw [hsum, ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

/-- `π`-invariance of `familyPerturbedProductKernel R V ϖ` when each `R_k` leaves `π_k` invariant
and each `V_i` leaves `π` invariant. -/
theorem familyPerturbedProductKernel_invariant {K : ℕ} {ι : Type*} [Fintype ι]
    (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)}
    (hV : ∀ i : ι, (V i).Invariant (temperingTarget lam₀ p))
    {ϖ : ι → ℝ} (hϖ_nn : ∀ i : ι, 0 ≤ ϖ i) {ω : ℝ} (hϖ_sum : ∑ i : ι, ϖ i = ω)
    (hω₁ : ω < 1) :
    (familyPerturbedProductKernel R V ϖ).Invariant (temperingTarget lam₀ p) := by
  have hR_inv := parallelUpdateKernel_invariant lam₀ hp_int hR
  have hω₀ : 0 ≤ ω := hϖ_sum ▸ Finset.sum_nonneg fun i _ ↦ hϖ_nn i
  ext A hA
  rw [Measure.bind_apply hA (familyPerturbedProductKernel R V ϖ).aemeasurable]
  simp_rw [familyPerturbedProductKernel_apply_set, hϖ_sum]
  have hmR : Measurable fun x ↦ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A :=
    ((parallelUpdateKernel R).measurable_coe hA).const_mul _
  rw [lintegral_add_left hmR, lintegral_const_mul _ ((parallelUpdateKernel R).measurable_coe hA),
    ← Measure.bind_apply hA (parallelUpdateKernel R).aemeasurable, hR_inv.def,
    lintegral_finset_sum' _ Finset.univ _
      (fun i _ ↦ ((V i).measurable_coe hA).const_mul _)]
  have hsum : (∑ i : ι, ∫⁻ x, ENNReal.ofReal (ϖ i) * V i x A ∂temperingTarget lam₀ p) =
      ENNReal.ofReal ω * temperingTarget lam₀ p A := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        (∫⁻ x, ENNReal.ofReal (ϖ i) * V i x A ∂temperingTarget lam₀ p) =
          ENNReal.ofReal (ϖ i) * temperingTarget lam₀ p A := fun i _ ↦ by
      rw [lintegral_const_mul _ ((V i).measurable_coe hA),
        ← Measure.bind_apply hA (V i).aemeasurable, (hV i).def]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hϖ_nn i), hϖ_sum]
  rw [hsum, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

private theorem exists_perturbedProductKernel_eq_familyPerturbed {K : ℕ} {ι : Type*} [Fintype ι]
    (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    (V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)) [∀ i, IsMarkovKernel (V i)]
    (hV : ∀ i : ι, (V i).Invariant (temperingTarget lam₀ p))
    {ϖ : ι → ℝ} (hϖ_nn : ∀ i : ι, 0 ≤ ϖ i) {ω : ℝ} (hϖ_sum : ∑ i : ι, ϖ i = ω) :
    ∃ Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨),
      IsMarkovKernel Q ∧ Q.Invariant (temperingTarget lam₀ p) ∧
        familyPerturbedProductKernel R V ϖ = perturbedProductKernel R Q ω := by
  have hω₀ : 0 ≤ ω := hϖ_sum ▸ Finset.sum_nonneg fun i _ ↦ hϖ_nn i
  rcases hω₀.eq_or_lt with hω_zero | hω_pos
  · subst hω_zero
    have hϖ0 : ∀ i : ι, ϖ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hϖ_nn j)).mp hϖ_sum i (Finset.mem_univ i)
    refine ⟨parallelUpdateKernel R, inferInstance, parallelUpdateKernel_invariant lam₀ hp_int hR,
      ?_⟩
    ext x A _
    rw [familyPerturbedProductKernel_apply_set, perturbedProductKernel_apply_set, hϖ_sum]
    simp [hϖ0]
  · let Q : Kernel (Fin K → 𝓨) (Fin K → 𝓨) :=
      { toFun x := ∑ i : ι, ENNReal.ofReal (ϖ i / ω) • V i x
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
          have heq : (fun x ↦ (∑ i : ι, ENNReal.ofReal (ϖ i / ω) • V i x) A) =
              fun x ↦ ∑ i : ι, ENNReal.ofReal (ϖ i / ω) * V i x A := by
            ext x
            rw [finset_sum_measure_apply]
            simp [smul_apply]
          rw [heq]
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            ((V i).measurable_coe hA).const_mul _ }
    have hQ_apply : ∀ x A, Q x A = ∑ i : ι, ENNReal.ofReal (ϖ i / ω) * V i x A := fun x A ↦ by
      change (∑ i : ι, ENNReal.ofReal (ϖ i / ω) • V i x) A = _
      rw [finset_sum_measure_apply]
      simp [smul_apply]
    have hsum_one : (∑ i : ι, ENNReal.ofReal (ϖ i / ω)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hϖ_nn i) hω_pos.le,
        ← Finset.sum_div, hϖ_sum, div_self hω_pos.ne', ENNReal.ofReal_one]
    have hQ_markov : IsMarkovKernel Q := ⟨fun x ↦ ⟨by
      rw [hQ_apply, Finset.sum_congr rfl fun i _ ↦ by rw [measure_univ, mul_one], hsum_one]⟩⟩
    have hQ_inv : Q.Invariant (temperingTarget lam₀ p) := by
      ext A hA
      rw [Measure.bind_apply hA Q.aemeasurable]
      simp_rw [hQ_apply]
      rw [lintegral_finset_sum' _ Finset.univ _
        (fun i _ ↦ ((V i).measurable_coe hA).const_mul _)]
      have hterm : ∀ i ∈ (Finset.univ : Finset ι),
          (∫⁻ x, ENNReal.ofReal (ϖ i / ω) * V i x A ∂temperingTarget lam₀ p) =
            ENNReal.ofReal (ϖ i / ω) * temperingTarget lam₀ p A := fun i _ ↦ by
        rw [lintegral_const_mul _ ((V i).measurable_coe hA),
          ← Measure.bind_apply hA (V i).aemeasurable, (hV i).def]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_one, one_mul]
    refine ⟨Q, hQ_markov, hQ_inv, ?_⟩
    ext x A _
    rw [familyPerturbedProductKernel_apply_set, perturbedProductKernel_apply_set, hϖ_sum,
      hQ_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hω_pos.le, mul_div_cancel₀ _ hω_pos.ne']

/-- **Indexed-family perturbed product convergence theorem**: let `R` be a product of `K`
`π_k`-invariant Markov kernels admitting minorants `κ_k` with `θ^- > 0`, let `(V_i)_{i : ι}` be
any finite family of `π`-invariant Markov kernels, and let `ϖ : ι → ℝ` be nonnegative weights
with `∑ i, ϖ i = ω < 1`. Then `T = (1 - ω) R + ∑ i, ϖ i V_i` is a `π`-invariant Markov kernel
satisfying `(P)`, `(S)`, `singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - c)^n` with
`c = (1 - ω) (θ^-)^K`, uniqueness of `π`, and total-variation convergence from every initial
probability measure. -/
theorem tendsto_supTVDist_and_unique_familyPerturbedProductKernel {K : ℕ} [NeZero K]
    {ι : Type*} [Fintype ι] (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {V : ι → Kernel (Fin K → 𝓨) (Fin K → 𝓨)} [∀ i, IsMarkovKernel (V i)]
    (hV_inv : ∀ i : ι, (V i).Invariant (temperingTarget lam₀ p))
    {ϖ : ι → ℝ} (hϖ_nn : ∀ i : ι, 0 ≤ ϖ i) {ω : ℝ} (hϖ_sum : ∑ i : ι, ϖ i = ω)
    (hω₁ : ω < 1) :
    IsMarkovKernel (familyPerturbedProductKernel R V ϖ) ∧
      (familyPerturbedProductKernel R V ϖ).Invariant (temperingTarget lam₀ p) ∧
      (0 < (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K ∧
        (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K ≤ 1) ∧
      HasMinorantDensity (familyPerturbedProductKernel R V ϖ) (temperingTarget lam₀ p) ∧
      HasAsymptoticAbsCont (familyPerturbedProductKernel R V ϖ) (temperingTarget lam₀ p) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ → ∀ n : ℕ,
        singularMass (((familyPerturbedProductKernel R V ϖ) ^ n) ∘ₘ μ)
            (temperingTarget lam₀ p) ≤
          (1 - (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K) ^ n) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist (((familyPerturbedProductKernel R V ϖ) ^ n) ∘ₘ μ)
          (temperingTarget lam₀ p)) atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin K → 𝓨), IsProbabilityMeasure π' →
        (familyPerturbedProductKernel R V ϖ).Invariant π' →
        π' = temperingTarget lam₀ p) := by
  have hω₀ : 0 ≤ ω := hϖ_sum ▸ Finset.sum_nonneg fun i _ ↦ hϖ_nn i
  have hT_markov : IsMarkovKernel (familyPerturbedProductKernel R V ϖ) :=
    isMarkovKernel_familyPerturbedProductKernel R V hϖ_nn hϖ_sum hω₁
  have hT_inv : (familyPerturbedProductKernel R V ϖ).Invariant (temperingTarget lam₀ p) :=
    familyPerturbedProductKernel_invariant lam₀ hp_int hR_inv hV_inv hϖ_nn hϖ_sum hω₁
  obtain ⟨Q, hQ_markov, hQ_inv, hT_eq⟩ :=
    exists_perturbedProductKernel_eq_familyPerturbed lam₀ hp_int hR_inv V hV_inv hϖ_nn hϖ_sum
  refine ⟨hT_markov, hT_inv, ?_⟩
  rw [hT_eq]
  exact tendsto_supTVDist_and_unique_perturbedProductKernel lam₀ hp_int hR_inv hκ_meas
    hR_minor hκ_pos hθ_pos hQ_inv hω₀ hω₁

private theorem ae_slice_zero_of_ae_prod_pos {μ : Measure 𝓨} [SigmaFinite μ]
    {f : 𝓨 → 𝓨 → ℝ≥0} (hf : Measurable (Function.uncurry f))
    (hpos : ∀ᵐ q ∂(μ.prod μ), 0 < f q.1 q.2) :
    ∀ᵐ y' ∂μ, μ {y | f y y' = 0} = 0 := by
  let S : Set (𝓨 × 𝓨) := {q | f q.1 q.2 = 0}
  have hS_meas : MeasurableSet S := hf (measurableSet_singleton 0)
  have hS_null : (μ.prod μ) S = 0 := by
    have hae : ∀ᵐ q ∂(μ.prod μ), q ∉ S :=
      hpos.mono fun _ hq hmem ↦ hq.ne' hmem
    simpa [ae_iff] using hae
  have hslice_eq : ∀ y' : 𝓨, μ {y | f y y' = 0} = ∫⁻ y, S.indicator 1 (y, y') ∂μ := fun y' ↦ by
    have hslice : MeasurableSet {y | f y y' = 0} :=
      (measurable_fst_slice hf y') (measurableSet_singleton 0)
    rw [← lintegral_indicator_one hslice]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : f y y' = 0 <;> simp [S, hy]
  have hg_meas : Measurable fun y' : 𝓨 ↦ μ {y | f y y' = 0} := by
    have heq : (fun y' : 𝓨 ↦ μ {y | f y y' = 0}) =
        fun y' ↦ ∫⁻ y, S.indicator 1 (y, y') ∂μ := funext hslice_eq
    rw [heq]
    exact (measurable_const.indicator hS_meas).lintegral_prod_left'
  have hlint0 : (∫⁻ y', μ {y | f y y' = 0} ∂μ) = 0 := by
    calc
      (∫⁻ y', μ {y | f y y' = 0} ∂μ) =
          ∫⁻ y', ∫⁻ y, S.indicator 1 (y, y') ∂μ ∂μ := lintegral_congr hslice_eq
      _ = ∫⁻ q, S.indicator 1 q ∂(μ.prod μ) :=
          (lintegral_prod_symm _ (measurable_const.indicator hS_meas).aemeasurable).symm
      _ = (μ.prod μ) S := lintegral_indicator_one hS_meas
      _ = 0 := hS_null
  exact (lintegral_eq_zero_iff hg_meas).mp hlint0

/-- Any kernel `R₀` satisfying `HasAtomPlusDensityWith R₀ μ κ₀` against a sigma-finite measure `μ`
satisfies the joint-measurability, `withDensity` minorization, and Fubini slice-positivity
hypotheses used in the perturbed product convergence theorems. -/
theorem minorant_and_ae_slice_of_hasAtomPlusDensityWith {R₀ : Kernel 𝓨 𝓨} {μ : Measure 𝓨}
    [SigmaFinite μ] {κ₀ : 𝓨 → 𝓨 → ℝ≥0} (hM : HasAtomPlusDensityWith R₀ μ κ₀) :
    Measurable (Function.uncurry κ₀) ∧
      (∀ (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
        μ.withDensity (fun y' ↦ (κ₀ y y' : ℝ≥0∞)) B ≤ R₀ y B) ∧
      (∀ᵐ y' ∂μ, μ {y | κ₀ y y' = 0} = 0) :=
  ⟨hM.measurable,
   fun y _ hB ↦ by
     rw [withDensity_apply _ hB, hM.apply_eq y hB]
     exact le_self_add,
   ae_slice_zero_of_ae_prod_pos hM.measurable hM.ae_pos⟩

private noncomputable def swapMixtureKernel {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (𝓢 : Finset (Sym2 (Fin K))) :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := ENNReal.ofReal (1 / (𝓢.card : ℝ)) • (∑ e ∈ 𝓢, symSwapKernel p hp_meas e) x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun _ hA ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact ((Finset.sum 𝓢 (symSwapKernel p hp_meas)).measurable_coe hA).const_mul _

private theorem swapMixtureKernel_apply_set {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k)) (𝓢 : Finset (Sym2 (Fin K)))
    (x : Fin K → 𝓨) (A : Set (Fin K → 𝓨)) :
    swapMixtureKernel p hp_meas 𝓢 x A =
      ENNReal.ofReal (1 / (𝓢.card : ℝ)) * ∑ e ∈ 𝓢, symSwapKernel p hp_meas e x A := by
  change (ENNReal.ofReal (1 / (𝓢.card : ℝ)) • (∑ e ∈ 𝓢, symSwapKernel p hp_meas e) x) A = _
  rw [smul_apply, smul_eq_mul, Kernel.finsetSum_apply']

private theorem isMarkovKernel_swapMixtureKernel {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) :
    IsMarkovKernel (swapMixtureKernel p hp_meas 𝓢) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [swapMixtureKernel_apply_set, Finset.sum_congr rfl fun _ _ ↦ measure_univ,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (Nat.cast_nonneg _))]
  have hcard : (𝓢.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝓢.card_pos.ne'
  rw [one_div_mul_cancel hcard, ENNReal.ofReal_one]

private theorem swapMixtureKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) :
    (swapMixtureKernel p hp_meas 𝓢).Invariant (temperingTarget lam₀ p) := by
  have hS_inv : ∀ e ∈ 𝓢, (symSwapKernel p hp_meas e).Invariant (temperingTarget lam₀ p) :=
    fun e _ ↦ symSwapKernel_invariant lam₀ hp_meas hp_pos e
  ext A hA
  rw [Measure.bind_apply hA (swapMixtureKernel p hp_meas 𝓢).aemeasurable]
  simp_rw [swapMixtureKernel_apply_set]
  have hm_sum : Measurable fun x ↦ ∑ e ∈ 𝓢, symSwapKernel p hp_meas e x A :=
    Finset.measurable_sum 𝓢 fun e _ ↦ (symSwapKernel p hp_meas e).measurable_coe hA
  rw [lintegral_const_mul _ hm_sum,
    lintegral_finset_sum' _ 𝓢 _ fun e _ ↦ (symSwapKernel p hp_meas e).measurable_coe hA]
  have hsum_eq : (∑ e ∈ 𝓢, ∫⁻ x, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p) =
      (𝓢.card : ℝ≥0∞) * temperingTarget lam₀ p A := by
    have hterm : ∀ e ∈ 𝓢, ∫⁻ x, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p =
        temperingTarget lam₀ p A := fun e he ↦ by
      rw [← Measure.bind_apply hA (symSwapKernel p hp_meas e).aemeasurable, (hS_inv e he).def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (Nat.cast_nonneg _))]
  have hcard : (𝓢.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝓢.card_pos.ne'
  rw [one_div_mul_cancel hcard, ENNReal.ofReal_one, one_mul]

private theorem parallelTemperingKernel_eq_perturbedProductKernel {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k))
    (𝓢 : Finset (Sym2 (Fin K))) {ω : ℝ} (hω₀ : 0 ≤ ω) :
    parallelTemperingKernel R p hp_meas 𝓢 ω =
      perturbedProductKernel R (swapMixtureKernel p hp_meas 𝓢) ω := by
  ext x A _
  rw [parallelTemperingKernel_apply_set, perturbedProductKernel_apply_set,
    swapMixtureKernel_apply_set, ← mul_assoc,
    ← ENNReal.ofReal_mul hω₀, mul_one_div]

/-- **Parallel tempering convergence theorem**: if each within-chain kernel `R_k` leaves `π_k`
invariant and admits minorant `κ_k` with `θ^- = min_k inf_y θ_k(y) > 0`, then for any nonempty
swap set `𝓢` and `ω ∈ [0, 1)`, the parallel tempering kernel `T` satisfies `(P)`, `(S)` with
`singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - (1 - ω) (θ^-)^K)^n`, unique stationary distribution
`π`, and total-variation convergence `supTVDist ((T ^ n) ∘ₘ μ) π → 0` for every initial
probability measure `μ`. -/
theorem tendsto_supTVDist_and_unique_parallelTempering {K : ℕ} [NeZero K]
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    let T := parallelTemperingKernel R p hp_meas 𝓢 ω
    let π := temperingTarget lam₀ p
    let c : ℝ := (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K
    (0 < c ∧ c ≤ 1) ∧ HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ → ∀ n : ℕ,
        singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - c) ^ n) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n) ∘ₘ μ) π) atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin K → 𝓨), IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  have _ : IsMarkovKernel (swapMixtureKernel p hp_meas 𝓢) :=
    isMarkovKernel_swapMixtureKernel p hp_meas h𝓢
  have hQ_inv : (swapMixtureKernel p hp_meas 𝓢).Invariant (temperingTarget lam₀ p) :=
    swapMixtureKernel_invariant lam₀ hp_meas hp_pos h𝓢
  simpa only [← parallelTemperingKernel_eq_perturbedProductKernel R p hp_meas 𝓢 hω₀] using
    tendsto_supTVDist_and_unique_perturbedProductKernel lam₀ hp_int
      hR_inv hκ_meas hR_minor hκ_pos hθ_pos hQ_inv hω₀ hω₁

/-- **Parallel tempering convergence under `(M)`**: direct Corollary `\label{cor:tempering}` form
taking `HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k)` on each replica `k`. -/
theorem tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity
    {K : ℕ} [NeZero K] (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hR_M : ∀ k : Fin K, HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k))
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    (0 < (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K ∧
        (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K ≤ 1) ∧
      HasMinorantDensity (parallelTemperingKernel R p hp_meas 𝓢 ω) (temperingTarget lam₀ p) ∧
      HasAsymptoticAbsCont (parallelTemperingKernel R p hp_meas 𝓢 ω) (temperingTarget lam₀ p) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ → ∀ n : ℕ,
        singularMass (((parallelTemperingKernel R p hp_meas 𝓢 ω) ^ n) ∘ₘ μ)
            (temperingTarget lam₀ p) ≤
          (1 - (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K) ^ n) ∧
      (∀ μ : Measure (Fin K → 𝓨), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist (((parallelTemperingKernel R p hp_meas 𝓢 ω) ^ n) ∘ₘ μ)
          (temperingTarget lam₀ p)) atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin K → 𝓨), IsProbabilityMeasure π' →
        (parallelTemperingKernel R p hp_meas 𝓢 ω).Invariant π' →
        π' = temperingTarget lam₀ p) := by
  have _ : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  exact tendsto_supTVDist_and_unique_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    (fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).1)
    (fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).2.1)
    (fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).2.2)
    hθ_pos h𝓢 hω₀ hω₁

/-- **Singular-mass decay for parallel tempering**: under invariance and minorization on each
replica update `R_k` with uniform moving probability `θ^- > 0`,
`singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - c)^n` with `c = (1 - ω) (θ^-)^K ∈ (0, 1]`. -/
theorem singularMass_parallelTempering_pow_le {K : ℕ} [NeZero K]
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (μ : Measure (Fin K → 𝓨)) [IsProbabilityMeasure μ] (n : ℕ) :
    let T := parallelTemperingKernel R p hp_meas 𝓢 ω
    let π := temperingTarget lam₀ p
    let c : ℝ := (1 - ω) * (temperingMinMovingProb (replicaTarget lam₀ p) κ) ^ K
    singularMass ((T ^ n : Kernel _ _) ∘ₘ μ) π ≤ (1 - c) ^ n :=
  (tendsto_supTVDist_and_unique_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv hκ_meas
    hR_minor hκ_pos hθ_pos h𝓢 hω₀ hω₁).2.2.2.1 μ inferInstance n

end ConvergenceOfParallelTempering

/-! ### Zero Swap-Weight Scope and Counterexample to `(M)` for Product Kernels -/

section ScopeAndErrataRemark

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

/-- When `ω = 0` and every within-chain kernel `R_k` satisfies `(D)` (hence `θ_k ≡ 1`), the
parallel tempering kernel `T = R` itself satisfies `(D)`. -/
theorem parallelTempering_zero_weight_hasPositiveDensity {K : ℕ} (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0}
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    {t : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (ht_meas : ∀ k : Fin K, Measurable (Function.uncurry (t k)))
    (ht_pos : ∀ k : Fin K, ∀ y y' : 𝓨, 0 < t k y y')
    (hR_dens : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      R k y B = ∫⁻ y' in B, (t k y y' : ℝ≥0∞) ∂replicaTarget lam₀ p k)
    (𝓢 : Finset (Sym2 (Fin K))) :
    HasPositiveDensity (parallelTemperingKernel R p hp_meas 𝓢 0) (temperingTarget lam₀ p) := by
  have _ : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  rw [parallelTemperingKernel_zero_weight]
  let tProd : (Fin K → 𝓨) → (Fin K → 𝓨) → ℝ≥0 := fun x x' ↦ ∏ k : Fin K, t k (x k) (x' k)
  have htProd_meas : Measurable (Function.uncurry tProd) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ by
      change Measurable fun q : (Fin K → 𝓨) × (Fin K → 𝓨) ↦
        Function.uncurry (t k) (q.1 k, q.2 k)
      exact (ht_meas k).comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  have htProd_pos : ∀ x x' : Fin K → 𝓨, 0 < tProd x x' := fun x x' ↦
    Finset.prod_pos fun k _ ↦ ht_pos k (x k) (x' k)
  refine ⟨tProd, htProd_meas, htProd_pos, fun x A hA ↦ ?_⟩
  have heq : parallelUpdateKernel R x =
      (temperingTarget lam₀ p).withDensity fun x' ↦ (tProd x x' : ℝ≥0∞) := by
    have hR_wd : ∀ k : Fin K, R k (x k) =
        (replicaTarget lam₀ p k).withDensity fun y' ↦ (t k (x k) y' : ℝ≥0∞) := fun k ↦ by
      ext B hB
      rw [hR_dens k (x k) hB, withDensity_apply _ hB]
    calc
      parallelUpdateKernel R x = Measure.pi fun k ↦ R k (x k) := rfl
      _ = Measure.pi fun k ↦
            (replicaTarget lam₀ p k).withDensity fun y' ↦ (t k (x k) y' : ℝ≥0∞) :=
          congrArg Measure.pi (funext hR_wd)
      _ = (temperingTarget lam₀ p).withDensity fun x' ↦ (tProd x x' : ℝ≥0∞) := by
          have heq_fn : (fun x' : Fin K → 𝓨 ↦ ∏ k : Fin K, (t k (x k) (x' k) : ℝ≥0∞)) =
              fun x' ↦ (tProd x x' : ℝ≥0∞) := by
            ext x'
            simp [tProd]
          rw [temperingTarget_def, measure_pi_withDensity_eq (replicaTarget lam₀ p)
            (fun k y' ↦ t k (x k) y')
            fun k ↦ measurable_snd_slice (ht_meas k) (x k), heq_fn]
  rw [heq, withDensity_apply _ hA]

/-- Within-chain half-refresh Markov kernel `R_0(· | y) = (1 / 2) λ_{[0, 1]} + (1 / 2) δ_y` on
`[0, 1]`. -/
noncomputable def halfResetKernel :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun y := (2 : ℝ≥0∞)⁻¹ • unitIntervalLebesgue + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    exact measurable_const.add ((measurable_const.indicator hA).const_mul _)

theorem halfResetKernel_def (y : Set.Icc (0 : ℝ) 1) :
    halfResetKernel y =
      (2 : ℝ≥0∞)⁻¹ • unitIntervalLebesgue + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y := rfl

instance instIsMarkovKernelHalfResetKernel : IsMarkovKernel halfResetKernel := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [halfResetKernel_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]

/-- `halfResetKernel` leaves `unitIntervalLebesgue` invariant. -/
theorem halfResetKernel_invariant : halfResetKernel.Invariant unitIntervalLebesgue := by
  ext A hA
  rw [Measure.bind_apply hA halfResetKernel.aemeasurable]
  have heq : (fun y : Set.Icc (0 : ℝ) 1 ↦ halfResetKernel y A) =
      fun y ↦ (2 : ℝ≥0∞)⁻¹ * unitIntervalLebesgue A +
        (2 : ℝ≥0∞)⁻¹ * A.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) y := by
    ext y
    rw [halfResetKernel_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA]
  rw [heq, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA,
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- `halfResetKernel` satisfies `(M)` (`HasAtomPlusDensityWith`) with respect to
`unitIntervalLebesgue` with constant density `1 / 2`. -/
theorem halfResetKernel_hasAtomPlusDensityWith :
    HasAtomPlusDensityWith halfResetKernel unitIntervalLebesgue
      (fun _ _ ↦ (1 / 2 : ℝ≥0)) := by
  have hmov : ∀ y : Set.Icc (0 : ℝ) 1,
      movingProb unitIntervalLebesgue (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = (2 : ℝ≥0∞)⁻¹ := fun y ↦ by
    rw [movingProb_def, lintegral_const, measure_univ, mul_one]
    norm_num
  have hhold : ∀ y : Set.Icc (0 : ℝ) 1,
      holdingProb unitIntervalLebesgue (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = 1 / 2 := fun y ↦ by
    rw [holdingProb_def, lintegral_const, measure_univ, mul_one]
    norm_num
  rw [hasAtomPlusDensityWith_iff]
  refine ⟨measurable_const, fun y ↦ ?_, fun y A hA ↦ ?_, fun y ↦ ?_,
    Eventually.of_forall fun _ ↦ by norm_num⟩
  · rw [hmov y]
    norm_num
  · rw [halfResetKernel_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, setLIntegral_const, hhold y]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by norm_num
    have hof : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hhalf, hof]
  · rw [hmov y]
    norm_num

private theorem unitInterval_replicaTarget_one (k : Fin 2) :
    replicaTarget unitIntervalLebesgue (fun _ : Fin 2 ↦ fun _ ↦ (1 : ℝ≥0)) k =
      unitIntervalLebesgue := by
  rw [replicaTarget_def]
  simp

private theorem unitInterval_two_replica_prod_target :
    temperingTarget unitIntervalLebesgue (fun _ : Fin 2 ↦ fun _ ↦ (1 : ℝ≥0)) =
      Measure.pi fun _ : Fin 2 ↦ unitIntervalLebesgue := by
  rw [temperingTarget_def]
  exact congrArg Measure.pi (funext unitInterval_replicaTarget_one)

/-- Explicit 2-replica counterexample on `([0, 1]^2, λ_0^{⊗ 2})` with `p ≡ 1`,
`R_k(· | y) = (1 / 2) λ_0 + (1 / 2) δ_y`, and `𝓢 = {s(0, 1)}`: every standing assumption of
Subsection 7.2 holds (`R_k` is a `π_k`-invariant Markov kernel of shape `(M)` with `κ_k ≡ 1 / 2`
and `θ^- = 1 / 2 > 0`), yet at `ω = 0` the parallel tempering kernel `T = R = R_0 ⊗ R_1` violates
`HasAtomPlusDensity` because the coordinate-slice `([0, 1] \ {0}) × {0}` avoids `(0, 0)`, has
`π`-measure `0`, and receives `R`-mass `1 / 4 > 0`. -/
theorem not_hasAtomPlusDensity_parallelUpdateKernel_unitInterval :
    let R : ∀ _k : Fin 2, Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      fun _ ↦ halfResetKernel
    let p : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun _ _ ↦ 1
    let hp_meas : ∀ k : Fin 2, Measurable (p k) := fun _ ↦ measurable_const
    (∀ k : Fin 2, IsMarkovKernel (R k)) ∧
      (∀ k : Fin 2, (R k).Invariant (replicaTarget unitIntervalLebesgue p k)) ∧
      (∀ k : Fin 2, HasAtomPlusDensity (R k) (replicaTarget unitIntervalLebesgue p k)) ∧
      0 < temperingMinMovingProb (replicaTarget unitIntervalLebesgue p)
        (fun _ _ _ ↦ (1 / 2 : ℝ≥0)) ∧
      parallelTemperingKernel R p hp_meas {s(0, 1)} 0 = parallelUpdateKernel R ∧
      ¬ HasAtomPlusDensity (parallelTemperingKernel R p hp_meas {s(0, 1)} 0)
          (temperingTarget unitIntervalLebesgue p) := by
  intro R p hp_meas
  have _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hmov_k : ∀ (k : Fin 2) (y : Set.Icc (0 : ℝ) 1),
      movingProb (replicaTarget unitIntervalLebesgue p k)
        (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = (2 : ℝ≥0∞)⁻¹ := fun k y ↦ by
    rw [unitInterval_replicaTarget_one k, movingProb_def, lintegral_const, measure_univ, mul_one]
    norm_num
  have hθ_le1 : ∀ (k : Fin 2) (y : Set.Icc (0 : ℝ) 1),
      movingProb (replicaTarget unitIntervalLebesgue p k)
        (fun _ _ ↦ (1 / 2 : ℝ≥0)) y ≤ 1 := fun k y ↦ by
    rw [hmov_k k y]
    norm_num
  have hθ_pos : 0 < temperingMinMovingProb (replicaTarget unitIntervalLebesgue p)
      (fun _ _ _ ↦ (1 / 2 : ℝ≥0)) := by
    rw [temperingMinMovingProb_pos_iff hθ_le1]
    refine ⟨1 / 2, by norm_num, fun k y ↦ ?_⟩
    rw [hmov_k k y, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hzero : parallelTemperingKernel R p hp_meas {s(0, 1)} 0 = parallelUpdateKernel R :=
    parallelTemperingKernel_zero_weight R p hp_meas {s(0, 1)}
  refine ⟨fun _ ↦ inferInstance, fun k ↦ ?_, fun k ↦ ?_, hθ_pos, hzero, fun hM ↦ ?_⟩
  · rw [unitInterval_replicaTarget_one k]
    exact halfResetKernel_invariant
  · rw [unitInterval_replicaTarget_one k]
    exact ⟨fun _ _ ↦ 1 / 2, halfResetKernel_hasAtomPlusDensityWith⟩
  · rw [hzero] at hM
    let y₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let x₀ : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ ↦ y₀
    let A : Set (Fin 2 → Set.Icc (0 : ℝ) 1) :=
      Set.pi Set.univ (fun k : Fin 2 ↦ if k = 0 then {y₀}ᶜ else {y₀})
    have hA_meas : MeasurableSet A :=
      MeasurableSet.univ_pi fun k ↦ by
        by_cases hk : k = 0
        · simp [hk, (measurableSet_singleton y₀).compl]
        · simp [hk, measurableSet_singleton y₀]
    have hx₀_notMem : x₀ ∉ A := by
      simp [A, x₀]
    have hπA : temperingTarget unitIntervalLebesgue p A = 0 := by
      rw [unitInterval_two_replica_prod_target, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (by
        simp [NullSingletonClass.measure_singleton])
    obtain ⟨κ, hMκ⟩ := hM
    have hRA_zero : parallelUpdateKernel R x₀ A = 0 := by
      rw [hMκ.apply_eq x₀ hA_meas, setLIntegral_measure_zero _ _ hπA, zero_add,
        indicator_of_notMem hx₀_notMem, mul_zero]
    have hRA_eq : parallelUpdateKernel R x₀ A = (4 : ℝ≥0∞)⁻¹ := by
      rw [parallelUpdateKernel_apply_pi, Fin.prod_univ_two]
      have h0 : R 0 (x₀ 0) (if (0 : Fin 2) = 0 then {y₀}ᶜ else {y₀}) = (2 : ℝ≥0∞)⁻¹ := by
        simp only [R, ↓reduceIte, halfResetKernel_def, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton y₀).compl]
        have hcomp : unitIntervalLebesgue ({y₀}ᶜ) = 1 := by
          rw [measure_compl (measurableSet_singleton y₀) (measure_ne_top _ _), measure_univ,
            NullSingletonClass.measure_singleton, tsub_zero]
        have hind0 :
            ({y₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)).indicator
              (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) (x₀ 0) = 0 :=
          indicator_of_notMem (by simp [x₀]) _
        rw [hcomp, hind0, mul_one, mul_zero, add_zero]
      have h1 : R 1 (x₀ 1) (if (1 : Fin 2) = 0 then {y₀}ᶜ else {y₀}) = (2 : ℝ≥0∞)⁻¹ := by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [R, hne, ↓reduceIte, halfResetKernel_def, add_apply, smul_apply,
          smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y₀)]
        have hind1 :
            ({y₀} : Set (Set.Icc (0 : ℝ) 1)).indicator
              (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) (x₀ 1) = 1 :=
          indicator_of_mem (by simp [x₀]) _
        rw [NullSingletonClass.measure_singleton, hind1, mul_zero, zero_add, mul_one]
      rw [h0, h1, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    rw [hRA_eq] at hRA_zero
    norm_num at hRA_zero

end ScopeAndErrataRemark

end Papers.arxiv_2608_03353
