module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2601_00151.MDPDefs

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Stationary Regime MDP Properties and Measure Helpers

Formalizes stationary state-marginal equality (`statNextStateMarginal_eq_statStateMarginal`),
policy consistency (`IsStationaryPolicyConsistent`), and value bounds, measurability, $L^2$
integrability, and Bellman fixed-point characterization for `mdpPolicyValue` from Section 2.2 of
`arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.2
  (`\label{stat_MDP}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Measure-Theoretic Instances and Compact Helpers -/

section MeasureHelpers

/-- The state marginal `statStateMarginal π` of a probability measure `π` is a probability
measure. -/
instance instIsProbabilityMeasure_statStateMarginal {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (π : Measure (S × S × ℝ × U)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (statStateMarginal π) := by
  rw [statStateMarginal_def]
  exact ⟨by
    have hm : Measurable (fun z : S × S × ℝ × U ↦ z.2.1) := measurable_fst.comp measurable_snd
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- The state marginal `statStateMarginal π` of a finite measure `π` is a finite measure. -/
instance instIsFiniteMeasure_statStateMarginal {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] :
    IsFiniteMeasure (statStateMarginal π) := by
  rw [statStateMarginal_def]; infer_instance

/-- The stationary transition kernel `statTransKernel π` is a Markov kernel. -/
instance instIsMarkovKernel_statTransKernel {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] :
    IsMarkovKernel (statTransKernel π) := by
  rw [statTransKernel_def]; infer_instance

theorem abs_integral_le_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (fun x ↦ ‖f x‖) ≤ᵐ[μ] fun _ ↦ M :=
    hM.mono fun x hx ↦ by change ‖f x‖ ≤ M; rwa [Real.norm_eq_abs]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M)
    hle).trans_eq (by simp)

theorem stronglyMeasurable_statStageCost {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π] :
    StronglyMeasurable (Function.uncurry (statStageCost π)) := by
  have h1 : StronglyMeasurable fun su : S × U ↦
      ∫ r : ℝ, r ∂(condDistrib (fun z : S × S × ℝ × U ↦ z.2.2.1)
        (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π su) :=
    (measurable_snd (α := S × U) (β := ℝ)).stronglyMeasurable.integral_condDistrib
  have heq : Function.uncurry (statStageCost π) = fun su : S × U ↦
      ∫ r : ℝ, r ∂(condDistrib (fun z : S × S × ℝ × U ↦ z.2.2.1)
        (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π su) := by
    ext ⟨s, u⟩; exact statStageCost_def π s u
  rwa [heq]

theorem isMarkovKernel_coupledStateKernel {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (η : Kernel (S × U) S) [IsMarkovKernel η]
    (γ : Kernel S U) [IsMarkovKernel γ] : IsMarkovKernel (coupledStateKernel η γ) := by
  rw [coupledStateKernel_def]; infer_instance

theorem isMarkovKernel_coupledStateKernel_pow {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] (η : Kernel (S × U) S) [IsMarkovKernel η]
    (γ : Kernel S U) [IsMarkovKernel γ] (t : ℕ) :
    IsMarkovKernel ((coupledStateKernel η γ) ^ t) := by
  have := isMarkovKernel_coupledStateKernel η γ
  induction t with
  | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ t ih =>
    rw [pow_succ]; change IsMarkovKernel (((coupledStateKernel η γ) ^ t) ∘ₖ coupledStateKernel η γ)
    infer_instance

theorem id_prod_kernel_apply {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (γ : Kernel S U) [IsSFiniteKernel γ] (s₀ : S) :
    (Kernel.id ×ₖ γ) s₀ = (γ s₀).map (Prod.mk s₀) := by
  ext B hB
  rw [Kernel.id_prod_apply' γ s₀ hB, Measure.map_apply measurable_prodMk_left hB]

theorem measurable_featureVec {X : Type*} [MeasurableSpace X] {d : ℕ}
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) : Measurable (featureVec φ) := by
  rw [featureVec_def]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (isUnitBoundedBasis_iff.mp hφ).1 i)

theorem norm_featureVec_le {X : Type*} [MeasurableSpace X] {d : ℕ}
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) (x : X) :
    ‖featureVec φ x‖ ≤ √(d : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖(featureVec φ x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [featureVec_ofLp, Real.norm_eq_abs]
        nlinarith [(isUnitBoundedBasis_iff.mp hφ).2 i x, abs_nonneg (φ i x)]
    _ = (d : ℝ) := by simp

theorem measurable_linearApprox {X : Type*} [MeasurableSpace X] {d : ℕ}
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (linearApprox φ θ) := by
  have hsum : linearApprox φ θ = fun x ↦ ∑ i : Fin d, θ.ofLp i * φ i x := by
    ext x; simp [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ ↦ ((isUnitBoundedBasis_iff.mp hφ).1 i).const_mul _

theorem abs_linearApprox_le {X : Type*} [MeasurableSpace X] {d : ℕ}
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    |linearApprox φ θ x| ≤ ∑ i : Fin d, |θ.ofLp i| := by
  have hsum : linearApprox φ θ x = ∑ i : Fin d, θ.ofLp i * φ i x := by
    simp [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hsum]
  calc |∑ i : Fin d, θ.ofLp i * φ i x| ≤ ∑ i : Fin d, |θ.ofLp i * φ i x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |θ.ofLp i| * |φ i x| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |θ.ofLp i| * 1 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((isUnitBoundedBasis_iff.mp hφ).2 i x) (abs_nonneg _)
    _ = ∑ i : Fin d, |θ.ofLp i| := by simp

theorem inner_toEuclideanLin_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : Fin d, ∑ j : Fin d, (u.ofLp i * v.ofLp j) * A i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ v.ofLp) ⬝ᵥ star u.ofLp = _
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end MeasureHelpers

/-! ### Section 2.2: Stationary Regime MDP Properties -/

section StationaryRegimeMDP

/-- Almost-sure Cesàro averaging of the joint process $Z_t = (S_{t+1}, S_t, C_t, U_t)$ implies
that the stationary next-state and current-state marginals coincide:
`statNextStateMarginal π = statStateMarginal π`. -/
theorem statNextStateMarginal_eq_statStateMarginal {Ω S U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace U] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure (S × S × ℝ × U)} [IsFiniteMeasure π]
    {sProc : ℕ → Ω → S} {cProc : ℕ → Ω → ℝ} {uProc : ℕ → Ω → U}
    (hcesaro : ∀ f : S × S × ℝ × U → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        f (jointProcess sProc cProc uProc (t + 1) ω)) atTop (𝓝 (∫ z, f z ∂π))) :
    statNextStateMarginal π = statStateMarginal π := by
  have : IsFiniteMeasure (statNextStateMarginal π) := by
    rw [statNextStateMarginal_def]; infer_instance
  ext A hA
  suffices hreal : (statNextStateMarginal π).real A = (statStateMarginal π).real A by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (statNextStateMarginal π) A),
      ← ENNReal.ofReal_toReal (measure_ne_top (statStateMarginal π) A)]
    exact congrArg ENNReal.ofReal hreal
  let indA : S → ℝ := A.indicator 1
  have hindA_meas : Measurable indA := measurable_const.indicator hA
  have hindA_bdd : ∀ s : S, |indA s| ≤ 1 := fun s ↦ by by_cases hs : s ∈ A <;> simp [indA, hs]
  let f₁ : S × S × ℝ × U → ℝ := fun z ↦ indA z.1
  let f₀ : S × S × ℝ × U → ℝ := fun z ↦ indA z.2.1
  have hf₁ := hcesaro f₁ (hindA_meas.comp measurable_fst) ⟨1, fun z ↦ hindA_bdd z.1⟩
  have hf₀ := hcesaro f₀ (hindA_meas.comp (measurable_fst.comp measurable_snd))
    ⟨1, fun z ↦ hindA_bdd z.2.1⟩
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω₁, hω₀⟩ := (hf₁.and hf₀).exists
  have hdiff : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (f₁ (jointProcess sProc cProc uProc (t + 1) ω) -
        f₀ (jointProcess sProc cProc uProc (t + 1) ω)))
      atTop (𝓝 (∫ z, f₁ z ∂π - ∫ z, f₀ z ∂π)) := by
    simpa only [Finset.sum_sub_distrib, mul_sub] using hω₁.sub hω₀
  have htele : ∀ N : ℕ, ∑ t ∈ Finset.range N,
      (f₁ (jointProcess sProc cProc uProc (t + 1) ω) -
        f₀ (jointProcess sProc cProc uProc (t + 1) ω)) =
      indA (sProc (N + 1) ω) - indA (sProc 1 ω) := fun N ↦ by
    simpa only [f₁, f₀, jointProcess_apply] using
      Finset.sum_range_sub (fun k ↦ indA (sProc (k + 1) ω)) N
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (indA (sProc (N + 1) ω) - indA (sProc 1 ω)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 : ℝ)
      rw [zero_mul] at h; exact h
    refine squeeze_zero_norm (fun N ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    exact (abs_sub _ _).trans (by linarith [hindA_bdd (sProc (N + 1) ω), hindA_bdd (sProc 1 ω)])
  have hint_eq : ∫ z, f₁ z ∂π = ∫ z, f₀ z ∂π := sub_eq_zero.mp <|
    tendsto_nhds_unique (hdiff.congr fun N ↦ by rw [htele]) hzero
  have h₁_eq : (statNextStateMarginal π).real A = ∫ z, f₁ z ∂π := by
    rw [statNextStateMarginal_def, ← integral_indicator_one hA,
      integral_map measurable_fst.aemeasurable hindA_meas.aestronglyMeasurable]
  have h₀_eq : (statStateMarginal π).real A = ∫ z, f₀ z ∂π := by
    rw [statStateMarginal_def, ← integral_indicator_one hA]
    exact integral_map (measurable_fst.comp measurable_snd).aemeasurable
      hindA_meas.aestronglyMeasurable
  rw [h₁_eq, h₀_eq, hint_eq]

/-- Stationary policy-consistency condition for a joint stationary distribution $\pi$ on
$S \times S \times \mathbb{R} \times U$ and Markov policy $\gamma$: the state-action marginal
factors as $\pi_S \otimes \gamma$ and the consecutive state marginals coincide. -/
def IsStationaryPolicyConsistent {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (π : Measure (S × S × ℝ × U)) (γ : Kernel S U) : Prop :=
  statStateActionMarginal π = (statStateMarginal π) ⊗ₘ γ ∧
    statNextStateMarginal π = statStateMarginal π

theorem isStationaryPolicyConsistent_def {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (π : Measure (S × S × ℝ × U)) (γ : Kernel S U) :
    IsStationaryPolicyConsistent π γ =
      (statStateActionMarginal π = (statStateMarginal π) ⊗ₘ γ ∧
        statNextStateMarginal π = statStateMarginal π) := by rfl

@[simp]
theorem isStationaryPolicyConsistent_iff {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} {γ : Kernel S U} :
    IsStationaryPolicyConsistent π γ ↔
      statStateActionMarginal π = (statStateMarginal π) ⊗ₘ γ ∧
        statNextStateMarginal π = statStateMarginal π := by rfl

/-- When actions $U_t$ are sampled conditionally from $\gamma(\cdot \mid S_t)$ given $\mathcal{F}_t$
and the joint process satisfies almost-sure Cesàro averaging against $\pi$, stationary policy
consistency `IsStationaryPolicyConsistent π γ` holds automatically via the martingale strong law of
large numbers. -/
theorem isStationaryPolicyConsistent_of_condExp_and_cesaro {Ω S U : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure (S × S × ℝ × U)} [IsFiniteMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ]
    {sProc : ℕ → Ω → S} {cProc : ℕ → Ω → ℝ} {uProc : ℕ → Ω → U}
    (hs_meas : ∀ t : ℕ, Measurable[ℱ t] (sProc t))
    (hu_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (uProc t))
    (hu_cond : ∀ B : Set (S × U), MeasurableSet B → ∀ t : ℕ,
      P[fun ω ↦ B.indicator (1 : S × U → ℝ) (sProc t ω, uProc t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ ∫ u, B.indicator (1 : S × U → ℝ) (sProc t ω, u) ∂(γ (sProc t ω)))
    (hcesaro : ∀ f : S × S × ℝ × U → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        f (jointProcess sProc cProc uProc (t + 1) ω)) atTop (𝓝 (∫ z, f z ∂π))) :
    IsStationaryPolicyConsistent π γ := by
  refine ⟨?_, statNextStateMarginal_eq_statStateMarginal hcesaro⟩
  have : IsFiniteMeasure (statStateActionMarginal π) := by
    rw [statStateActionMarginal_def]; infer_instance
  ext B hB
  suffices hreal : (statStateActionMarginal π).real B = ((statStateMarginal π) ⊗ₘ γ).real B by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (statStateActionMarginal π) B),
      ← ENNReal.ofReal_toReal (measure_ne_top ((statStateMarginal π) ⊗ₘ γ) B)]
    exact congrArg ENNReal.ofReal hreal
  let indB : S × U → ℝ := B.indicator 1
  have hindB_meas : Measurable indB := measurable_const.indicator hB
  have hindB_bdd : ∀ su : S × U, |indB su| ≤ 1 := fun su ↦ by
    by_cases hsu : su ∈ B <;> simp [indB, hsu]
  let g : S → ℝ := fun s ↦ ∫ u, indB (s, u) ∂(γ s)
  have hg_eq : ∀ s : S, g s = (γ s).real (Prod.mk s ⁻¹' B) := fun s ↦ by
    have hpre : (fun u ↦ indB (s, u)) = (Prod.mk s ⁻¹' B).indicator 1 := by
      ext u; by_cases hu : (s, u) ∈ B <;> simp [indB, hu]
    rw [show g s = ∫ u, (Prod.mk s ⁻¹' B).indicator (1 : U → ℝ) u ∂(γ s) by rw [← hpre],
      integral_indicator_one (measurable_prodMk_left hB)]
  have hg_meas : Measurable g := by
    rw [funext hg_eq]; exact (Kernel.measurable_kernel_prodMk_left hB).ennreal_toReal
  have hg_bdd : ∀ s : S, |g s| ≤ 1 := fun s ↦ by
    rw [hg_eq, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (k + 1)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij 1)
      le' := fun k ↦ ℱ.le (k + 1) }
  let d : ℕ → Ω → ℝ := fun n ω ↦
    indB (sProc (n + 1) ω, uProc (n + 1) ω) - g (sProc (n + 1) ω)
  have hd_bdd : ∀ n ω, |d n ω| ≤ 2 := fun n ω ↦ by
    have h1 := hindB_bdd (sProc (n + 1) ω, uProc (n + 1) ω)
    have h2 := hg_bdd (sProc (n + 1) ω)
    exact (abs_sub _ _).trans (by linarith)
  have hd_meas_succ : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (d n) := fun n ↦ by
    have hs1 : Measurable[ℱ (n + 2)] (sProc (n + 1)) :=
      (hs_meas (n + 1)).mono (ℱ.mono (Nat.le_succ (n + 1))) le_rfl
    exact ((hindB_meas.comp (hs1.prodMk (hu_meas (n + 1)))).sub
      (hg_meas.comp hs1)).stronglyMeasurable
  have hd_L2 : ∀ n, MemLp (d n) 2 P := fun n ↦
    MemLp.of_bound ((hd_meas_succ n).mono (𝒢.le (n + 1))).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd n ω)
  have hd_md : IsMartingaleDifference d 𝒢 P := isMartingaleDifference_iff.mpr <| by
    refine ⟨hd_meas_succ, fun n ↦ (hd_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hind_int : Integrable (fun ω ↦ indB (sProc (n + 1) ω, uProc (n + 1) ω)) P := by
      have hs1 : Measurable (sProc (n + 1)) := (hs_meas (n + 1)).mono (ℱ.le (n + 1)) le_rfl
      have hu1 : Measurable (uProc (n + 1)) := (hu_meas (n + 1)).mono (ℱ.le (n + 2)) le_rfl
      exact Integrable.mono' (integrable_const 1)
        (hindB_meas.comp (hs1.prodMk hu1)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hindB_bdd _)
    have hg_sm : StronglyMeasurable[𝒢 n] (fun ω ↦ g (sProc (n + 1) ω)) :=
      (hg_meas.comp (hs_meas (n + 1))).stronglyMeasurable
    have hg_int : Integrable (fun ω ↦ g (sProc (n + 1) ω)) P :=
      Integrable.mono' (integrable_const 1) (hg_sm.mono (𝒢.le n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
    have hcond_g := condExp_of_stronglyMeasurable (𝒢.le n) hg_sm hg_int
    have hdn_eq : d n = (fun ω ↦ indB (sProc (n + 1) ω, uProc (n + 1) ω)) -
        fun ω ↦ g (sProc (n + 1) ω) := rfl
    filter_upwards [condExp_sub hind_int hg_int (𝒢 n), hu_cond B hB (n + 1)] with ω hsub hcond
    rw [hdn_eq, hsub, Pi.sub_apply, Pi.zero_apply]
    have h1 : P[fun ω' ↦ indB (sProc (n + 1) ω', uProc (n + 1) ω') | 𝒢 n] ω =
        g (sProc (n + 1) ω) := hcond
    rw [h1, congrFun hcond_g ω, sub_self]
  have hslln := hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 ⟨4, fun n ↦ by
    refine (integral_mono ((hd_L2 n).integrable_norm_pow (by norm_num))
      (integrable_const 4) fun ω ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]; nlinarith [hd_bdd n ω, abs_nonneg (d n ω)]⟩
  let f_su : S × S × ℝ × U → ℝ := fun z ↦ indB (z.2.1, z.2.2.2)
  let f_g : S × S × ℝ × U → ℝ := fun z ↦ g z.2.1
  have hf_su := hcesaro f_su
    (hindB_meas.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))) ⟨1, fun z ↦ hindB_bdd _⟩
  have hf_g := hcesaro f_g (hg_meas.comp (measurable_fst.comp measurable_snd))
    ⟨1, fun z ↦ hg_bdd _⟩
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, ⟨hω_m, hω_su⟩, hω_g⟩ := ((hslln.and hf_su).and hf_g).exists
  have hsub_n : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (n + 1), d t ω)
      atTop (𝓝 (∫ z, f_su z ∂π - ∫ z, f_g z ∂π)) := by
    refine ((hω_su.sub hω_g).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp only [Function.comp_apply, ← mul_sub, ← Finset.sum_sub_distrib, f_su, f_g,
      jointProcess_apply, d]
  have hdn_zero : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ * d n ω)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (2 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul_const
          (2 : ℝ)
      rw [zero_mul] at h; exact h
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hd_bdd n ω) (by positivity)
  have hm_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (n + 1), d t ω)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hω_m.add hdn_zero).congr fun n ↦ by
      rw [Finset.sum_range_succ, ← martingaleSum_def, Nat.cast_add, Nat.cast_one,
        smul_eq_mul, mul_add]
  have hint_eq : ∫ z, f_su z ∂π = ∫ z, f_g z ∂π :=
    sub_eq_zero.mp (tendsto_nhds_unique hsub_n hm_zero)
  have h_lhs : (statStateActionMarginal π).real B = ∫ z, f_su z ∂π := by
    rw [statStateActionMarginal_def, ← integral_indicator_one hB]
    exact integral_map ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).aemeasurable
      hindB_meas.aestronglyMeasurable
  have h_rhs : ((statStateMarginal π) ⊗ₘ γ).real B = ∫ z, f_g z ∂π := by
    have hintB : Integrable indB ((statStateMarginal π) ⊗ₘ γ) :=
      (integrable_const (1 : ℝ)).indicator hB
    rw [← integral_indicator_one hB,
      show ∫ x, B.indicator (1 : S × U → ℝ) x ∂((statStateMarginal π) ⊗ₘ γ) =
        ∫ x, indB x ∂((statStateMarginal π) ⊗ₘ γ) by rfl,
      Measure.integral_compProd hintB, statStateMarginal_def]
    exact integral_map (measurable_fst.comp measurable_snd).aemeasurable
      hg_meas.aestronglyMeasurable
  rw [h_lhs, h_rhs, hint_eq]

/-- Uniform bound $|J_\beta^\pi(s_0, \gamma)| \le M / (1 - \beta)$ on the infinite-horizon
discounted policy value when the stage cost satisfies $|c(s, u)| \le M$. -/
theorem abs_mdpPolicyValue_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η]
    {γ : Kernel S U} [IsMarkovKernel γ] {β M : ℝ}
    (hM : ∀ s u, |c s u| ≤ M) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s₀ : S) :
    |mdpPolicyValue c η γ β s₀| ≤ M / (1 - β) := by
  have hterm_le : ∀ t : ℕ,
      ‖β ^ t * ∫ s, (∫ u, c s u ∂(γ s)) ∂(((coupledStateKernel η γ) ^ t) s₀)‖ ≤ M * β ^ t := by
    intro t
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hβ₀ t)
    exact abs_integral_le_of_ae_le (ae_of_all _ fun s ↦
      abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ hM s u))
  rw [mdpPolicyValue_apply, ← Real.norm_eq_abs]
  have hsum : Summable (fun t : ℕ ↦ M * β ^ t) :=
    (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M
  have hterm_sum : Summable (fun t : ℕ ↦
      β ^ t * ∫ s, (∫ u, c s u ∂(γ s)) ∂(((coupledStateKernel η γ) ^ t) s₀)) :=
    hsum.of_norm_bounded hterm_le
  refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
  refine (Summable.tsum_le_tsum hterm_le hterm_sum.norm hsum).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]

/-- Measurability of the infinite-horizon discounted policy value `mdpPolicyValue c η γ β` when
`c` is jointly measurable and uniformly bounded. -/
theorem measurable_mdpPolicyValue {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η]
    {γ : Kernel S U} [IsMarkovKernel γ] {β M : ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : Measurable (mdpPolicyValue c η γ β) := by
  let cBar : S → ℝ := fun s ↦ ∫ u, c s u ∂(γ s)
  have hcBar_sm : StronglyMeasurable cBar := hc_meas.stronglyMeasurable.integral_kernel_prod_right
  let v : ℕ → S → ℝ := fun t s₀ ↦ ∫ s, cBar s ∂(((coupledStateKernel η γ) ^ t) s₀)
  have hv_meas : ∀ t : ℕ, Measurable (v t) := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    exact hcBar_sm.integral_kernel.measurable
  refine measurable_of_tendsto_metrizable
    (f := fun N s₀ ↦ ∑ t ∈ Finset.range N, β ^ t * v t s₀)
    (fun N ↦ Finset.measurable_sum _ fun t _ ↦ (hv_meas t).const_mul (β ^ t)) ?_
  rw [tendsto_pi_nhds]; intro s₀
  have hsum : Summable (fun t : ℕ ↦ β ^ t * v t s₀) := by
    refine ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_norm_bounded fun t ↦ ?_
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hβ₀ t)
    exact abs_integral_le_of_ae_le (ae_of_all _ fun s ↦
      abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ hM s u))
  simpa only [mdpPolicyValue_apply] using hsum.hasSum.tendsto_sum_nat

/-- Square-integrability of `mdpPolicyValue c η γ β` with respect to any finite measure $\mu$
under bounded measurable stage costs. -/
theorem memLp_two_mdpPolicyValue {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η]
    {γ : Kernel S U} [IsMarkovKernel γ] {β M : ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ : Measure S) [IsFiniteMeasure μ] :
    MemLp (mdpPolicyValue c η γ β) 2 μ := by
  refine MemLp.of_bound
    (measurable_mdpPolicyValue hc_meas hM hβ₀ hβ₁).aestronglyMeasurable
    (max M 0 / (1 - β)) (ae_of_all _ fun s₀ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_mdpPolicyValue_le hM hβ₀ hβ₁ s₀).trans <|
    div_le_div_of_nonneg_right (le_max_left M 0) (sub_nonneg.mpr hβ₁.le)

/-- Pointwise policy Bellman fixed-point equation $T^\gamma J_\beta^\pi = J_\beta^\pi$ for the
infinite-horizon discounted policy value `mdpPolicyValue`. -/
theorem policyBellmanFun_mdpPolicyValue_eq {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η]
    {γ : Kernel S U} [IsMarkovKernel γ] {β M : ℝ}
    (hc_meas : Measurable (Function.uncurry c)) (hM : ∀ s u, |c s u| ≤ M)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    policyBellmanFun c η γ β (mdpPolicyValue c η γ β) = mdpPolicyValue c η γ β := by
  ext s₀
  have hM_nn : 0 ≤ M := by
    have h0 : |∫ u, c s₀ u ∂(γ s₀)| ≤ M :=
      abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ hM s₀ u)
    exact (abs_nonneg _).trans h0
  let cBar : S → ℝ := fun s ↦ ∫ u, c s u ∂(γ s)
  have hcBar_sm : StronglyMeasurable cBar := hc_meas.stronglyMeasurable.integral_kernel_prod_right
  have hcBar_bdd : ∀ s : S, |cBar s| ≤ M := fun s ↦
    abs_integral_le_of_ae_le (ae_of_all _ fun u ↦ hM s u)
  let P := coupledStateKernel η γ
  have : IsMarkovKernel P := isMarkovKernel_coupledStateKernel η γ
  let v : ℕ → S → ℝ := fun t x ↦ ∫ s, cBar s ∂((P ^ t) x)
  have hv_sm : ∀ t : ℕ, StronglyMeasurable (v t) := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    exact hcBar_sm.integral_kernel
  have hv_bdd : ∀ (t : ℕ) (x : S), |v t x| ≤ M := fun t x ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    exact abs_integral_le_of_ae_le (ae_of_all _ fun s ↦ hcBar_bdd s)
  have hv_zero : v 0 s₀ = cBar s₀ := by
    change ∫ s, cBar s ∂(Kernel.id s₀) = cBar s₀
    rw [Kernel.id_apply, integral_dirac' cBar s₀ hcBar_sm]
  have hv_succ : ∀ t : ℕ, v (t + 1) s₀ = ∫ s₁, v t s₁ ∂(P s₀) := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    have hint : Integrable cBar (((P ^ t) ∘ₖ P) s₀) :=
      Integrable.mono' (integrable_const M) hcBar_sm.aestronglyMeasurable
        (ae_of_all _ fun s ↦ hcBar_bdd s)
    have hpow : P ^ (t + 1) = (P ^ t) ∘ₖ P := pow_succ P t
    rw [show v (t + 1) s₀ = ∫ s, cBar s ∂((P ^ (t + 1)) s₀) by rfl, hpow]
    exact ProbabilityTheory.Kernel.integral_comp hint
  let J := mdpPolicyValue c η γ β
  have hJ_sm : StronglyMeasurable J :=
    (measurable_mdpPolicyValue hc_meas hM hβ₀ hβ₁).stronglyMeasurable
  have hJ_bdd : ∀ s₁ : S, |J s₁| ≤ M / (1 - β) := abs_mdpPolicyValue_le hM hβ₀ hβ₁
  have hJ_int_P : Integrable J (P s₀) :=
    Integrable.mono' (integrable_const (M / (1 - β))) hJ_sm.aestronglyMeasurable
      (ae_of_all _ fun s₁ ↦ hJ_bdd s₁)
  have hP_J_eq_sum : ∫ s₁, J s₁ ∂(P s₀) = ∑' t : ℕ, β ^ t * v (t + 1) s₀ := by
    have hdom : Tendsto (fun N : ℕ ↦ ∫ s₁, (∑ t ∈ Finset.range N, β ^ t * v t s₁) ∂(P s₀))
        atTop (𝓝 (∫ s₁, J s₁ ∂(P s₀))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M / (1 - β))
        (fun N ↦ (Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
          (hv_sm t).const_mul (β ^ t)).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ ae_of_all _ fun s₁ ↦ ?_) (ae_of_all _ fun s₁ ↦ ?_)
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsumM : Summable (fun t : ℕ ↦ M * β ^ t) :=
          (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M
        refine ((Finset.sum_le_sum fun t _ ↦ ?_).trans
          (hsumM.sum_le_tsum _ fun t _ ↦ mul_nonneg hM_nn (pow_nonneg hβ₀ t))).trans_eq ?_
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hv_bdd t s₁) (pow_nonneg hβ₀ t)
        · rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]
      · have hsum_s₁ : Summable (fun t : ℕ ↦ β ^ t * v t s₁) :=
          ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_norm_bounded fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
            exact mul_le_mul_of_nonneg_right (hv_bdd t s₁) (pow_nonneg hβ₀ t)
        simpa only [J, mdpPolicyValue_apply, v, P] using hsum_s₁.hasSum.tendsto_sum_nat
    have hint_vt : ∀ t : ℕ, Integrable (fun s₁ ↦ β ^ t * v t s₁) (P s₀) := fun t ↦
      (Integrable.mono' (integrable_const M) (hv_sm t).aestronglyMeasurable
        (ae_of_all _ fun s₁ ↦ hv_bdd t s₁)).const_mul (β ^ t)
    have hsum_v1 : Summable (fun t : ℕ ↦ β ^ t * v (t + 1) s₀) :=
      ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_norm_bounded fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd (t + 1) s₀) (pow_nonneg hβ₀ t)
    refine tendsto_nhds_unique hdom (hsum_v1.hasSum.tendsto_sum_nat.congr fun N ↦ ?_)
    rw [integral_finsetSum _ fun t _ ↦ hint_vt t]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hv_succ t, integral_const_mul]
  have hP_J_eq_iter : ∫ s₁, J s₁ ∂(P s₀) = ∫ u, (∫ s₁, J s₁ ∂(η (s₀, u))) ∂(γ s₀) := by
    have hJ_int_comp : Integrable J ((η ∘ₖ (Kernel.id ×ₖ γ)) s₀) := by
      rwa [← coupledStateKernel_def]
    rw [show P = η ∘ₖ (Kernel.id ×ₖ γ) from coupledStateKernel_def η γ,
      ProbabilityTheory.Kernel.integral_comp hJ_int_comp, id_prod_kernel_apply,
      integral_map measurable_prodMk_left.aemeasurable hJ_sm.integral_kernel.aestronglyMeasurable]
  have hc_int : Integrable (c s₀) (γ s₀) :=
    Integrable.mono' (integrable_const M)
      (hc_meas.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun u ↦ hM s₀ u)
  have hJ_u_int : Integrable (fun u ↦ β * ∫ s₁, J s₁ ∂(η (s₀, u))) (γ s₀) := by
    refine (Integrable.mono' (integrable_const (M / (1 - β)))
      (hJ_sm.integral_kernel.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun u ↦ abs_integral_le_of_ae_le (ae_of_all _ fun s₁ ↦ hJ_bdd s₁))).const_mul β
  have hsum_v : Summable (fun t : ℕ ↦ β ^ t * v t s₀) :=
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left M).of_norm_bounded fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hv_bdd t s₀) (pow_nonneg hβ₀ t)
  rw [policyBellmanFun_apply, integral_add hc_int hJ_u_int, integral_const_mul, ← hP_J_eq_iter,
    hP_J_eq_sum, ← tsum_mul_left]
  conv_rhs => rw [mdpPolicyValue_apply, hsum_v.tsum_eq_zero_add]
  rw [pow_zero, one_mul, hv_zero]
  exact congrArg (cBar s₀ + ·) (tsum_congr fun t ↦ by rw [pow_succ', mul_assoc])

end StationaryRegimeMDP

end Papers.arxiv_2601_00151
