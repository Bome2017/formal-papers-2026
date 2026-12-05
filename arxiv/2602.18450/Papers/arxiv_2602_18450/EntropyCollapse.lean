module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2602_18450.Model

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Entropy Collapse and State Entanglement under Full Alignment

Formalizes Section 3.2 (Theorem 2) of Faruk Alpay and Bugra Kilictas,
*Asymptotic Semantic Collapse in Hierarchical Optimization* (`arXiv:2602.18450v1`):

1. **Conditional entropy and mutual information (Theorem 2)**: for a peripheral
   agent state `X` and anchor state `A`, `H(X | A) = H(X) - I(X; A)` with
   `0 ≤ H(X | A) ≤ H(X)`; when `X` and `A` are independent (`X ⟂ᵢ[P] A`), `I(X; A) = 0` and
   `H(X | A) = H(X)` (atomic state).
2. **Zero conditional entropy at full alignment (Theorem 2)**: when `X =ᵐ[P] A` (or
   `X =ᵐ[P] f ∘ A`), `H(X | A) = 0` and `I(X; A) = H(X)` (complete contextual entanglement).
3. **Asymptotic entropy collapse (Theorem 2)**: if a sequence of peripheral states
   `X t : Ω → 𝒳` on a finite semantic alphabet `𝒳` (`2 ≤ Fintype.card 𝒳`) converges in probability
   to the anchor `A` (`Tendsto (fun t ↦ P.real {ω | X t ω ≠ A ω}) atTop (𝓝 0)`), then by Fano's
   inequality `condEntropyRVReal (X t) A P → 0` and `shannonEntropyRVReal (X t) P -
   (mutualInfoRV (X t) A P).toReal → 0` as `t → ∞`. Moreover, when `A` is almost surely constant
   at `a`, the unconditional entropy `shannonEntropyRVReal (X t) P → 0` as well.
4. **Gaussian differential entropy collapse and many-to-one fiber collapse**: closed-form
   univariate Gaussian differential entropy `diffEntropy (gaussianReal a v) =
   2⁻¹ * log (2 * π * exp 1 * v) → ⊥` as variance `v → 0⁺`, and exact fiber cardinality
   `Nat.card {x : 𝒳 // idealContractualMap x a = a} = Nat.card 𝒳`.

## Main declarations

* `Papers.arxiv_2602_18450.condEntropyRVReal_eq_sub_mutualInfoRV`,
  `Papers.arxiv_2602_18450.condEntropyRVReal_of_indepFun`,
  `Papers.arxiv_2602_18450.condEntropyRVReal_eq_zero_of_ae_eq`,
  `Papers.arxiv_2602_18450.mutualInfoRV_eq_shannonEntropyRVReal_of_ae_eq`.
* `Papers.arxiv_2602_18450.entropy_collapse_asymptotic`,
  `Papers.arxiv_2602_18450.entropy_collapse_of_tendsto_ae`,
  `Papers.arxiv_2602_18450.shannonEntropyRVReal_tendsto_zero_of_ae_const`.
* `Papers.arxiv_2602_18450.gaussian_diffEntropy_formula`,
  `Papers.arxiv_2602_18450.gaussian_diffEntropy_tendsto_bot`,
  `Papers.arxiv_2602_18450.card_fiber_idealContractualMap`.

## Source correspondence

* Section 3.2 (Theorem 2): `condEntropyRVReal_eq_sub_mutualInfoRV`,
  `condEntropyRVReal_of_indepFun`, `condEntropyRVReal_eq_zero_of_ae_eq`,
  `mutualInfoRV_eq_shannonEntropyRVReal_of_ae_eq`, `entropy_collapse_asymptotic`,
  `entropy_collapse_of_tendsto_ae`, `shannonEntropyRVReal_tendsto_zero_of_ae_const`,
  `gaussian_diffEntropy_formula`, `gaussian_diffEntropy_tendsto_bot`,
  `card_fiber_idealContractualMap`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Conditional Entropy, Independence, and Full Alignment (Theorem 2) -/

section DiscreteEntropyCollapse

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]

/-- **Conditional entropy decomposition**: `H(X | A) = H(X) - I(X; A)` and `0 ≤ H(X | A) ≤ H(X)`
for discrete random variables `X, A : Ω → 𝒳` on a probability space `(Ω, P)`. -/
theorem condEntropyRVReal_eq_sub_mutualInfoRV {X A : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hA : AEMeasurable A P) :
    condEntropyRVReal X A P = shannonEntropyRVReal X P - (mutualInfoRV X A P).toReal ∧
      0 ≤ condEntropyRVReal X A P ∧
      condEntropyRVReal X A P ≤ shannonEntropyRVReal X P := by
  refine ⟨?_, condEntropyRVReal_nonneg X A P, condEntropyRVReal_le_shannonEntropyRVReal hX hA⟩
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hA]

/-- **Atomic state (unentangled initialization)**: if `X₀` and `A` are independent (`X₀ ⟂ᵢ[P] A`),
then `H(X₀ | A) = H(X₀)` and `I(X₀; A) = 0`. -/
theorem condEntropyRVReal_of_indepFun {X₀ A : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₀ : AEMeasurable X₀ P) (hA : AEMeasurable A P)
    (hindep : X₀ ⟂ᵢ[P] A) :
    condEntropyRVReal X₀ A P = shannonEntropyRVReal X₀ P ∧
      (mutualInfoRV X₀ A P).toReal = 0 := by
  have hcond : condEntropyRVReal X₀ A P = shannonEntropyRVReal X₀ P :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hX₀ hA).mpr hindep
  refine ⟨hcond, ?_⟩
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX₀ hA, hcond, sub_self]

/-- **Full alignment implies zero conditional entropy**: if `X =ᵐ[P] A`, then `H(X | A) = 0`. -/
theorem condEntropyRVReal_eq_zero_of_ae_eq {X A : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hae : X =ᵐ[P] A) :
    condEntropyRVReal X A P = 0 := by
  have hmap : P.map (fun ω ↦ (X ω, A ω)) = P.map (fun ω ↦ ((id ∘ A) ω, A ω)) :=
    Measure.map_congr (hae.mono fun ω hω ↦ by simp [hω])
  rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
  exact condEntropyRVReal_comp_self measurable_id hA

/-- **Full alignment implies maximal mutual information**: if `X =ᵐ[P] A`, then
`I(X; A) = H(X)`, meaning the anchor `A` completely explains `X`. -/
theorem mutualInfoRV_eq_shannonEntropyRVReal_of_ae_eq {X A : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hA : AEMeasurable A P)
    (hae : X =ᵐ[P] A) :
    (mutualInfoRV X A P).toReal = shannonEntropyRVReal X P := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hA,
    condEntropyRVReal_eq_zero_of_ae_eq hA hae, sub_zero]

/-- **Fano upper bound for alignment error**: for `2 ≤ Fintype.card 𝒳`, the conditional entropy
`H(X | A)` is bounded by `h_bin(P(X ≠ A)) + P(X ≠ A) * log(|𝒳| - 1)`. -/
theorem condEntropyRVReal_le_fano_alignment {X A : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hcard : 2 ≤ Fintype.card 𝒳)
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) :
    condEntropyRVReal X A P ≤
      Real.binEntropy (P.real {ω | A ω ≠ X ω}) +
        P.real {ω | A ω ≠ X ω} * Real.log ((Fintype.card 𝒳 : ℝ) - 1) :=
  condEntropyRVReal_le_binEntropy_add_mul_log hcard hX hA measurable_id

/-- **Theorem 2 (Asymptotic Entropy Collapse under Full Alignment)**:
Suppose `2 ≤ Fintype.card 𝒳` and `X t : Ω → 𝒳` converges to `A : Ω → 𝒳` in probability as
`t → ∞` (`P.real {ω | X t ω ≠ A ω} → 0`). Then:
1. `H(X t | A) → 0` as `t → ∞`, and
2. `H(X t) - I(X t; A) → 0` as `t → ∞`. -/
theorem entropy_collapse_asymptotic {ι : Type*} {l : Filter ι}
    {X : ι → Ω → 𝒳} {A : Ω → 𝒳} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcard : 2 ≤ Fintype.card 𝒳)
    (hX : ∀ t : ι, AEMeasurable (X t) P) (hA : AEMeasurable A P)
    (hconv : Tendsto (fun t : ι ↦ P.real {ω | X t ω ≠ A ω}) l (𝓝 0)) :
    Tendsto (fun t : ι ↦ condEntropyRVReal (X t) A P) l (𝓝 0) ∧
      Tendsto (fun t : ι ↦ shannonEntropyRVReal (X t) P - (mutualInfoRV (X t) A P).toReal)
        l (𝓝 0) := by
  have hconv' : Tendsto (fun t : ι ↦ P.real {ω | A ω ≠ X t ω}) l (𝓝 0) :=
    hconv.congr fun t ↦ by
      congr 1; ext ω; exact ne_comm
  have hbin : Tendsto (fun t : ι ↦ Real.binEntropy (P.real {ω | A ω ≠ X t ω})) l (𝓝 0) := by
    have hcont : ContinuousAt Real.binEntropy 0 := Real.binEntropy_continuous.continuousAt
    simpa [Function.comp_def, Real.binEntropy_zero] using hcont.tendsto.comp hconv'
  have hlin : Tendsto
      (fun t : ι ↦ P.real {ω | A ω ≠ X t ω} * Real.log ((Fintype.card 𝒳 : ℝ) - 1)) l (𝓝 0) := by
    simpa using hconv'.mul_const (Real.log ((Fintype.card 𝒳 : ℝ) - 1))
  have hupper : Tendsto (fun t : ι ↦
      Real.binEntropy (P.real {ω | A ω ≠ X t ω}) +
        P.real {ω | A ω ≠ X t ω} * Real.log ((Fintype.card 𝒳 : ℝ) - 1)) l (𝓝 0) := by
    simpa using hbin.add hlin
  have hcond_lim : Tendsto (fun t : ι ↦ condEntropyRVReal (X t) A P) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t ↦ condEntropyRVReal_nonneg (X t) A P)
      (fun t ↦ condEntropyRVReal_le_fano_alignment hcard (hX t) hA)
  refine ⟨hcond_lim, hcond_lim.congr fun t ↦ ?_⟩
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX t) hA]

/-- **Almost-sure metric alignment implies entropy collapse**: when `𝒳` carries a discrete
topology (such as a finite semantic alphabet) and `X n ω → A ω` for `P`-almost every `ω`,
`P.real {ω | X n ω ≠ A ω} → 0` and hence `H(X n | A) → 0`. -/
theorem entropy_collapse_of_tendsto_ae [TopologicalSpace 𝒳] [DiscreteTopology 𝒳]
    {X : ℕ → Ω → 𝒳} {A : Ω → 𝒳} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcard : 2 ≤ Fintype.card 𝒳)
    (hX : ∀ n : ℕ, AEMeasurable (X n) P) (hA : AEMeasurable A P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop (𝓝 (A ω))) :
    Tendsto (fun n : ℕ ↦ condEntropyRVReal (X n) A P) atTop (𝓝 0) := by
  have hprob : Tendsto (fun n : ℕ ↦ P.real {ω | X n ω ≠ A ω}) atTop (𝓝 0) := by
    have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, X n ω = A ω :=
      hae.mono fun ω hω ↦ hω ((isOpen_discrete {A ω}).mem_nhds rfl)
    let B : ℕ → Set Ω := fun n ↦ ⋂ k ≥ n, {ω | X k ω = A ω}
    have hB_mono : Monotone B := fun m n hmn ↦
      Set.iInter₂_mono' fun k hk ↦ ⟨k, le_trans hmn hk, Set.Subset.rfl⟩
    have hmeas_eq : ∀ k : ℕ, NullMeasurableSet {ω | X k ω = A ω} P := fun k ↦ by
      have heq : {ω | X k ω = A ω} = (fun ω ↦ (X k ω, A ω)) ⁻¹' {z : 𝒳 × 𝒳 | z.1 = z.2} := rfl
      rw [heq]
      exact ((hX k).prodMk hA).nullMeasurable
        (MeasurableSet.of_discrete (s := {z : 𝒳 × 𝒳 | z.1 = z.2}))
    have hB_meas : ∀ n : ℕ, NullMeasurableSet (B n) P := fun n ↦
      NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun _ ↦ hmeas_eq k
    have hB_union : P (⋃ n : ℕ, B n) = P Set.univ := by
      refine measure_congr (Filter.eventuallyEqSet_univ.mpr ?_)
      refine hae_ev.mono fun ω hω ↦ ?_
      rw [Filter.eventually_atTop] at hω
      obtain ⟨N, hN⟩ := hω
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun k hk ↦ hN k hk⟩
    have hB_lim : Tendsto (fun n : ℕ ↦ P (B n)) atTop (𝓝 (P Set.univ)) := by
      rw [← hB_union]
      exact tendsto_measure_iUnion_atTop hB_mono
    have hBc_lim : Tendsto (fun n : ℕ ↦ P (B n)ᶜ) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hlt : 1 - ε < P Set.univ := by
        rw [measure_univ]
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
      filter_upwards [hB_lim.eventually (lt_mem_nhds hlt)] with n hn
      rw [measure_compl₀ (hB_meas n) (measure_ne_top P _), measure_univ]
      refine tsub_le_iff_right.mpr ?_
      calc
        (1 : ℝ≥0∞) ≤ (1 - ε) + ε := le_tsub_add
        _ ≤ P (B n) + ε := add_le_add_left hn.le ε
        _ = ε + P (B n) := add_comm _ _
    have hlim_enn : Tendsto (fun n : ℕ ↦ P {ω | X n ω ≠ A ω}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBc_lim
        (fun _ ↦ bot_le) (fun n ↦ measure_mono fun ω hω hmem ↦ ?_)
      exact hω (Set.mem_iInter₂.mp hmem n le_rfl)
    have htoReal : Tendsto (fun n : ℕ ↦ (P {ω | X n ω ≠ A ω}).toReal) atTop
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
    simpa [Measure.real] using htoReal
  exact (entropy_collapse_asymptotic hcard hX hA hprob).1

/-- **Degenerate anchor corollary (Theorem 2)**: when the anchor `A` is almost surely
constant at `a : 𝒳` (`A =ᵐ[P] fun _ ↦ a`), `H(X t | A) = H(X t)`, so `H(X t) → 0` as
`P(X t ≠ A) → 0`. -/
theorem shannonEntropyRVReal_tendsto_zero_of_ae_const {ι : Type*} {l : Filter ι}
    {X : ι → Ω → 𝒳} {A : Ω → 𝒳} {P : Measure Ω} [IsProbabilityMeasure P]
    (hcard : 2 ≤ Fintype.card 𝒳)
    (hX : ∀ t : ι, AEMeasurable (X t) P) (a : 𝒳) (hA_const : A =ᵐ[P] fun _ ↦ a)
    (hconv : Tendsto (fun t : ι ↦ P.real {ω | X t ω ≠ A ω}) l (𝓝 0)) :
    Tendsto (fun t : ι ↦ shannonEntropyRVReal (X t) P) l (𝓝 0) := by
  have hA_meas : AEMeasurable A P := aemeasurable_const.congr hA_const.symm
  have hcond := (entropy_collapse_asymptotic hcard hX hA_meas hconv).1
  refine hcond.congr fun t ↦ ?_
  have hmap : P.map (fun ω ↦ (X t ω, A ω)) = P.map (fun ω ↦ (X t ω, a)) :=
    Measure.map_congr (hA_const.mono fun ω hω ↦ by simp [hω])
  rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def, condEntropyRVReal_const_right a (hX t)]

end DiscreteEntropyCollapse

/-! ### 2. Gaussian Differential Entropy Collapse and Irreversible Fiber Compression -/

section ContinuousAndFiberCollapse

/-- **Gaussian differential entropy formula (Theorem 2 proof)**: for variance `v > 0`,
`diffEntropy (gaussianReal a v) = 2⁻¹ * log(2 * π * e * v)`. -/
theorem gaussian_diffEntropy_formula (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    diffEntropy (gaussianReal a v) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal) :=
  diffEntropy_gaussianReal a hv

/-- **Gaussian differential entropy collapse to `-∞` (`⊥`)**: as variance `σ²(t) → 0⁺`, the
differential entropy of `𝒩(a, σ²(t))` diverges to `⊥` (`-∞`). -/
theorem gaussian_diffEntropy_tendsto_bot (a : ℝ) {v : ℕ → ℝ≥0}
    (hv_pos : ∀ t : ℕ, v t ≠ 0) (hv_zero : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ diffEntropy (gaussianReal a (v t))) atTop (𝓝 ⊥) := by
  have hcoe : Tendsto (fun t : ℕ ↦ ((v t : ℝ))) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hv_zero
  have hpos_real : ∀ t : ℕ, 0 < (2 * Real.pi * Real.exp 1 * (v t : ℝ)) := fun t ↦ by
    have hvt : (0 : ℝ) < v t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_pos t))
    positivity
  have hprod_zero : Tendsto (fun t : ℕ ↦ 2 * Real.pi * Real.exp 1 * (v t : ℝ)) atTop (𝓝 0) := by
    simpa using hcoe.const_mul (2 * Real.pi * Real.exp 1)
  have hnhds_gt : Tendsto (fun t : ℕ ↦ 2 * Real.pi * Real.exp 1 * (v t : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod_zero
      (Eventually.of_forall fun t ↦ hpos_real t)
  have hlog_bot : Tendsto
      (fun t : ℕ ↦ (2⁻¹ : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (v t : ℝ))) atTop atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hnhds_gt).const_mul_atBot (by norm_num)
  have hereal_bot : Tendsto
      (fun t : ℕ ↦ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v t : ℝ)) : ℝ) : EReal))
      atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp hlog_bot
  exact hereal_bot.congr fun t ↦ (gaussian_diffEntropy_formula a (hv_pos t)).symm

/-- **Total fiber collapse of idealized consensus (Theorem 2 discussion)**: under
`idealContractualMap x a = a`, every scalar token in `𝒳` maps to `a`, so the preimage fiber over
`a` has full cardinality `Nat.card 𝒳`. -/
theorem card_fiber_idealContractualMap {𝒳 : Type*} (a : 𝒳) :
    Nat.card {x : 𝒳 // idealContractualMap x a = a} = Nat.card 𝒳 := by
  have hequiv : {x : 𝒳 // idealContractualMap x a = a} ≃ 𝒳 :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr hequiv

end ContinuousAndFiberCollapse

end Papers.arxiv_2602_18450

end
