module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2610_31361.DoobJumpBridge
public import Papers.arxiv_2610_31361.PerStateAction
public import Papers.arxiv_2610_31361.VertexGauge

import Mathlib.Data.Fintype.BigOperators

/-!
# Conditioning, Algebra on Vertex Potentials, Guidance Bias, and Particle Consistency

This module formalizes under standard Lean axioms the exact Gibbs–Doob relative-entropy
splitting, arbitrary-start-time Doob `h`-transform tilting, Section 6 conditioning algebra on
vertex potentials, closed-form tempered level-set marginals, myopic classifier-guidance bias versus
Sequential Monte Carlo (SMC) particle consistency, pH-7 peptide net-charge objectives, and the
cross-module masked peptide bridge synthesis from `arXiv:2610.31361`.

## Main declarations

- `klDiv_doobPathLaw_ne_top_iff`, `toReal_klDiv_vs_doobPathLaw`,
  `ereal_klDiv_vs_doobPathLaw`, `ereal_gibbs_doob_variational_min_iff`,
  `jumpPathLawFrom_doobRates_eq_tilted`: finiteness equivalence, finite and unconditional
  extended-real variational identities $\mathrm{KL}(Q \parallel \mathbb{P}^h) =
  \mathrm{KL}(Q \parallel \mathbb{P}^0) - \mathbb{E}_Q[\varphi(X_T)] + \log h(x_0, 0) \ge 0$, and
  arbitrary-start-time exponential tilting of `jumpPathLawFrom` under `doobRates`.
- `terminalLaw`, `temperedTarget`, `temperedPartition`, `temperedMass`, `tiltPotential`,
  `potentialComposeGap`, `terminalLaw_doobPathLaw_eq_temperedTarget`,
  `doobHarmonic_zero_eq_tempered_partition`, `doobRates_controlledRates_discreteGrad_eq`,
  `add_mem_vertexControlClass`, `doobHarmonic_doobRates_eq_div`, `doobRates_compose_eq`,
  `doobPathLaw_compose_eq`, `doobPotential_add_eq_add_gap`, `potentialComposeGap_terminal`,
  `exists_twoState_potentialComposeGap_ne_zero`: tempered target laws, additive discrete-gradient
  control under conditioning, composition of two tilts, explicit potential composition gap
  $v^{\Phi_1 + \Phi_2} = v^{\Phi_1} + v^{\Phi_2} + G$ vanishing at $t = T$, and a genuine 2-state
  jump chain where $G(x, 0) \ne 0$.
- `integrable_exp_comp_finiteRange`, `integral_exp_comp_eq_sum_levelSet`,
  `temperedTarget_levelSet_eq`, `map_temperedTarget_comp`: closed-form level-set marginal
  $\mu_1^\beta(c = v) = \mu_1(c = v) e^{\beta \psi(v)} / Z_\beta$ on an arbitrary measurable space
  with no product, fixed-length, or additivity assumptions.
- `rewardIncrement`, `myopicGuidedControl`, `myopicTokenKernel`,
  `myopicTokenKernel_softmaxKernel`, `myopicTokenKernel_eq_oneStep_tempered`,
  `twoStepBaseDist`, `twoStepMyopicDist`, `exists_peptide_myopicSampler_biased`: myopic guided
  control, one-step tilt exactness, and strict terminal total-variation bias on length-2 peptide
  sequences over the 20 canonical amino acids.
- `smcIncrementalWeight`, `smcTrajectoryWeight`, `smcTrajectoryWeight_eq_exp_sub`,
  `smcNormalizedWeight`, `smcNormalizedWeight_eq_terminal_boltzmann`, `smcWeightedEstimator`,
  `tendsto_smcWeightedEstimator_ae`: telescoping incremental particle weights, initial-state
  cancellation, and strong-law almost-sure consistency as $K \to \infty$.
- `aaLys`, `aaArg`, `aaAsp`, `aaGlu`, `aaHis`, `residueCharge`, `peptideNetCharge`,
  `chargeWindowObjective`, `gdsbm_peptide_bridge_synthesis`: pH-7 peptide net-charge statistic and
  joint non-vacuity synthesis on `PeptideSeq AminoAcid 2` (441 states).

## Source correspondence

Source file: `arxivmain.tex` (`arXiv:2610.31361v1`):

- Fact `\label{fact:gibbs}`, equation `\label{eq:gibbs}`, and Appendix `\label{app:gibbs}`:
  `klDiv_doobPathLaw_ne_top_iff`, `toReal_klDiv_vs_doobPathLaw`,
  `ereal_klDiv_vs_doobPathLaw`, `ereal_gibbs_doob_variational_min_iff`,
  `jumpPathLawFrom_doobRates_eq_tilted`.
- Section `\label{sec:conditioning}`, Theorem `\label{thm:cond}`(a), equations
  `\label{eq:tempered}`, Remark
  `\label{rem:cond-scope}`, and Appendix `\label{app:cond}`: `terminalLaw`, `temperedTarget`,
  `temperedPartition`, `temperedMass`, `temperedTarget_real_singleton`, `tiltPotential`,
  `potentialComposeGap`, `terminalLaw_doobPathLaw_eq_temperedTarget`,
  `doobHarmonic_zero_eq_tempered_partition`, `doobRates_controlledRates_discreteGrad_eq`,
  `add_mem_vertexControlClass`, `doobHarmonic_doobRates_eq_div`, `doobRates_compose_eq`,
  `doobPathLaw_compose_eq`, `doobPotential_add_eq_add_gap`, `potentialComposeGap_terminal`,
  `exists_twoState_potentialComposeGap_ne_zero`.
- Theorem `\label{thm:cond}`(b), equation `\label{eq:exact-marginal}`, Remark
  `\label{rem:protocol}`, and Appendix `\label{app:cond}`: `integrable_exp_comp_finiteRange`,
  `integral_exp_comp_eq_sum_levelSet`, `temperedTarget_levelSet_eq`, `map_temperedTarget_comp`.
- Theorem `\label{thm:cond}`(c), equations `\label{eq:myopic-kernel}`,
  Remark `\label{rem:cond-scope}`, and Appendix `\label{app:cond}`: `rewardIncrement`,
  `myopicGuidedControl`, `myopicTokenKernel`, `myopicTokenKernel_softmaxKernel`,
  `myopicTokenKernel_eq_oneStep_tempered`, `twoStepBaseDist`, `twoStepMyopicDist`,
  `exists_peptide_myopicSampler_biased`, `smcIncrementalWeight`, `smcTrajectoryWeight`,
  `smcTrajectoryWeight_eq_exp_sub`, `smcNormalizedWeight`,
  `smcNormalizedWeight_eq_terminal_boltzmann`, `smcWeightedEstimator`,
  `tendsto_smcWeightedEstimator_ae`.
- Equation `\label{eq:charge}` and cross-module synthesis: `aaLys`, `aaArg`, `aaAsp`, `aaGlu`,
  `aaHis`, `residueCharge`, `peptideNetCharge`, `chargeWindowObjective`,
  `gdsbm_peptide_bridge_synthesis`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real InformationTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology Function

namespace Papers.arxiv_2610_31361

/-! ### 1. Exact Variational KL Identity and Arbitrary-Start-Time Doob Tilting -/

private theorem integrable_terminal_fun {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (g : X → ℝ) (T : ℝ)
    (Q : Measure (JumpPath X)) [IsFiniteMeasure Q] :
    Integrable (fun γ : JumpPath X ↦ g (pathStateAt γ T)) Q := by
  cases nonempty_fintype X
  let B := ∑ y : X, |g y|
  have hm : Measurable (fun γ : JumpPath X ↦ g (pathStateAt γ T)) :=
    (measurable_of_countable g).comp (measurable_pathStateAt T)
  refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun γ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ (pathStateAt γ T))

private theorem llr_doobPathLaw_ae {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) :
    llr (doobPathLaw R0 φ x₀ T) (jumpPathLaw R0 x₀ T) =ᵐ[jumpPathLaw R0 x₀ T]
      fun γ ↦ φ (pathStateAt γ T) - Real.log (doobHarmonic R0 φ T x₀ 0) := by
  let P0 := jumpPathLaw R0 x₀ T
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hf_exp : Integrable (fun γ : JumpPath X ↦ Real.exp (φ (pathStateAt γ T))) P0 :=
    integrable_terminal_fun (fun y ↦ Real.exp (φ y)) T P0
  have hlog := log_rnDeriv_tilted_left_self (μ := P0) hf_exp
  rw [← doobPathLaw_eq_tilted hR0 φ x₀,
    ← doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩] at hlog
  exact hlog

/-- Finiteness equivalence for relative entropy against Doob's `h`-transformed path law:
for every probability measure `Q` on `JumpPath X`, `klDiv Q (doobPathLaw R0 φ x₀ T)` is finite
if and only if `klDiv Q (jumpPathLaw R0 x₀ T)` is finite. -/
theorem klDiv_doobPathLaw_ne_top_iff {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q] :
    klDiv Q (doobPathLaw R0 φ x₀ T) ≠ ⊤ ↔ klDiv Q (jumpPathLaw R0 x₀ T) ≠ ⊤ := by
  let P0 := jumpPathLaw R0 x₀ T; let Ph := doobPathLaw R0 φ x₀ T
  have hu := isBoundedControl_doobControl hR0 φ
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  have hac_h0 : Ph ≪ P0 := absolutelyContinuous_jumpPathLaw_controlledRates hR0 hu x₀
  have hac_0h : P0 ≪ Ph := absolutelyContinuous_jumpPathLaw_controlledRates_symm hR0 hu x₀
  have hint_diff (hQ0 : Q ≪ P0) : Integrable (llr Ph P0) Q :=
    (integrable_congr (hQ0.ae_le (llr_doobPathLaw_ae hR0 φ x₀))).mpr
      ((integrable_terminal_fun φ T Q).sub (integrable_const _))
  rw [klDiv_ne_top_iff, klDiv_ne_top_iff]
  refine ⟨fun ⟨hQh, hint_h⟩ ↦ ?_, fun ⟨hQ0, hint_0⟩ ↦ ?_⟩
  · have hQ0 : Q ≪ P0 := hQh.trans hac_h0
    exact ⟨hQ0, (integrable_congr (TauCeti.llr_add_llr hQh hQ0)).mp (hint_h.add (hint_diff hQ0))⟩
  · have hQh : Q ≪ Ph := hQ0.trans hac_0h
    have hsub : llr Q Ph =ᵐ[Q] llr Q P0 - llr Ph P0 := by
      filter_upwards [TauCeti.llr_add_llr hQh hQ0] with γ hγ
      simp only [Pi.add_apply, Pi.sub_apply] at hγ ⊢; linarith
    exact ⟨hQh, (integrable_congr hsub).mpr (hint_0.sub (hint_diff hQ0))⟩

/-- Exact Gibbs–Doob relative-entropy identity and nonnegativity: for any probability measure `Q`
with `klDiv Q (jumpPathLaw R0 x₀ T) ≠ ⊤`,
`KL(Q ‖ ℙ^h) = KL(Q ‖ ℙ^0) - 𝔼_Q[φ(X_T)] + log h(x₀, 0) ≥ 0`. -/
theorem toReal_klDiv_vs_doobPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q]
    (hQ : klDiv Q (jumpPathLaw R0 x₀ T) ≠ ⊤) :
    (klDiv Q (doobPathLaw R0 φ x₀ T)).toReal =
      (klDiv Q (jumpPathLaw R0 x₀ T)).toReal -
        (∫ γ, φ (pathStateAt γ T) ∂Q) + Real.log (doobHarmonic R0 φ T x₀ 0) ∧
      0 ≤ (klDiv Q (doobPathLaw R0 φ x₀ T)).toReal := by
  have hu := isBoundedControl_doobControl hR0 φ
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  have ⟨hQ0, hint_0⟩ := klDiv_ne_top_iff.mp hQ
  have ⟨hQh, _⟩ := klDiv_ne_top_iff.mp ((klDiv_doobPathLaw_ne_top_iff hR0 φ x₀ Q).mpr hQ)
  have hllr_eq : llr Q (doobPathLaw R0 φ x₀ T) =ᵐ[Q]
      fun γ ↦ (llr Q (jumpPathLaw R0 x₀ T) γ - φ (pathStateAt γ T)) +
        Real.log (doobHarmonic R0 φ T x₀ 0) := by
    filter_upwards [TauCeti.llr_add_llr hQh hQ0, hQ0.ae_le (llr_doobPathLaw_ae hR0 φ x₀)]
      with γ h1 h2
    simp only [Pi.add_apply] at h1; linarith
  have hφ_int : Integrable (fun γ : JumpPath X ↦ φ (pathStateAt γ T)) Q :=
    integrable_terminal_fun φ T Q
  have hdiff_int : Integrable
      (fun γ : JumpPath X ↦ llr Q (jumpPathLaw R0 x₀ T) γ - φ (pathStateAt γ T)) Q :=
    hint_0.sub hφ_int
  refine ⟨?_, ENNReal.toReal_nonneg⟩
  rw [toReal_klDiv_of_measure_eq hQh (by simp), toReal_klDiv_of_measure_eq hQ0 (by simp),
    integral_congr_ae hllr_eq, integral_add hdiff_int (integrable_const _),
    integral_sub hint_0 hφ_int, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Unconditional extended-real Gibbs–Doob relative-entropy identity: for any probability measure
`Q` on `JumpPath X`,
`(klDiv Q ℙ^h : EReal) = (klDiv Q ℙ_0 : EReal) - 𝔼_Q[φ(X_T)] + log h(x₀, 0)`. -/
theorem ereal_klDiv_vs_doobPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q] :
    (klDiv Q (doobPathLaw R0 φ x₀ T) : EReal) =
      (klDiv Q (jumpPathLaw R0 x₀ T) : EReal) -
        ((∫ γ, φ (pathStateAt γ T) ∂Q : ℝ) : EReal) +
          ((Real.log (doobHarmonic R0 φ T x₀ 0) : ℝ) : EReal) := by
  by_cases hQ : klDiv Q (jumpPathLaw R0 x₀ T) = ⊤
  · have hQh : klDiv Q (doobPathLaw R0 φ x₀ T) = ⊤ :=
      not_not.mp (mt (klDiv_doobPathLaw_ne_top_iff hR0 φ x₀ Q).mp (not_not.mpr hQ))
    rw [hQ, hQh, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_coe]
  · have hQh : klDiv Q (doobPathLaw R0 φ x₀ T) ≠ ⊤ :=
      (klDiv_doobPathLaw_ne_top_iff hR0 φ x₀ Q).mpr hQ
    rw [← EReal.coe_ennreal_toReal hQh, ← EReal.coe_ennreal_toReal hQ,
      (toReal_klDiv_vs_doobPathLaw hR0 φ x₀ Q hQ).1, ← EReal.coe_sub, ← EReal.coe_add]

/-- Unconditional extended-real Gibbs–Doob variational principle: over all probability measures
`Q` on `JumpPath X` (including singular measures with `klDiv Q ℙ_0 = ⊤`), the variational free
energy `(klDiv Q ℙ_0 : EReal) - 𝔼_Q[φ(X_T)]` is bounded below by `-log h(x₀, 0)` and attains
equality if and only if `Q = doobPathLaw R0 φ x₀ T`. -/
theorem ereal_gibbs_doob_variational_min_iff {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (φ : X → ℝ) (x₀ : X)
    (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q] :
    (klDiv Q (jumpPathLaw R0 x₀ T) : EReal) -
        ((∫ γ, φ (pathStateAt γ T) ∂Q : ℝ) : EReal) ≥
      ((- Real.log (doobHarmonic R0 φ T x₀ 0) : ℝ) : EReal) ∧
    (((klDiv Q (jumpPathLaw R0 x₀ T) : EReal) -
        ((∫ γ, φ (pathStateAt γ T) ∂Q : ℝ) : EReal) =
      ((- Real.log (doobHarmonic R0 φ T x₀ 0) : ℝ) : EReal)) ↔
      Q = doobPathLaw R0 φ x₀ T) := by
  by_cases hQ : klDiv Q (jumpPathLaw R0 x₀ T) = ⊤
  · rw [hQ, EReal.coe_ennreal_top, EReal.top_sub_coe]
    refine ⟨le_top, ⟨fun htop ↦ absurd htop.symm (EReal.coe_ne_top _), fun hQP ↦ ?_⟩⟩
    have hu := isBoundedControl_doobControl hR0 φ
    have hfin : klDiv (doobPathLaw R0 φ x₀ T) (jumpPathLaw R0 x₀ T) ≠ ⊤ := by
      rw [klDiv_jumpPathLaw_controlledRates hR0 hu x₀]
      exact ENNReal.ofReal_ne_top
    exact absurd (hQP ▸ hQ) hfin
  · obtain ⟨hge, hiff⟩ := gibbs_doob_variational_min_iff hR0 φ x₀ Q hQ
    rw [← EReal.coe_ennreal_toReal hQ, ← EReal.coe_sub]
    exact ⟨EReal.coe_le_coe_iff.mpr hge, EReal.coe_eq_coe_iff.trans hiff⟩

private theorem sum_jump_add_interJump_sub {X : Type*} (v : ℝ → X → ℝ) (t₀ T : ℝ)
    {n : ℕ} (τ : Fin n → ℝ) (xs : Fin (n + 1) → X) :
    (∑ k : Fin n, (v (τ k) (xs k.succ) - v (τ k) (xs k.castSucc))) +
      ∑ j : Fin (n + 1),
        (v (jumpEndpoint t₀ T τ j.succ) (xs j) - v (jumpEndpoint t₀ T τ j.castSucc) (xs j)) =
      v T (xs (Fin.last n)) - v t₀ (xs 0) := by
  cases n with
  | zero =>
    have hj1 : jumpEndpoint t₀ T τ (1 : Fin 2) = T := jumpEndpoint_last t₀ T τ
    simp [jumpEndpoint_zero t₀ T τ, hj1]
  | succ m =>
    rw [Fin.sum_univ_castSucc (n := m + 1)]
    have hlast_s : jumpEndpoint t₀ T τ (Fin.last (m + 1)).succ = T := by simp
    have hlast_c : jumpEndpoint t₀ T τ (Fin.last (m + 1)).castSucc = τ (Fin.last m) := by
      rw [← jumpEndpoint_castSucc_succ t₀ T τ (Fin.last m)]; rfl
    rw [hlast_s, hlast_c]
    have hpair :
        (∑ k : Fin (m + 1), (v (τ k) (xs k.succ) - v (τ k) (xs k.castSucc))) +
          ∑ k : Fin (m + 1),
            (v (jumpEndpoint t₀ T τ k.castSucc.succ) (xs k.castSucc) -
              v (jumpEndpoint t₀ T τ k.castSucc.castSucc) (xs k.castSucc)) =
          ∑ k : Fin (m + 1),
            (v (jumpEndpoint t₀ T τ k.succ.castSucc) (xs k.succ) -
              v (jumpEndpoint t₀ T τ k.castSucc.castSucc) (xs k.castSucc)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsc : (jumpEndpoint t₀ T τ k.succ.castSucc : ℝ) =
          jumpEndpoint t₀ T τ k.castSucc.succ := rfl
      rw [hsc, jumpEndpoint_castSucc_succ]; ring
    have htele := sum_fin_sub (fun k : Fin (m + 2) ↦ v (jumpEndpoint t₀ T τ k.castSucc) (xs k))
    have h0 : jumpEndpoint t₀ T τ (0 : Fin (m + 2)).castSucc = t₀ := by simp
    rw [h0, hlast_c] at htele; linarith

private theorem pathLikelihoodFrom_doobRates_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (φ : X → ℝ) {x : X} {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimesOn n t T)
    {xs : Fin (n + 1) → X} (hxs : xs ∈ validJumpStatesFinset x n) :
    pathLikelihoodFrom (doobRates R0 φ T) t T ⟨n, (τ, xs)⟩ =
      pathLikelihoodFrom R0 t T ⟨n, (τ, xs)⟩ *
        (Real.exp (φ (pathStateAt ⟨n, (τ, xs)⟩ T)) / doobHarmonic R0 φ T x t) := by
  let u := doobControl R0 φ T; let v := doobPotential R0 φ T
  have hu := isBoundedControl_doobControl hR0 φ
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have hmono := monotone_jumpEndpoint ht.2 hτ
  have hend (j : Fin (n + 2)) : jumpEndpoint t T τ j ∈ Set.Icc 0 T :=
    ⟨ht.1.trans (by simpa using hmono (Fin.zero_le j)), by simpa using hmono (Fin.le_last j)⟩
  have hprod : (∏ k : Fin n, controlledRates R0 u (τ k) (xs k.castSucc) (xs k.succ)) =
      (∏ k : Fin n, R0 (τ k) (xs k.castSucc) (xs k.succ)) *
        Real.exp (∑ k : Fin n, u (τ k) (xs k.castSucc) (xs k.succ)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp [controlledRates_def, (mem_validJumpStatesFinset.1 hxs).2 k]
  have hint_diff :
      (∫ s in t..T, totalOutRate (controlledRates R0 u) s (pathStateAt ⟨n, (τ, xs)⟩ s)) -
        (∫ s in t..T, totalOutRate R0 s (pathStateAt ⟨n, (τ, xs)⟩ s)) =
        - ∑ j : Fin (n + 1),
            (v (jumpEndpoint t T τ j.succ) (xs j) - v (jumpEndpoint t T τ j.castSucc) (xs j)) := by
    rw [integral_pathStateAt_eq_sum xs ht.2 hτ
        (fun z ↦ intervalIntegrable_totalOutRate hRu ht ⟨hR0.nonneg_horizon, le_rfl⟩ z),
      integral_pathStateAt_eq_sum xs ht.2 hτ
        (fun z ↦ intervalIntegrable_totalOutRate hR0 ht ⟨hR0.nonneg_horizon, le_rfl⟩ z),
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha := hend j.castSucc; have hb := hend j.succ
    rw [← intervalIntegral.integral_sub (intervalIntegrable_totalOutRate hRu ha hb (xs j))
      (intervalIntegrable_totalOutRate hR0 ha hb (xs j))]
    have hcongr :
        (∫ s in jumpEndpoint t T τ j.castSucc..jumpEndpoint t T τ j.succ,
            totalOutRate (controlledRates R0 u) s (xs j) - totalOutRate R0 s (xs j)) =
          ∫ s in jumpEndpoint t T τ j.castSucc..jumpEndpoint t T τ j.succ,
            ∑ y : X, R0 s (xs j) y * (Real.exp (u s (xs j) y) - 1) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hsIcc : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hs)
      simp only [totalOutRate_def, ← Finset.sum_sub_distrib,
        controlledRates_eq_mul_exp hR0 u hsIcc]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr]; have hpot := doobPotential_sub_eq_integral hR0 φ (xs j) ha hb
    dsimp only [u, v]; linarith
  have hexp_eq :
      Real.exp ((∑ k : Fin n, u (τ k) (xs k.castSucc) (xs k.succ)) +
        ∑ j : Fin (n + 1),
          (v (jumpEndpoint t T τ j.succ) (xs j) - v (jumpEndpoint t T τ j.castSucc) (xs j))) =
        Real.exp (φ (pathStateAt ⟨n, (τ, xs)⟩ T)) / doobHarmonic R0 φ T x t := by
    have htele := sum_jump_add_interJump_sub v t T τ xs
    dsimp only [u]; simp only [doobControl_def]
    rw [htele, pathStateAt_end xs hτ, (mem_validJumpStatesFinset.1 hxs).1]
    dsimp only [v]
    rw [doobPotential_terminal hR0 φ (xs (Fin.last n)), doobPotential_def, Real.exp_sub,
      Real.exp_log (doobHarmonic_pos hR0 φ x t)]
  change pathLikelihoodFrom (controlledRates R0 u) t T ⟨n, (τ, xs)⟩ = _
  rw [pathLikelihoodFrom_def, pathLikelihoodFrom_def, hprod, mul_assoc, mul_assoc]; congr 1
  rw [← hexp_eq, ← Real.exp_add (- ∫ s in t..T, totalOutRate R0 s (pathStateAt ⟨n, (τ, xs)⟩ s)),
    ← Real.exp_add]; congr 1; linarith

/-- Arbitrary-start-time Doob `h`-transform tilt identity: for every `t ∈ [0, T]` and `x ∈ X`,
the path law from `(x, t)` under `doobRates R0 φ T` equals the terminal exponential tilt of
`jumpPathLawFrom R0 x t T` by `φ(X_T)`. -/
theorem jumpPathLawFrom_doobRates_eq_tilted {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    jumpPathLawFrom (doobRates R0 φ T) x t T =
      (jumpPathLawFrom R0 x t T).tilted (fun γ ↦ φ (pathStateAt γ T)) := by
  have hm0 := (measurable_pathLikelihoodFrom hR0.measurable_rate t T).ennreal_ofReal
  have hmF : Measurable (fun γ : JumpPath X ↦
      ENNReal.ofReal (Real.exp (φ (pathStateAt γ T)) / doobHarmonic R0 φ T x t)) :=
    ((((measurable_of_countable φ).comp (measurable_pathStateAt T)).exp).div_const _).ennreal_ofReal
  rw [Measure.tilted, ← doobHarmonic_def R0 φ T x ht, jumpPathLawFrom_def, jumpPathLawFrom_def,
    ← withDensity_mul₀ hm0.aemeasurable hmF.aemeasurable]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_mem_valid_of_jumpBaseMeasureFrom x t T] with ⟨n, (τ, xs)⟩ ⟨hτ, hxs⟩
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (pathLikelihoodFrom_nonneg hR0 ht hτ xs),
    pathLikelihoodFrom_doobRates_eq hR0 φ ht hτ hxs]

/-! ### 2. Conditioning Algebra on Potentials and Composition Gap -/

/-- Terminal marginal law `μ₁ = (X_T)_# P` of a jump-process path measure `P` at horizon `T`. -/
def terminalLaw {X : Type*} [MeasurableSpace X] (P : Measure (JumpPath X)) (T : ℝ) : Measure X :=
  P.map (fun γ ↦ pathStateAt γ T)

theorem terminalLaw_def {X : Type*} [MeasurableSpace X] (P : Measure (JumpPath X)) (T : ℝ) :
    terminalLaw P T = P.map (fun γ ↦ pathStateAt γ T) := by rfl

instance instIsProbabilityMeasureTerminalLaw {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (P : Measure (JumpPath X)) [IsProbabilityMeasure P] (T : ℝ) :
    IsProbabilityMeasure (terminalLaw P T) := by
  refine ⟨?_⟩
  rw [terminalLaw_def, Measure.map_apply (measurable_pathStateAt T) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Tempered target measure `μ₁^β` tilted exponentially by `β Φ` on a measurable space `X`. -/
def temperedTarget {X : Type*} [MeasurableSpace X] (μ₁ : Measure X) (β : ℝ) (Φ : X → ℝ) :
    Measure X := μ₁.tilted (fun x ↦ β * Φ x)
theorem temperedTarget_def {X : Type*} [MeasurableSpace X] (μ₁ : Measure X) (β : ℝ) (Φ : X → ℝ) :
    temperedTarget μ₁ β Φ = μ₁.tilted (fun x ↦ β * Φ x) := by rfl

/-- Finite-space tempered partition function `Z_β = ∑ x, p(x) exp(β Φ(x))`. -/
def temperedPartition {X : Type*} [Fintype X] (p : X → ℝ) (β : ℝ) (Φ : X → ℝ) : ℝ :=
  ∑ x : X, p x * Real.exp (β * Φ x)
theorem temperedPartition_def {X : Type*} [Fintype X] (p : X → ℝ) (β : ℝ) (Φ : X → ℝ) :
    temperedPartition p β Φ = ∑ x : X, p x * Real.exp (β * Φ x) := by rfl

/-- Finite-space tempered probability mass vector `p^β(x) = p(x) exp(β Φ(x)) / Z_β`. -/
def temperedMass {X : Type*} [Fintype X] (p : X → ℝ) (β : ℝ) (Φ : X → ℝ) (x : X) : ℝ :=
  p x * Real.exp (β * Φ x) / temperedPartition p β Φ
theorem temperedMass_def {X : Type*} [Fintype X] (p : X → ℝ) (β : ℝ) (Φ : X → ℝ) (x : X) :
    temperedMass p β Φ x = p x * Real.exp (β * Φ x) / temperedPartition p β Φ := by rfl

theorem temperedPartition_pos {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    (β : ℝ) (Φ : X → ℝ) : 0 < temperedPartition p β Φ := by
  have hex : ∃ x : X, 0 < p x := by
    by_contra! hle
    have h0 : ∑ x : X, p x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hp.1 x)
    linarith [hp.2]
  obtain ⟨x₀, hx₀⟩ := hex; rw [temperedPartition_def]
  exact lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos (β * Φ x₀)))
    (Finset.single_le_sum (f := fun x ↦ p x * Real.exp (β * Φ x))
      (fun x _ ↦ mul_nonneg (hp.1 x) (Real.exp_nonneg _)) (Finset.mem_univ x₀))

theorem isProbDist_temperedMass {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    (β : ℝ) (Φ : X → ℝ) : IsProbDist (temperedMass p β Φ) := by
  have hZ := temperedPartition_pos hp β Φ
  refine ⟨fun x ↦ div_nonneg (mul_nonneg (hp.1 x) (Real.exp_nonneg _)) hZ.le, ?_⟩
  simp only [temperedMass_def, ← Finset.sum_div]; exact div_self hZ.ne'

/-- Bridge from `temperedTarget` on a finite discrete probability space to `temperedMass`. -/
theorem temperedTarget_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (β : ℝ) (Φ : X → ℝ) (x : X) :
    (temperedTarget μ₁ β Φ).real {x} = temperedMass (fun y ↦ μ₁.real {y}) β Φ x := by
  have hint : Integrable (fun y : X ↦ Real.exp (β * Φ y)) μ₁ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (∑ z : X, Real.exp (β * Φ z)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Finset.single_le_sum (f := fun z ↦ Real.exp (β * Φ z))
          (fun z _ ↦ Real.exp_nonneg (β * Φ z)) (Finset.mem_univ y))
  have hZ : (∫ y, Real.exp (β * Φ y) ∂μ₁) = temperedPartition (fun y ↦ μ₁.real {y}) β Φ := by
    rw [integral_fintype hint, temperedPartition_def]; simp only [smul_eq_mul]
  have hZ_pos : 0 < ∫ y, Real.exp (β * Φ y) ∂μ₁ := integral_exp_pos hint
  have hnn : 0 ≤ ∫ a in ({x} : Set X), Real.exp (β * Φ a) / (∫ y, Real.exp (β * Φ y) ∂μ₁) ∂μ₁ :=
    setIntegral_nonneg (measurableSet_singleton x) fun _ _ ↦
      div_nonneg (Real.exp_nonneg _) hZ_pos.le
  rw [temperedTarget_def, Measure.real,
    tilted_apply_eq_ofReal_integral' _ (measurableSet_singleton x), ENNReal.toReal_ofReal hnn,
    integral_singleton, smul_eq_mul, hZ, temperedMass_def, mul_div_assoc]

/-- Continuation tilt potential `v^{β Φ}_t(x) = log 𝔼_{ℙ^*_{x, t}}[exp(β Φ(X_T))]`. -/
def tiltPotential {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R_star : ℝ → X → X → ℝ) (β : ℝ) (Φ : X → ℝ) (T t : ℝ) (x : X) : ℝ :=
  doobPotential R_star (fun z ↦ β * Φ z) T t x
theorem tiltPotential_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R_star : ℝ → X → X → ℝ) (β : ℝ) (Φ : X → ℝ) (T t : ℝ) (x : X) :
    tiltPotential R_star β Φ T t x = doobPotential R_star (fun z ↦ β * Φ z) T t x := by rfl

/-- Potential composition gap `G(x, t)` separating `v^{Φ₁ + Φ₂}` from `v^{Φ₁} + v^{Φ₂}`:
`log 𝔼_{ℙ^{Φ₁}_{x, t}}[exp(Φ₂(X_T))] - log 𝔼_{ℙ^*_{x, t}}[exp(Φ₂(X_T))]`. -/
def potentialComposeGap {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R_star : ℝ → X → X → ℝ) (Φ₁ Φ₂ : X → ℝ) (T : ℝ) (x : X) (t : ℝ) : ℝ :=
  Real.log (∫ γ, Real.exp (Φ₂ (pathStateAt γ T))
      ∂jumpPathLawFrom (doobRates R_star Φ₁ T) x t T) -
    Real.log (∫ γ, Real.exp (Φ₂ (pathStateAt γ T)) ∂jumpPathLawFrom R_star x t T)
theorem potentialComposeGap_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R_star : ℝ → X → X → ℝ) (Φ₁ Φ₂ : X → ℝ) (T : ℝ) (x : X) (t : ℝ) :
    potentialComposeGap R_star Φ₁ Φ₂ T x t =
      Real.log (∫ γ, Real.exp (Φ₂ (pathStateAt γ T))
          ∂jumpPathLawFrom (doobRates R_star Φ₁ T) x t T) -
        Real.log (∫ γ, Real.exp (Φ₂ (pathStateAt γ T)) ∂jumpPathLawFrom R_star x t T) := by rfl

private theorem map_tilted_comp {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) {g : Ω → Y} (hg : Measurable g) {h : Y → ℝ} (hh : Measurable h) :
    (P.tilted (fun ω ↦ h (g ω))).map g = (P.map g).tilted h := by
  ext s hs
  have hZ : (∫ y, Real.exp (h y) ∂P.map g) = ∫ ω, Real.exp (h (g ω)) ∂P :=
    integral_map hg.aemeasurable hh.exp.aestronglyMeasurable
  let w : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (h y) / ∫ ω, Real.exp (h (g ω)) ∂P)
  have hw : Measurable w := (hh.exp.div_const _).ennreal_ofReal
  rw [Measure.map_apply hg hs, tilted_apply' _ _ (hg hs), tilted_apply' _ _ hs, hZ,
    ← lintegral_indicator hs, lintegral_map (hw.indicator hs) hg]
  have hind : (fun ω ↦ s.indicator w (g ω)) = (g ⁻¹' s).indicator (fun ω ↦ w (g ω)) := by
    ext ω; by_cases hω : g ω ∈ s <;> simp [hω]
  rw [hind, lintegral_indicator (hg hs)]

/-- Terminal marginal of the Doob-tilted bridge `ℙ^β`: tilting `R_star` by `β Φ` yields exact
terminal marginal `temperedTarget μ₁ β Φ`. -/
theorem terminalLaw_doobPathLaw_eq_temperedTarget {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (β : ℝ) (Φ : X → ℝ) (x₀ : X) :
    terminalLaw (doobPathLaw R_star (fun x ↦ β * Φ x) x₀ T) T =
      temperedTarget (terminalLaw (jumpPathLaw R_star x₀ T) T) β Φ := by
  rw [terminalLaw_def, doobPathLaw_eq_tilted hR (fun x ↦ β * Φ x) x₀,
    map_tilted_comp (jumpPathLaw R_star x₀ T) (measurable_pathStateAt T)
      (measurable_of_countable (fun x : X ↦ β * Φ x)),
    ← terminalLaw_def, ← temperedTarget_def]

/-- Initial Doob harmonic normalization `h^{β Φ}(x₀, 0)` equals the tempered partition integral
`Z_β = ∫ x, exp(β Φ(x)) ∂μ₁` of the terminal marginal `μ₁`. -/
theorem doobHarmonic_zero_eq_tempered_partition {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (β : ℝ) (Φ : X → ℝ) (x₀ : X) :
    doobHarmonic R_star (fun x ↦ β * Φ x) T x₀ 0 =
      ∫ x, Real.exp (β * Φ x) ∂terminalLaw (jumpPathLaw R_star x₀ T) T := by
  rw [doobHarmonic_def R_star (fun x ↦ β * Φ x) T x₀ ⟨le_rfl, hR.nonneg_horizon⟩, terminalLaw_def,
    integral_map (measurable_pathStateAt T).aemeasurable
      (measurable_of_countable (fun x : X ↦ Real.exp (β * Φ x))).aestronglyMeasurable]

/-- Composition of two multiplicative rate controls corresponds to adding the edge controls. -/
theorem controlledRates_controlledRates {X : Type*} [DecidableEq X]
    (R0 u₁ u₂ : ℝ → X → X → ℝ) (t : ℝ) (x y : X) :
    controlledRates (controlledRates R0 u₁) u₂ t x y =
      controlledRates R0 (fun s z w ↦ u₁ s z w + u₂ s z w) t x y := by
  rw [controlledRates_def, controlledRates_def, controlledRates_def]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, Real.exp_add, mul_assoc]

/-- Additive vertex-potential control relative to the reference: when `R_star` is controlled by
`discreteGrad (vStar t)`, tilting by `β Φ` produces rates controlled by the sum of discrete
gradients, equivalently the discrete gradient of the summed vertex potential `vStar + v^{β Φ}`. -/
theorem doobRates_controlledRates_discreteGrad_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (R0 : ℝ → X → X → ℝ) (vStar : ℝ → X → ℝ) (β : ℝ) (Φ : X → ℝ)
    (T t : ℝ) (x y : X) :
    let R_star := controlledRates R0 (fun s z w ↦ discreteGrad (vStar s) z w)
    doobRates R_star (fun z ↦ β * Φ z) T t x y =
      controlledRates R0
        (fun s z w ↦ discreteGrad (vStar s) z w +
          discreteGrad (tiltPotential R_star β Φ T s) z w) t x y ∧
      controlledRates R0
        (fun s z w ↦ discreteGrad (vStar s) z w +
          discreteGrad (tiltPotential R_star β Φ T s) z w) t x y =
      controlledRates R0
        (fun s z w ↦ discreteGrad (fun q ↦ vStar s q + tiltPotential R_star β Φ T s q) z w)
        t x y := by
  intro R_star
  refine ⟨?_, ?_⟩
  · change controlledRates R_star (doobControl R_star (fun z ↦ β * Φ z) T) t x y = _
    rw [controlledRates_controlledRates]
    simp_rw [doobControl_def, discreteGrad_apply, tiltPotential_def]
  · simp_rw [← discreteGrad_add]

/-- Per-position `vertexControlClass` is closed under addition of controls. -/
theorem add_mem_vertexControlClass {T : Type*} {s : T} {u₁ u₂ : T → ℝ}
    (hu₁ : u₁ ∈ vertexControlClass s) (hu₂ : u₂ ∈ vertexControlClass s) :
    (fun a ↦ u₁ a + u₂ a) ∈ vertexControlClass s := by
  rw [mem_vertexControlClass_iff] at hu₁ hu₂ ⊢
  simp [hu₁, hu₂]

/-- Harmonic ratio identity for sequential Doob tilts: on `[0, T]`, the `Φ₂`-harmonic function
under `doobRates R_star Φ₁ T` equals `h^{Φ₁ + Φ₂}(x, t) / h^{Φ₁}(x, t)`. -/
theorem doobHarmonic_doobRates_eq_div {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (Φ₁ Φ₂ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic (doobRates R_star Φ₁ T) Φ₂ T x t =
      doobHarmonic R_star (Φ₁ + Φ₂) T x t / doobHarmonic R_star Φ₁ T x t := by
  rw [doobHarmonic_def _ Φ₂ T x ht, jumpPathLawFrom_doobRates_eq_tilted hR Φ₁ x ht,
    integral_exp_tilted, doobHarmonic_def R_star (Φ₁ + Φ₂) T x ht,
    doobHarmonic_def R_star Φ₁ T x ht]
  rfl

/-- Sequential Doob rate composition: tilting `R_star` by `Φ₁` and then by `Φ₂` produces the
exact same transition rates on `[0, T]` as tilting `R_star` once by `Φ₁ + Φ₂`. -/
theorem doobRates_compose_eq {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (Φ₁ Φ₂ : X → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x y : X) :
    doobRates (doobRates R_star Φ₁ T) Φ₂ T t x y = doobRates R_star (Φ₁ + Φ₂) T t x y := by
  have hpot (z : X) : doobPotential (doobRates R_star Φ₁ T) Φ₂ T t z =
      doobPotential R_star (Φ₁ + Φ₂) T t z - doobPotential R_star Φ₁ T t z := by
    rw [doobPotential_def, doobHarmonic_doobRates_eq_div hR Φ₁ Φ₂ z ht,
      Real.log_div (doobHarmonic_pos hR (Φ₁ + Φ₂) z t).ne' (doobHarmonic_pos hR Φ₁ z t).ne',
      ← doobPotential_def, ← doobPotential_def]
  change controlledRates (controlledRates R_star (doobControl R_star Φ₁ T))
      (doobControl (doobRates R_star Φ₁ T) Φ₂ T) t x y =
    controlledRates R_star (doobControl R_star (Φ₁ + Φ₂) T) t x y
  rw [controlledRates_controlledRates, controlledRates_def, controlledRates_def]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte, doobControl_def, hpot y, hpot x]
    congr 2
    ring

/-- Sequential Doob path-law composition: tilting `R_star` by `Φ₁` and then by `Φ₂` induces the
same path law `ℙ^{Φ₁ + Φ₂}` as a single tilt by `Φ₁ + Φ₂`. -/
theorem doobPathLaw_compose_eq {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (Φ₁ Φ₂ : X → ℝ) (x₀ : X) :
    doobPathLaw (doobRates R_star Φ₁ T) Φ₂ x₀ T = doobPathLaw R_star (Φ₁ + Φ₂) x₀ T := by
  have hu₁ := isBoundedControl_doobControl hR Φ₁
  have hR₁ := isBoundedJumpRate_controlledRates hR hu₁.measurable_control hu₁.bounded
  have hf₁ : Integrable (fun γ : JumpPath X ↦ Real.exp (Φ₁ (pathStateAt γ T)))
      (jumpPathLaw R_star x₀ T) := by
    have _ := isProbabilityMeasure_jumpPathLaw hR x₀
    exact integrable_terminal_fun (fun y ↦ Real.exp (Φ₁ y)) T (jumpPathLaw R_star x₀ T)
  rw [doobPathLaw_eq_tilted hR₁ Φ₂ x₀, show jumpPathLaw (doobRates R_star Φ₁ T) x₀ T =
    doobPathLaw R_star Φ₁ x₀ T from rfl, doobPathLaw_eq_tilted hR Φ₁ x₀, tilted_tilted hf₁,
    doobPathLaw_eq_tilted hR (Φ₁ + Φ₂) x₀]
  rfl

/-- Exact potential composition gap identity: on `[0, T]`,
`v^{Φ₁ + Φ₂}_t(x) = v^{Φ₁}_t(x) + v^{Φ₂}_t(x) + G(x, t)`. -/
theorem doobPotential_add_eq_add_gap {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (Φ₁ Φ₂ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobPotential R_star (Φ₁ + Φ₂) T t x =
      doobPotential R_star Φ₁ T t x + doobPotential R_star Φ₂ T t x +
        potentialComposeGap R_star Φ₁ Φ₂ T x t := by
  have hdiv := doobHarmonic_doobRates_eq_div hR Φ₁ Φ₂ x ht
  have hlog : Real.log (doobHarmonic (doobRates R_star Φ₁ T) Φ₂ T x t) =
      doobPotential R_star (Φ₁ + Φ₂) T t x - doobPotential R_star Φ₁ T t x := by
    rw [hdiv, Real.log_div (doobHarmonic_pos hR (Φ₁ + Φ₂) x t).ne'
      (doobHarmonic_pos hR Φ₁ x t).ne', ← doobPotential_def, ← doobPotential_def]
  rw [potentialComposeGap_def, ← doobHarmonic_def (doobRates R_star Φ₁ T) Φ₂ T x ht,
    ← doobHarmonic_def R_star Φ₂ T x ht, hlog, ← doobPotential_def]
  ring

/-- Terminal vanishing of the potential composition gap: `G(x, T) = 0` for all `x ∈ X`. -/
theorem potentialComposeGap_terminal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R_star : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R_star T) (Φ₁ Φ₂ : X → ℝ) (x : X) :
    potentialComposeGap R_star Φ₁ Φ₂ T x T = 0 := by
  have hgap := doobPotential_add_eq_add_gap hR Φ₁ Φ₂ x ⟨hR.nonneg_horizon, le_rfl⟩
  rw [doobPotential_terminal hR (Φ₁ + Φ₂) x, doobPotential_terminal hR Φ₁ x,
    doobPotential_terminal hR Φ₂ x, Pi.add_apply] at hgap
  linarith

/-- Concrete 2-state jump chain on `Fin 2` demonstrating that `potentialComposeGap` does not vanish
at `t < T` in general (`potentialComposeGap R_star Φ₁ Φ₂ 1 0 0 ≠ 0`). -/
theorem exists_twoState_potentialComposeGap_ne_zero :
    ∃ (R_star : ℝ → Fin 2 → Fin 2 → ℝ) (Φ₁ Φ₂ : Fin 2 → ℝ),
      IsBoundedJumpRate R_star 1 ∧
      potentialComposeGap R_star Φ₁ Φ₂ 1 0 0 ≠ 0 := by
  let R_star : ℝ → Fin 2 → Fin 2 → ℝ := fun _ x y ↦ if x = 0 ∧ y = 1 then 1 else 0
  let Φ : Fin 2 → ℝ := fun x ↦ if x = 1 then Real.log 2 else 0
  have hR : IsBoundedJumpRate R_star 1 := by
    refine ⟨zero_le_one, fun _ _ ↦ measurable_const, fun _ _ x y ↦ ?_,
      fun _ _ x ↦ by fin_cases x <;> simp [R_star], ⟨1, zero_le_one, fun _ _ x y ↦ ?_⟩⟩
    · dsimp only [R_star]; split_ifs <;> norm_num
    · dsimp only [R_star]; split_ifs <;> norm_num
  refine ⟨R_star, Φ, Φ, hR, ?_⟩
  have hfib_ge2 (G : Fin 2 → ℝ) (m : ℕ) : fiberExpectation R_star G (m + 2) 0 0 1 = 0 := by
    rw [fiberExpectation_def]; refine Finset.sum_eq_zero fun xs hxs ↦ ?_
    obtain ⟨hxs0, hne⟩ := mem_validJumpStatesFinset.1 hxs
    have hxs1 : xs 1 = 1 := by
      have h01 := hne 0
      rw [show (0 : Fin (m + 2)).castSucc = 0 from rfl,
        show (0 : Fin (m + 2)).succ = 1 from rfl, hxs0] at h01
      generalize xs 1 = z at h01 ⊢; fin_cases z
      · exact False.elim (h01 rfl)
      · rfl
    have hlik0 : ∀ τ : Fin (m + 2) → ℝ, pathLikelihoodFrom R_star 0 1 ⟨m + 2, (τ, xs)⟩ = 0 := by
      intro τ; rw [pathLikelihoodFrom_def]
      have hp0 : (∏ k : Fin (m + 2), R_star (τ k) (xs k.castSucc) (xs k.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (m + 2))) (by
          have hc : (1 : Fin (m + 2)).castSucc = (1 : Fin (m + 3)) := rfl
          rw [hc, hxs1]; simp [R_star])
      rw [hp0, zero_mul]
    simp [hlik0]
  have hfib0 (G : Fin 2 → ℝ) : fiberExpectation R_star G 0 0 0 1 = Real.exp (-1) * G 0 := by
    rw [fiberExpectation_zero]
    have hout : ∀ s : ℝ, totalOutRate R_star s 0 = 1 := fun s ↦ by
      rw [totalOutRate_def, Fin.sum_univ_two]; simp [R_star]
    simp [hout]
  have hfib1_mul (G : Fin 2 → ℝ) :
      fiberExpectation R_star G 1 0 0 1 = fiberExpectation R_star (fun _ ↦ 1) 1 0 0 1 * G 1 := by
    rw [fiberExpectation_def, fiberExpectation_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xs hxs ↦ ?_
    obtain ⟨hxs0, hne⟩ := mem_validJumpStatesFinset.1 hxs
    have hxs1 : xs (Fin.last 1) = 1 := by
      have h01 := hne 0
      rw [show (0 : Fin 1).castSucc = 0 from rfl,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hxs0] at h01
      generalize xs (Fin.last 1) = z at h01 ⊢; fin_cases z
      · exact False.elim (h01 rfl)
      · rfl
    rw [hxs1, ← MeasureTheory.integral_mul_const]; simp only [mul_one]
  have htsum (G : Fin 2 → ℝ) :
      (∑' n : ℕ, fiberExpectation R_star G n 0 0 1) =
        fiberExpectation R_star G 0 0 0 1 + fiberExpectation R_star G 1 0 0 1 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ ?_, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; exact hfib_ge2 G m
  have hmass1 : fiberExpectation R_star (fun _ ↦ 1) 1 0 0 1 = 1 - Real.exp (-1) := by
    have _ := isProbabilityMeasure_jumpPathLaw hR 0
    have hint1 : (∫ γ, (1 : ℝ) ∂jumpPathLaw R_star 0 1) = 1 := by simp
    rw [jumpPathLaw_def, integral_jumpPathLawFrom_eq_tsum hR 0 ⟨le_rfl, zero_le_one⟩ (fun _ ↦ 1),
      htsum (fun _ ↦ 1), hfib0 (fun _ ↦ 1), mul_one] at hint1
    linarith
  have hharm (ψ : Fin 2 → ℝ) :
      doobHarmonic R_star ψ 1 0 0 =
        Real.exp (-1) * Real.exp (ψ 0) + (1 - Real.exp (-1)) * Real.exp (ψ 1) := by
    rw [doobHarmonic_eq_tsum hR ψ 0 ⟨le_rfl, zero_le_one⟩, htsum, hfib0, hfib1_mul, hmass1]
  intro hgap0
  have hpot_eq := doobPotential_add_eq_add_gap hR Φ Φ 0 ⟨le_rfl, zero_le_one⟩
  rw [hgap0, add_zero] at hpot_eq
  have hexp_eq := congrArg Real.exp hpot_eq
  rw [doobPotential_def, Real.exp_add, doobPotential_def, Real.exp_log (doobHarmonic_pos hR _ 0 0),
    Real.exp_log (doobHarmonic_pos hR Φ 0 0), hharm (Φ + Φ), hharm Φ] at hexp_eq
  have hΦ0 : Real.exp (Φ 0) = 1 := by simp [Φ]
  have hΦ1 : Real.exp (Φ 1) = 2 := by simp [Φ, Real.exp_log zero_lt_two]
  have hΦ20 : Real.exp ((Φ + Φ) 0) = 1 := by simp [Φ]
  have hΦ21 : Real.exp ((Φ + Φ) 1) = 4 := by
    change Real.exp (Φ 1 + Φ 1) = 4; rw [Real.exp_add, hΦ1]; norm_num
  rw [hΦ0, hΦ1, hΦ20, hΦ21] at hexp_eq
  nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

/-! ### 3. Closed-Form Tempered Marginal for Arbitrary Scalar Statistics -/

private theorem comp_eq_sum_levelSet_indicator {X : Type*} {s : Finset ℝ} {c : X → ℝ}
    (hc_mem : ∀ x, c x ∈ s) (g : ℝ → ℝ) (x : X) :
    g (c x) = ∑ v ∈ s, ({y : X | c y = v}).indicator (fun _ ↦ g v) x := by
  rw [Finset.sum_eq_single (c x)]
  · simp
  · intro v _ hne; exact Set.indicator_of_notMem (by simpa [eq_comm] using hne) _
  · intro hnot; exact False.elim (hnot (hc_mem x))

/-- Integrability of `exp(β ψ(c(x)))` under any probability measure `μ₁` on an arbitrary measurable
space `X` whenever `c : X → ℝ` is measurable and takes values in a finite set `s`. -/
theorem integrable_exp_comp_finiteRange {X : Type*} [MeasurableSpace X]
    (μ₁ : Measure X) [IsProbabilityMeasure μ₁] (β : ℝ) {s : Finset ℝ} {c : X → ℝ}
    (hc_meas : Measurable c) (hc_mem : ∀ x, c x ∈ s) (ψ : ℝ → ℝ) :
    Integrable (fun x ↦ Real.exp (β * ψ (c x))) μ₁ := by
  have heq : (fun x ↦ Real.exp (β * ψ (c x))) =
      fun x ↦ ∑ v ∈ s, ({y : X | c y = v}).indicator (fun _ ↦ Real.exp (β * ψ v)) x :=
    funext (comp_eq_sum_levelSet_indicator hc_mem (fun v ↦ Real.exp (β * ψ v)))
  rw [heq]
  exact integrable_finsetSum s fun v _ ↦
    (integrable_const (Real.exp (β * ψ v))).indicator (hc_meas (measurableSet_singleton v))

/-- Exact level-set grouping identity for the tempered partition function:
`∫ x, exp(β ψ(c(x))) ∂μ₁ = ∑ v ∈ s, μ₁.real {x | c x = v} * exp(β ψ(v))`, with strict positivity. -/
theorem integral_exp_comp_eq_sum_levelSet {X : Type*} [MeasurableSpace X]
    (μ₁ : Measure X) [IsProbabilityMeasure μ₁] (β : ℝ) {s : Finset ℝ} {c : X → ℝ}
    (hc_meas : Measurable c) (hc_mem : ∀ x, c x ∈ s) (ψ : ℝ → ℝ) :
    (∫ x, Real.exp (β * ψ (c x)) ∂μ₁) =
      ∑ v ∈ s, μ₁.real {x | c x = v} * Real.exp (β * ψ v) ∧
      0 < ∑ v ∈ s, μ₁.real {x | c x = v} * Real.exp (β * ψ v) := by
  have hint := integrable_exp_comp_finiteRange μ₁ β hc_meas hc_mem ψ
  have hmeas (v : ℝ) : MeasurableSet {y : X | c y = v} := hc_meas (measurableSet_singleton v)
  have heq : (∫ x, Real.exp (β * ψ (c x)) ∂μ₁) =
      ∑ v ∈ s, μ₁.real {x | c x = v} * Real.exp (β * ψ v) := by
    have hfun : (fun x ↦ Real.exp (β * ψ (c x))) =
        fun x ↦ ∑ v ∈ s, ({y : X | c y = v}).indicator (fun _ ↦ Real.exp (β * ψ v)) x :=
      funext (comp_eq_sum_levelSet_indicator hc_mem (fun v ↦ Real.exp (β * ψ v)))
    rw [hfun, integral_finsetSum s fun v _ ↦ (integrable_const (Real.exp (β * ψ v))).indicator
      (hmeas v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_indicator (hmeas v), setIntegral_const, smul_eq_mul]
  exact ⟨heq, heq ▸ integral_exp_pos hint⟩

/-- Closed-form one-dimensional level-set marginal of `temperedTarget` for any finite-range
measurable statistic `c : X → ℝ` on an arbitrary measurable space `X` (requiring no finiteness of
`X`, no product structure on `μ₁`, no fixed sequence length, and no additivity of `c`). -/
theorem temperedTarget_levelSet_eq {X : Type*} [MeasurableSpace X]
    (μ₁ : Measure X) [IsProbabilityMeasure μ₁] (β : ℝ) {s : Finset ℝ} {c : X → ℝ}
    (hc_meas : Measurable c) (hc_mem : ∀ x, c x ∈ s) (ψ : ℝ → ℝ) (v : ℝ) :
    (temperedTarget μ₁ β (ψ ∘ c)).real {x | c x = v} =
      (μ₁.real {x | c x = v} * Real.exp (β * ψ v)) /
        ∑ v' ∈ s, μ₁.real {x | c x = v'} * Real.exp (β * ψ v') := by
  obtain ⟨hZ_eq, hZ_pos⟩ := integral_exp_comp_eq_sum_levelSet μ₁ β hc_meas hc_mem ψ
  have hE : MeasurableSet {x : X | c x = v} := hc_meas (measurableSet_singleton v)
  let Z := ∫ x, Real.exp (β * ψ (c x)) ∂μ₁
  have hZ_p : 0 < Z := by dsimp only [Z]; linarith
  have hnn : 0 ≤ ∫ x in {x : X | c x = v}, Real.exp (β * ψ (c x)) / Z ∂μ₁ :=
    setIntegral_nonneg hE fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_p.le
  rw [temperedTarget_def, Function.comp_def, Measure.real,
    tilted_apply_eq_ofReal_integral' (fun x ↦ β * ψ (c x)) hE, ENNReal.toReal_ofReal hnn]
  have hcongr : (∫ x in {x : X | c x = v}, Real.exp (β * ψ (c x)) / Z ∂μ₁) =
      ∫ _x in {x : X | c x = v}, Real.exp (β * ψ v) / Z ∂μ₁ :=
    setIntegral_congr_fun hE fun x hx ↦ by rw [Set.mem_ofPred_eq] at hx; rw [hx]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_div_assoc, ← hZ_eq]

/-- Pushforward commutation for tempered targets: pushing forward `temperedTarget μ₁ β (ψ ∘ c)`
along a measurable statistic `c` yields `temperedTarget (μ₁.map c) β ψ`. -/
theorem map_temperedTarget_comp {X : Type*} [MeasurableSpace X] (μ₁ : Measure X) (β : ℝ)
    {c : X → ℝ} (hc_meas : Measurable c) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) :
    (temperedTarget μ₁ β (ψ ∘ c)).map c = temperedTarget (μ₁.map c) β ψ := by
  rw [temperedTarget_def μ₁ β (ψ ∘ c), temperedTarget_def (μ₁.map c) β ψ]
  exact map_tilted_comp (g := c) (h := fun v ↦ β * ψ v) μ₁ hc_meas (hψ_meas.const_mul β)

/-! ### 4. Peptide Net Charge at pH 7 -/

/-- Lysine (`K`) index in the standard 20-amino-acid alphabet `AminoAcid = Fin 20` (where indices
`0..4` denote `K`, `R`, `D`, `E`, `H` and `5..19` denote the remaining 15 neutral residues). -/
def aaLys : AminoAcid := ⟨0, by decide⟩
/-- Arginine (`R`) index in the standard 20-amino-acid alphabet `AminoAcid = Fin 20`. -/
def aaArg : AminoAcid := ⟨1, by decide⟩
/-- Aspartate (`D`) index in the standard 20-amino-acid alphabet `AminoAcid = Fin 20`. -/
def aaAsp : AminoAcid := ⟨2, by decide⟩
/-- Glutamate (`E`) index in the standard 20-amino-acid alphabet `AminoAcid = Fin 20`. -/
def aaGlu : AminoAcid := ⟨3, by decide⟩
/-- Histidine (`H`) index in the standard 20-amino-acid alphabet `AminoAcid = Fin 20`. -/
def aaHis : AminoAcid := ⟨4, by decide⟩

/-- Side-chain charge `φ(a)` at pH 7: `+1` on `aaLys`/`aaArg` (`K`/`R`), `-1` on `aaAsp`/`aaGlu`
(`D`/`E`), `+1/10` on `aaHis` (`H`), and `0` on the remaining 15 canonical amino acids. -/
def residueCharge (a : AminoAcid) : ℝ :=
  if a = aaLys ∨ a = aaArg then 1 else if a = aaAsp ∨ a = aaGlu then -1
  else if a = aaHis then 1 / 10 else 0
theorem residueCharge_def (a : AminoAcid) :
    residueCharge a = if a = aaLys ∨ a = aaArg then 1 else if a = aaAsp ∨ a = aaGlu then -1
      else if a = aaHis then 1 / 10 else 0 := by rfl

@[simp, grind =] theorem residueCharge_aaLys : residueCharge aaLys = 1 := by simp [residueCharge]
@[simp, grind =] theorem residueCharge_aaArg : residueCharge aaArg = 1 := by simp [residueCharge]
@[simp, grind =] theorem residueCharge_aaAsp : residueCharge aaAsp = -1 := by
  simp [residueCharge, aaAsp, aaLys, aaArg]
@[simp, grind =] theorem residueCharge_aaGlu : residueCharge aaGlu = -1 := by
  simp [residueCharge, aaGlu, aaLys, aaArg]
@[simp, grind =] theorem residueCharge_aaHis : residueCharge aaHis = 1 / 10 := by
  simp [residueCharge, aaHis, aaLys, aaArg, aaAsp, aaGlu]

/-- Peptide net charge `c(x) = ∑_{i=1}^L φ(x_i)` at pH 7, with masked positions (`none`)
contributing `0`. -/
def peptideNetCharge {L : ℕ} (x : PeptideSeq AminoAcid L) : ℝ :=
  ∑ i : Fin L, Option.elim (x i) 0 residueCharge
theorem peptideNetCharge_def {L : ℕ} (x : PeptideSeq AminoAcid L) :
    peptideNetCharge x = ∑ i : Fin L, Option.elim (x i) 0 residueCharge := by rfl

@[simp, grind =] theorem peptideNetCharge_allMaskedSeq (L : ℕ) :
    peptideNetCharge (allMaskedSeq AminoAcid L) = 0 := by simp [peptideNetCharge_def]

/-- Finite set of all attainable pH-7 net-charge values on `PeptideSeq AminoAcid L`. -/
def peptideNetChargeRange (L : ℕ) : Finset ℝ :=
  @Finset.image (PeptideSeq AminoAcid L) ℝ (Classical.decEq ℝ)
    (peptideNetCharge (L := L)) Finset.univ
theorem peptideNetCharge_mem_range {L : ℕ} (x : PeptideSeq AminoAcid L) :
    peptideNetCharge x ∈ peptideNetChargeRange L := by
  classical
  change peptideNetCharge x ∈ @Finset.image (PeptideSeq AminoAcid L) ℝ (Classical.decEq ℝ)
    (peptideNetCharge (L := L)) Finset.univ
  convert Finset.mem_image_of_mem (peptideNetCharge (L := L)) (Finset.mem_univ x)

theorem exists_finset_range_peptideNetCharge (L : ℕ) :
    ∃ s : Finset ℝ, ∀ x : PeptideSeq AminoAcid L, peptideNetCharge x ∈ s := by
  exact ⟨peptideNetChargeRange L, peptideNetCharge_mem_range⟩

/-- Quadratic net-charge window objective `Φ(x) = -(c(x) - c^*)^2`. -/
def chargeWindowObjective {L : ℕ} (cStar : ℝ) (x : PeptideSeq AminoAcid L) : ℝ :=
  - (peptideNetCharge x - cStar) ^ 2
theorem chargeWindowObjective_def {L : ℕ} (cStar : ℝ) (x : PeptideSeq AminoAcid L) :
    chargeWindowObjective cStar x = - (peptideNetCharge x - cStar) ^ 2 := by rfl

/-! ### 5. Myopic Guidance Bias, Telescoping SMC Weights, and Particle Consistency -/

/-- Single-token unmasking reward increment `ΔΦ(x, i, a) = Φ(x^{i ← a}) - Φ(x)`. -/
def rewardIncrement {V : Type*} {L : ℕ} (Φ : PeptideSeq V L → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (a : V) : ℝ := Φ (seqUnmask x i a) - Φ x
theorem rewardIncrement_def {V : Type*} {L : ℕ} (Φ : PeptideSeq V L → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (a : V) :
    rewardIncrement Φ x i a = Φ (seqUnmask x i a) - Φ x := by rfl

/-- Unmasking a masked position `i` (`x i = none`) with amino acid `a` changes `peptideNetCharge`
by exactly `residueCharge a`. -/
theorem rewardIncrement_peptideNetCharge {L : ℕ} {x : PeptideSeq AminoAcid L} {i : Fin L}
    (hxi : x i = none) (a : AminoAcid) :
    rewardIncrement peptideNetCharge x i a = residueCharge a := by
  rw [rewardIncrement_def, peptideNetCharge_def, peptideNetCharge_def, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [hxi]
  · intro j _ hji; simp [seqUnmask_ne x a hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Myopic guided edge control `u^β_θ = ∇̄(v_θ + β Φ)`, adding `β ΔΦ` to `discreteGrad vTheta`. -/
def myopicGuidedControl {V : Type*} {L : ℕ} (vTheta : PeptideSeq V L → ℝ)
    (β : ℝ) (Φ : PeptideSeq V L → ℝ) : PeptideSeq V L → PeptideSeq V L → ℝ :=
  discreteGrad (fun z ↦ vTheta z + β * Φ z)
theorem myopicGuidedControl_def {V : Type*} {L : ℕ} (vTheta : PeptideSeq V L → ℝ)
    (β : ℝ) (Φ : PeptideSeq V L → ℝ) :
    myopicGuidedControl vTheta β Φ = discreteGrad (fun z ↦ vTheta z + β * Φ z) := by rfl

theorem myopicGuidedControl_seqUnmask {V : Type*} {L : ℕ} (vTheta : PeptideSeq V L → ℝ)
    (β : ℝ) (Φ : PeptideSeq V L → ℝ) (x : PeptideSeq V L) (i : Fin L) (a : V) :
    myopicGuidedControl vTheta β Φ x (seqUnmask x i a) =
      discreteGrad vTheta x (seqUnmask x i a) + β * rewardIncrement Φ x i a := by
  simp only [myopicGuidedControl_def, discreteGrad_apply, rewardIncrement_def]; ring

/-- Myopic guided token kernel `p^β_θ(a) = p_θ(a) exp(β ΔΦ(a)) / ∑ b, p_θ(b) exp(β ΔΦ(b))`. -/
def myopicTokenKernel {V : Type*} [Fintype V] (pTheta : V → ℝ) (β : ℝ) (ΔΦ : V → ℝ) (a : V) : ℝ :=
  pTheta a * Real.exp (β * ΔΦ a) / ∑ b : V, pTheta b * Real.exp (β * ΔΦ b)
theorem myopicTokenKernel_def {V : Type*} [Fintype V] (pTheta : V → ℝ) (β : ℝ)
    (ΔΦ : V → ℝ) (a : V) :
    myopicTokenKernel pTheta β ΔΦ a =
      pTheta a * Real.exp (β * ΔΦ a) / ∑ b : V, pTheta b * Real.exp (β * ΔΦ b) := by rfl

/-- Softmax logit compatibility: tilting `softmaxKernel ℓ` by `β ΔΦ` coincides with adding `β ΔΦ`
directly to the logits `ℓ`. -/
theorem myopicTokenKernel_softmaxKernel {V : Type*} [Fintype V] (ℓ : V → ℝ) (β : ℝ)
    (ΔΦ : V → ℝ) :
    myopicTokenKernel (softmaxKernel ℓ) β ΔΦ = softmaxKernel (fun a ↦ ℓ a + β * ΔΦ a) := by
  have heq : myopicTokenKernel (softmaxKernel ℓ) β ΔΦ =
      controlledDist (temperedRefKernel 1 ℓ) (fun a ↦ β * ΔΦ a) := by
    ext a
    simp [myopicTokenKernel_def, controlledDist_apply, controlledPartition_def,
      temperedRefKernel_def]
  rw [heq, controlledDist_temperedRefKernel_eq_softmaxKernel]; simp only [one_mul]

/-- One-step tilt exactness: starting from state `x` with one remaining step unmasked at position
`i` according to base token distribution `pTheta`, the factor `exp(-β Φ(x))` cancels between
numerator and denominator so `myopicTokenKernel` equals both `temperedMass` on `V` and the exact
pushforward `temperedTarget` on `PeptideSeq V L`. -/
theorem myopicTokenKernel_eq_oneStep_tempered {V : Type*} [Fintype V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {L : ℕ}
    [MeasurableSpace (PeptideSeq V L)] [DiscreteMeasurableSpace (PeptideSeq V L)]
    {pTheta : V → ℝ} (hp : IsProbDist pTheta) (β : ℝ) (Φ : PeptideSeq V L → ℝ)
    (x : PeptideSeq V L) (i : Fin L) (a : V) :
    myopicTokenKernel pTheta β (rewardIncrement Φ x i) a =
      temperedMass pTheta β (fun b ↦ Φ (seqUnmask x i b)) a ∧
    (temperedTarget (hp.toPMF.toMeasure.map (seqUnmask x i)) β Φ).real {seqUnmask x i a} =
      myopicTokenKernel pTheta β (rewardIncrement Φ x i) a := by
  classical
  have hmass : myopicTokenKernel pTheta β (rewardIncrement Φ x i) a =
      temperedMass pTheta β (fun b ↦ Φ (seqUnmask x i b)) a := by
    have hrew (b : V) : pTheta b * Real.exp (β * rewardIncrement Φ x i b) =
        Real.exp (- (β * Φ x)) * (pTheta b * Real.exp (β * Φ (seqUnmask x i b))) := by
      rw [rewardIncrement_def, mul_sub, sub_eq_neg_add, Real.exp_add]; ring
    simp only [myopicTokenKernel_def, temperedMass_def, temperedPartition_def, hrew,
      ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  refine ⟨hmass, ?_⟩
  let μStep : Measure (PeptideSeq V L) := hp.toPMF.toMeasure.map (seqUnmask x i)
  have _ : IsProbabilityMeasure μStep := ⟨by
    rw [Measure.map_apply (measurable_of_countable (seqUnmask x i)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hinj : Function.Injective (seqUnmask x i) := fun b₁ b₂ h ↦
    Option.some.inj (by simpa [seqUnmask_same] using congrFun h i)
  have hsing (b : V) : μStep.real {seqUnmask x i b} = pTheta b := by
    have hpre : seqUnmask x i ⁻¹' {seqUnmask x i b} = {b} := by ext c; simp [hinj.eq_iff]
    rw [Measure.real, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), hp.toReal_toPMF_apply]
  have hrest : ∀ z : PeptideSeq V L, z ∉ Finset.univ.image (seqUnmask x i) →
      μStep.real {z} = 0 := fun z hz ↦ by
    have hpre : seqUnmask x i ⁻¹' {z} = ∅ := by
      ext c; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hcz ↦ hz (Finset.mem_image.2 ⟨c, Finset.mem_univ c, hcz⟩)
    rw [Measure.real, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z),
      hpre, measure_empty, ENNReal.toReal_zero]
  have hpart : temperedPartition (fun y ↦ μStep.real {y}) β Φ =
      temperedPartition pTheta β (fun b ↦ Φ (seqUnmask x i b)) := by
    rw [temperedPartition_def, temperedPartition_def,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (seqUnmask x i)))
        (fun z _ hz ↦ by rw [hrest z hz, zero_mul]),
      Finset.sum_image (fun b₁ _ b₂ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hsing b]
  rw [temperedTarget_real_singleton μStep β Φ (seqUnmask x i a), hmass, temperedMass_def,
    temperedMass_def, hsing a, hpart]

/-- Unguided 2-step sequence unmasking terminal distribution from `allMaskedSeq V 2` under uniform
position order and base token distribution `pTheta`. -/
def twoStepBaseDist {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (x : PeptideSeq V 2) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : V, ∑ b : V,
    if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b then pTheta a * pTheta b else 0) +
  (1 / 2 : ℝ) * (∑ b : V, ∑ a : V,
    if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a then pTheta b * pTheta a else 0)
theorem twoStepBaseDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (x : PeptideSeq V 2) :
    twoStepBaseDist pTheta x =
      (1 / 2 : ℝ) * (∑ a : V, ∑ b : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b then pTheta a * pTheta b else 0) +
      (1 / 2 : ℝ) * (∑ b : V, ∑ a : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a then
          pTheta b * pTheta a else 0) := by rfl

/-- Myopic guided 2-step sequence unmasking terminal distribution from `allMaskedSeq V 2` under
uniform position order and `myopicTokenKernel`. -/
def twoStepMyopicDist {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (β : ℝ) (Φ : PeptideSeq V 2 → ℝ) (x : PeptideSeq V 2) : ℝ :=
  let x₀ := allMaskedSeq V 2
  (1 / 2 : ℝ) * (∑ a : V, ∑ b : V,
    if x = seqUnmask (seqUnmask x₀ 0 a) 1 b then
      myopicTokenKernel pTheta β (rewardIncrement Φ x₀ 0) a *
        myopicTokenKernel pTheta β (rewardIncrement Φ (seqUnmask x₀ 0 a) 1) b else 0) +
  (1 / 2 : ℝ) * (∑ b : V, ∑ a : V,
    if x = seqUnmask (seqUnmask x₀ 1 b) 0 a then
      myopicTokenKernel pTheta β (rewardIncrement Φ x₀ 1) b *
        myopicTokenKernel pTheta β (rewardIncrement Φ (seqUnmask x₀ 1 b) 0) a else 0)

theorem twoStepMyopicDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (β : ℝ) (Φ : PeptideSeq V 2 → ℝ) (x : PeptideSeq V 2) :
    twoStepMyopicDist pTheta β Φ x =
      (1 / 2 : ℝ) * (∑ a : V, ∑ b : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b then
          myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 0) a *
            myopicTokenKernel pTheta β
              (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 0 a) 1) b else 0) +
      (1 / 2 : ℝ) * (∑ b : V, ∑ a : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a then
          myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 1) b *
            myopicTokenKernel pTheta β
              (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 1 b) 0) a else 0) := by rfl

private theorem isProbDist_twoStepKernelSum {V : Type*} [Fintype V] [DecidableEq V]
    {k01 k10 : V → V → ℝ} (h01_nn : ∀ a b, 0 ≤ k01 a b) (h10_nn : ∀ b a, 0 ≤ k10 b a)
    (h01_sum : ∑ a : V, ∑ b : V, k01 a b = 1) (h10_sum : ∑ b : V, ∑ a : V, k10 b a = 1) :
    IsProbDist (fun x : PeptideSeq V 2 ↦
      (1 / 2 : ℝ) * (∑ a : V, ∑ b : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b then k01 a b else 0) +
      (1 / 2 : ℝ) * (∑ b : V, ∑ a : V,
        if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a then k10 b a else 0)) := by
  refine ⟨fun x ↦ add_nonneg
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      by_cases h : x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b <;> simp [h, h01_nn a b]))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ by
      by_cases h : x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a <;>
        simp [h, h10_nn b a])), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 : (∑ x : PeptideSeq V 2, ∑ a : V, ∑ b : V,
      if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b then k01 a b else 0) = 1 := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PeptideSeq V 2)))]
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h01_sum
  have hs2 : (∑ x : PeptideSeq V 2, ∑ b : V, ∑ a : V,
      if x = seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a then k10 b a else 0) = 1 := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PeptideSeq V 2)))]
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h10_sum
  rw [hs1, hs2]; norm_num

theorem isProbDist_twoStepBaseDist {V : Type*} [Fintype V] [DecidableEq V]
    {pTheta : V → ℝ} (hp : IsProbDist pTheta) : IsProbDist (twoStepBaseDist pTheta) := by
  have hsum : ∑ a : V, ∑ b : V, pTheta a * pTheta b = 1 := by
    simp_rw [← Finset.mul_sum, hp.2, mul_one]; exact hp.2
  exact isProbDist_twoStepKernelSum (fun a b ↦ mul_nonneg (hp.1 a) (hp.1 b))
    (fun b a ↦ mul_nonneg (hp.1 b) (hp.1 a)) hsum hsum

theorem isProbDist_twoStepMyopicDist {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {pTheta : V → ℝ} (hp_pos : ∀ a, 0 < pTheta a) (β : ℝ) (Φ : PeptideSeq V 2 → ℝ) :
    IsProbDist (twoStepMyopicDist pTheta β Φ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hstep (Δ : V → ℝ) : IsProbDist (myopicTokenKernel pTheta β Δ) := by
    have hZ : 0 < ∑ b : V, pTheta b * Real.exp (β * Δ b) :=
      Finset.sum_pos (fun b _ ↦ mul_pos (hp_pos b) (Real.exp_pos _)) ⟨v₀, Finset.mem_univ v₀⟩
    refine ⟨fun a ↦ div_nonneg (mul_nonneg (hp_pos a).le (Real.exp_nonneg _)) hZ.le, ?_⟩
    simp only [myopicTokenKernel_def, ← Finset.sum_div]; exact div_self hZ.ne'
  refine isProbDist_twoStepKernelSum
    (fun a b ↦ mul_nonneg ((hstep _).1 a) ((hstep _).1 b))
    (fun b a ↦ mul_nonneg ((hstep _).1 b) ((hstep _).1 a)) ?_ ?_ <;>
    (simp_rw [← Finset.mul_sum, (hstep _).2, mul_one]; exact (hstep _).2)

private def aaAla : AminoAcid := ⟨5, by decide⟩

private theorem residueCharge_of_ge_five {a : AminoAcid} (ha : 5 ≤ a.1) :
    residueCharge a = 0 := by
  have h0 : a ≠ aaLys := fun h ↦ by subst h; simp [aaLys] at ha
  have h1 : a ≠ aaArg := fun h ↦ by subst h; simp [aaArg] at ha
  have h2 : a ≠ aaAsp := fun h ↦ by subst h; simp [aaAsp] at ha
  have h3 : a ≠ aaGlu := fun h ↦ by subst h; simp [aaGlu] at ha
  have h4 : a ≠ aaHis := fun h ↦ by subst h; simp [aaHis] at ha
  simp [residueCharge_def, h0, h1, h2, h3, h4]

private theorem decoded_seqUnmask_eq_iff {V : Type*} (a₀ a₁ a b : V) :
    seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a₀) 1 a₁ =
      seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b ↔ (a = a₀ ∧ b = a₁) := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [seqUnmask_ne _ _ h01, seqUnmask_same, seqUnmask_ne _ _ h01, seqUnmask_same] at h0
  rw [seqUnmask_same, seqUnmask_same] at h1
  exact ⟨(Option.some.inj h0).symm, (Option.some.inj h1).symm⟩

private theorem twoStepBaseDist_apply_decoded {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (a₀ a₁ : V) :
    twoStepBaseDist pTheta (seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a₀) 1 a₁) =
      pTheta a₀ * pTheta a₁ := by
  have hcomm (b a : V) :
      seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a =
        seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b :=
    seqUnmask_comm (allMaskedSeq V 2) (by decide : (1 : Fin 2) ≠ 0) b a
  rw [twoStepBaseDist_def]; simp_rw [hcomm, decoded_seqUnmask_eq_iff, ite_and]; simp; ring

private theorem twoStepMyopicDist_apply_decoded {V : Type*} [Fintype V] [DecidableEq V]
    (pTheta : V → ℝ) (β : ℝ) (Φ : PeptideSeq V 2 → ℝ) (a₀ a₁ : V) :
    twoStepMyopicDist pTheta β Φ (seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a₀) 1 a₁) =
      (1 / 2 : ℝ) *
        (myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 0) a₀ *
          myopicTokenKernel pTheta β
            (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 0 a₀) 1) a₁) +
      (1 / 2 : ℝ) *
        (myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 1) a₁ *
          myopicTokenKernel pTheta β
            (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 1 a₁) 0) a₀) := by
  have hcomm (b a : V) :
      seqUnmask (seqUnmask (allMaskedSeq V 2) 1 b) 0 a =
        seqUnmask (seqUnmask (allMaskedSeq V 2) 0 a) 1 b :=
    seqUnmask_comm (allMaskedSeq V 2) (by decide : (1 : Fin 2) ≠ 0) b a
  rw [twoStepMyopicDist_def]; simp_rw [hcomm, decoded_seqUnmask_eq_iff]
  have hs1 : (∑ a : V, ∑ b : V,
      if a = a₀ ∧ b = a₁ then
        myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 0) a *
          myopicTokenKernel pTheta β
            (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 0 a) 1) b else 0) =
      myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 0) a₀ *
        myopicTokenKernel pTheta β
          (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 0 a₀) 1) a₁ := by
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro _ _ hb; simp [hb]
      · intro h; exact False.elim (h (Finset.mem_univ a₁))
    · intro _ _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
    · intro h; exact False.elim (h (Finset.mem_univ a₀))
  have hs2 : (∑ b : V, ∑ a : V,
      if a = a₀ ∧ b = a₁ then
        myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 1) b *
          myopicTokenKernel pTheta β
            (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 1 b) 0) a else 0) =
      myopicTokenKernel pTheta β (rewardIncrement Φ (allMaskedSeq V 2) 1) a₁ *
        myopicTokenKernel pTheta β
          (rewardIncrement Φ (seqUnmask (allMaskedSeq V 2) 1 a₁) 0) a₀ := by
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro _ _ ha; simp [ha]
      · intro h; exact False.elim (h (Finset.mem_univ a₀))
    · intro _ _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ a₁))
  rw [hs1, hs2]

/-- Multi-step terminal bias of myopic guidance on genuine length-2 peptide sequences
`PeptideSeq AminoAcid 2` over all 20 canonical amino acids: under uniform base token distribution
`pTheta = softmaxKernel 0` and neutral charge-window objective `chargeWindowObjective 0` at
`β = 1`, `twoStepBaseDist pTheta` and `twoStepMyopicDist pTheta 1 Φ` are valid probability
distributions, yet `0 < tvDistFin pMyopic (temperedMass pBase 1 Φ)` because myopic guidance
penalizes intermediate charged states on neutral salt-bridge dipeptides `(Lys, Asp)` relative to
`(Ala, Ala)`. -/
theorem exists_peptide_myopicSampler_biased :
    let pTheta : AminoAcid → ℝ := softmaxKernel 0
    let Φ : PeptideSeq AminoAcid 2 → ℝ := chargeWindowObjective 0
    let pBase := twoStepBaseDist pTheta
    let pMyopic := twoStepMyopicDist pTheta 1 Φ
    IsProbDist pBase ∧ IsProbDist pMyopic ∧
      0 < tvDistFin pMyopic (temperedMass pBase 1 Φ) := by
  intro pTheta Φ pBase pMyopic
  have hpTheta_val (a : AminoAcid) : pTheta a = 1 / 20 := by simp [pTheta, softmaxKernel_apply]
  have hpTheta_prob : IsProbDist pTheta :=
    ⟨fun a ↦ (softmaxKernel_pos 0 a).le, sum_softmaxKernel_eq_one 0⟩
  refine ⟨isProbDist_twoStepBaseDist hpTheta_prob,
    isProbDist_twoStepMyopicDist (softmaxKernel_pos 0) 1 Φ, ?_⟩
  let x₀ := allMaskedSeq AminoAcid 2
  let xAA := seqUnmask (seqUnmask x₀ 0 aaAla) 1 aaAla
  let xKD := seqUnmask (seqUnmask x₀ 0 aaLys) 1 aaAsp
  have hchg_Ala : residueCharge aaAla = 0 := residueCharge_of_ge_five (by decide)
  have hchg_2 (a b : AminoAcid) :
      peptideNetCharge (seqUnmask (seqUnmask x₀ 0 a) 1 b) = residueCharge a + residueCharge b := by
    rw [peptideNetCharge_def, Fin.sum_univ_two]; simp
  have hchg_10 (a : AminoAcid) : peptideNetCharge (seqUnmask x₀ 0 a) = residueCharge a := by
    rw [peptideNetCharge_def, Fin.sum_univ_two]; simp [x₀]
  have hchg_01 (b : AminoAcid) : peptideNetCharge (seqUnmask x₀ 1 b) = residueCharge b := by
    rw [peptideNetCharge_def, Fin.sum_univ_two]; simp [x₀]
  have hpBase_eq : pBase xAA = pBase xKD := by
    dsimp only [pBase, xAA, xKD, x₀]; simp [twoStepBaseDist_apply_decoded, hpTheta_val]
  have hTemp_eq : temperedMass pBase 1 Φ xAA = temperedMass pBase 1 Φ xKD := by
    have hΦ_AA : Φ xAA = 0 := by simp [Φ, chargeWindowObjective_def, xAA, hchg_2, hchg_Ala]
    have hΦ_KD : Φ xKD = 0 := by simp [Φ, chargeWindowObjective_def, xKD, hchg_2]
    simp only [temperedMass_def, hpBase_eq, hΦ_AA, hΦ_KD]
  let Z00 := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ x₀ 0 b)
  let Z01 := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ x₀ 1 b)
  let ZA1 := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 0 aaAla) 1 b)
  let ZA0 := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 1 aaAla) 0 b)
  let ZK := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 0 aaLys) 1 b)
  let ZD := ∑ b : AminoAcid, pTheta b * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 1 aaAsp) 0 b)
  have hinc00 (b : AminoAcid) : rewardIncrement Φ x₀ 0 b = - (residueCharge b) ^ 2 := by
    simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_10, x₀]
  have hinc01 (b : AminoAcid) : rewardIncrement Φ x₀ 1 b = - (residueCharge b) ^ 2 := by
    simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_01, x₀]
  have hincA1 (b : AminoAcid) :
      rewardIncrement Φ (seqUnmask x₀ 0 aaAla) 1 b = - (residueCharge b) ^ 2 := by
    simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_2, hchg_10, hchg_Ala]
  have hincA0 (b : AminoAcid) :
      rewardIncrement Φ (seqUnmask x₀ 1 aaAla) 0 b = - (residueCharge b) ^ 2 := by
    rw [rewardIncrement_def, seqUnmask_comm x₀ (by decide : (1 : Fin 2) ≠ 0) aaAla b]
    simp [Φ, chargeWindowObjective_def, hchg_2, hchg_01, hchg_Ala]
  have hZ01_eq : Z01 = Z00 := Finset.sum_congr rfl fun b _ ↦ by rw [hinc01, hinc00]
  have hZA1_eq : ZA1 = Z00 := Finset.sum_congr rfl fun b _ ↦ by rw [hincA1, hinc00]
  have hZA0_eq : ZA0 = Z00 := Finset.sum_congr rfl fun b _ ↦ by rw [hincA0, hinc00]
  have hZ00_pos : 0 < Z00 := Finset.sum_pos
    (fun b _ ↦ mul_pos (softmaxKernel_pos 0 b) (Real.exp_pos _)) ⟨aaLys, Finset.mem_univ aaLys⟩
  have hZ00_lt1 : Z00 < 1 := by
    have hle : ∀ b ∈ (Finset.univ : Finset AminoAcid),
        pTheta b * Real.exp (1 * rewardIncrement Φ x₀ 0 b) ≤ pTheta b := fun b _ ↦ by
      rw [hinc00, one_mul]
      exact mul_le_of_le_one_right (hpTheta_prob.1 b)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))
    have hlt_K : pTheta aaLys * Real.exp (1 * rewardIncrement Φ x₀ 0 aaLys) < pTheta aaLys := by
      rw [hinc00, residueCharge_aaLys, one_mul]
      exact mul_lt_of_lt_one_right (softmaxKernel_pos 0 aaLys)
        (Real.exp_lt_one_iff.2 (by norm_num))
    exact (Finset.sum_lt_sum hle ⟨aaLys, Finset.mem_univ aaLys, hlt_K⟩).trans_eq hpTheta_prob.2
  have hexp1_gt : (5 / 2 : ℝ) < Real.exp 1 := by
    have h76 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    have hpow : (7 / 6 : ℝ) ^ 6 ≤ (Real.exp (1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h76 6
    have hexp6 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (5 / 2 : ℝ) < (7 / 6 : ℝ) ^ 6 by norm_num]
  let neutSet : Finset AminoAcid := Finset.univ.filter fun b : AminoAcid ↦ 5 ≤ b.1
  have hstep2_gt1 (Δ : AminoAcid → ℝ) (c₁ c₂ : AminoAcid) (hc12 : c₁ ≠ c₂)
      (hc1N : c₁ ∉ neutSet) (hc2N : c₂ ∉ neutSet) (hN : ∀ b ∈ neutSet, Δ b = 0)
      (hc1 : Δ c₁ = 1) (hc2 : Δ c₂ = 1) :
      1 < ∑ b : AminoAcid, pTheta b * Real.exp (1 * Δ b) := by
    have hneut_card : neutSet.card = 15 := by decide
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b ↦ pTheta b * Real.exp (1 * Δ b))
      (Finset.subset_univ (insert c₁ (insert c₂ neutSet))) fun b _ _ ↦
        mul_nonneg (hpTheta_prob.1 b) (Real.exp_nonneg (1 * Δ b))
    have hN_val : ∀ b ∈ neutSet, pTheta b * Real.exp (1 * Δ b) = 1 / 20 := fun b hb ↦ by
      rw [hpTheta_val, hN b hb]; simp
    rw [Finset.sum_insert (by simp [hc12, hc1N]), Finset.sum_insert hc2N,
      Finset.sum_congr rfl hN_val, Finset.sum_const, hneut_card, nsmul_eq_mul,
      hpTheta_val, hpTheta_val, hc1, hc2, one_mul] at hle
    linarith
  have hZK_gt1 : 1 < ZK := hstep2_gt1 _ aaAsp aaGlu (by decide) (by simp [neutSet, aaAsp])
    (by simp [neutSet, aaGlu]) (fun b hb ↦ by
      simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_2, hchg_10,
        residueCharge_of_ge_five (Finset.mem_filter.1 hb).2])
    (by simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_2, hchg_10])
    (by simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_2, hchg_10])
  have hZD_gt1 : 1 < ZD := hstep2_gt1 _ aaLys aaArg (by decide) (by simp [neutSet, aaLys])
    (by simp [neutSet, aaArg]) (fun b hb ↦ by
      rw [rewardIncrement_def, seqUnmask_comm x₀ (by decide : (1 : Fin 2) ≠ 0) aaAsp b]
      simp [Φ, chargeWindowObjective_def, hchg_2, hchg_01,
        residueCharge_of_ge_five (Finset.mem_filter.1 hb).2])
    (by rw [rewardIncrement_def, seqUnmask_comm x₀ (by decide : (1 : Fin 2) ≠ 0) aaAsp aaLys]
        simp [Φ, chargeWindowObjective_def, hchg_2, hchg_01])
    (by rw [rewardIncrement_def, seqUnmask_comm x₀ (by decide : (1 : Fin 2) ≠ 0) aaAsp aaArg]
        simp [Φ, chargeWindowObjective_def, hchg_2, hchg_01])
  have hpMyopic_AA : pMyopic xAA = (1 / 400 : ℝ) / (Z00 * Z00) := by
    dsimp only [pMyopic, xAA, x₀]; rw [twoStepMyopicDist_apply_decoded]
    simp only [myopicTokenKernel_def]
    change (1 / 2 : ℝ) * ((pTheta aaAla * Real.exp (1 * rewardIncrement Φ x₀ 0 aaAla) / Z00) *
        (pTheta aaAla * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 0 aaAla) 1 aaAla) / ZA1)) +
      (1 / 2 : ℝ) * ((pTheta aaAla * Real.exp (1 * rewardIncrement Φ x₀ 1 aaAla) / Z01) *
        (pTheta aaAla * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 1 aaAla) 0 aaAla) / ZA0)) = _
    rw [hZ01_eq, hZA1_eq, hZA0_eq, hinc00, hinc01, hincA1, hincA0, hchg_Ala, hpTheta_val]
    simp [div_mul_div_comm]; ring
  have hpMyopic_KD : pMyopic xKD =
      (1 / 2 : ℝ) * ((1 / 400 : ℝ) / (Z00 * ZK)) +
        (1 / 2 : ℝ) * ((1 / 400 : ℝ) / (Z00 * ZD)) := by
    dsimp only [pMyopic, xKD, x₀]; rw [twoStepMyopicDist_apply_decoded]
    simp only [myopicTokenKernel_def]
    change (1 / 2 : ℝ) * ((pTheta aaLys * Real.exp (1 * rewardIncrement Φ x₀ 0 aaLys) / Z00) *
        (pTheta aaAsp * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 0 aaLys) 1 aaAsp) / ZK)) +
      (1 / 2 : ℝ) * ((pTheta aaAsp * Real.exp (1 * rewardIncrement Φ x₀ 1 aaAsp) / Z01) *
        (pTheta aaLys * Real.exp (1 * rewardIncrement Φ (seqUnmask x₀ 1 aaAsp) 0 aaLys) / ZD)) = _
    have hK2 : rewardIncrement Φ (seqUnmask x₀ 0 aaLys) 1 aaAsp = 1 := by
      simp [rewardIncrement_def, Φ, chargeWindowObjective_def, hchg_2, hchg_10]
    have hD2 : rewardIncrement Φ (seqUnmask x₀ 1 aaAsp) 0 aaLys = 1 := by
      rw [rewardIncrement_def, seqUnmask_comm x₀ (by decide : (1 : Fin 2) ≠ 0) aaAsp aaLys]
      simp [Φ, chargeWindowObjective_def, hchg_2, hchg_01]
    have hnum : (1 / 20 : ℝ) * Real.exp (-1) * (1 / 20 * Real.exp 1) = 1 / 400 := by
      have hexp_can : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      calc (1 / 20 : ℝ) * Real.exp (-1) * (1 / 20 * Real.exp 1)
          = (1 / 400 : ℝ) * (Real.exp (-1) * Real.exp 1) := by ring
        _ = 1 / 400 := by rw [hexp_can, mul_one]
    rw [hZ01_eq, hinc00, hinc01, hK2, hD2, residueCharge_aaLys, residueCharge_aaAsp,
      hpTheta_val, hpTheta_val]
    simp only [one_pow, one_mul, even_two, Even.neg_pow, div_mul_div_comm]; rw [hnum]
  have hpMyopic_lt : pMyopic xKD < pMyopic xAA := by
    rw [hpMyopic_KD, hpMyopic_AA]
    have h1 : (1 / 400 : ℝ) / (Z00 * ZK) < (1 / 400 : ℝ) / (Z00 * Z00) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hZ00_pos hZ00_pos)
        (mul_lt_mul_of_pos_left (hZ00_lt1.trans hZK_gt1) hZ00_pos)
    have h2 : (1 / 400 : ℝ) / (Z00 * ZD) < (1 / 400 : ℝ) / (Z00 * Z00) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hZ00_pos hZ00_pos)
        (mul_lt_mul_of_pos_left (hZ00_lt1.trans hZD_gt1) hZ00_pos)
    linarith
  have hne : ∃ x : PeptideSeq AminoAcid 2, pMyopic x ≠ temperedMass pBase 1 Φ x := by
    by_cases hA : pMyopic xAA = temperedMass pBase 1 Φ xAA
    · refine ⟨xKD, fun hK ↦ ?_⟩; linarith [hpMyopic_lt, hTemp_eq]
    · exact ⟨xAA, hA⟩
  obtain ⟨x_bad, hx_bad⟩ := hne
  rw [tvDistFin_def]
  exact mul_pos (by norm_num) (lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hx_bad))
    (Finset.single_le_sum (f := fun y ↦ |pMyopic y - temperedMass pBase 1 Φ y|)
      (fun y _ ↦ abs_nonneg _) (Finset.mem_univ x_bad)))

/-- Incremental Feynman–Kac / SMC weight `G_k(x^{(k-1)}, x^{(k)}) = exp(β (Φ(x') - Φ(x)))`. -/
def smcIncrementalWeight {X : Type*} (β : ℝ) (Φ : X → ℝ) (xPrev xCurr : X) : ℝ :=
  Real.exp (β * (Φ xCurr - Φ xPrev))
theorem smcIncrementalWeight_def {X : Type*} (β : ℝ) (Φ : X → ℝ) (xPrev xCurr : X) :
    smcIncrementalWeight β Φ xPrev xCurr = Real.exp (β * (Φ xCurr - Φ xPrev)) := by rfl

/-- Unnormalized SMC trajectory weight `∏_{k=0}^{N-1} G_{k+1}(x^{(k)}, x^{(k+1)})`. -/
def smcTrajectoryWeight {X : Type*} {N : ℕ} (β : ℝ) (Φ : X → ℝ) (traj : Fin (N + 1) → X) : ℝ :=
  ∏ k : Fin N, smcIncrementalWeight β Φ (traj k.castSucc) (traj k.succ)
theorem smcTrajectoryWeight_def {X : Type*} {N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (traj : Fin (N + 1) → X) :
    smcTrajectoryWeight β Φ traj =
      ∏ k : Fin N, smcIncrementalWeight β Φ (traj k.castSucc) (traj k.succ) := by rfl

/-- Telescoping identity: the product of incremental SMC weights along any trajectory collapses to
`exp(β (Φ(x^{(N)}) - Φ(x^{(0)})))`. -/
theorem smcTrajectoryWeight_eq_exp_sub {X : Type*} {N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (traj : Fin (N + 1) → X) :
    smcTrajectoryWeight β Φ traj = Real.exp (β * (Φ (traj (Fin.last N)) - Φ (traj 0))) := by
  simp only [smcTrajectoryWeight_def, smcIncrementalWeight_def, ← Real.exp_sum,
    ← Finset.mul_sum, sum_fin_sub (fun j : Fin (N + 1) ↦ Φ (traj j))]

/-- Self-normalized SMC particle weight `W^j = w^j / ∑_{m=1}^K w^m`. -/
def smcNormalizedWeight {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (trajs : Fin K → Fin (N + 1) → X) (j : Fin K) : ℝ :=
  smcTrajectoryWeight β Φ (trajs j) / ∑ m : Fin K, smcTrajectoryWeight β Φ (trajs m)
theorem smcNormalizedWeight_def {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (trajs : Fin K → Fin (N + 1) → X) (j : Fin K) :
    smcNormalizedWeight β Φ trajs j =
      smcTrajectoryWeight β Φ (trajs j) / ∑ m : Fin K, smcTrajectoryWeight β Φ (trajs m) := by rfl

/-- Initial-state cancellation: when all `K` trajectories start at a common initial state `x₀`,
the factor `exp(-β Φ(x₀))` cancels in `smcNormalizedWeight`, leaving exact terminal Boltzmann
weights `exp(β Φ(x^{(N), j})) / ∑_m exp(β Φ(x^{(N), m}))`. -/
theorem smcNormalizedWeight_eq_terminal_boltzmann {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    {trajs : Fin K → Fin (N + 1) → X} {x₀ : X} (hinit : ∀ j : Fin K, trajs j 0 = x₀)
    (j : Fin K) :
    smcNormalizedWeight β Φ trajs j =
      Real.exp (β * Φ (trajs j (Fin.last N))) /
        ∑ m : Fin K, Real.exp (β * Φ (trajs m (Fin.last N))) := by
  have hterm (m : Fin K) : smcTrajectoryWeight β Φ (trajs m) =
      Real.exp (- (β * Φ x₀)) * Real.exp (β * Φ (trajs m (Fin.last N))) := by
    rw [smcTrajectoryWeight_eq_exp_sub, hinit m, mul_sub, sub_eq_neg_add, Real.exp_add]
  simp only [smcNormalizedWeight_def, hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- Self-normalized SMC weighted terminal estimator `∑_{j=1}^K W^j f(x^{(N), j})`. -/
def smcWeightedEstimator {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (trajs : Fin K → Fin (N + 1) → X) (f : X → ℝ) : ℝ :=
  ∑ j : Fin K, smcNormalizedWeight β Φ trajs j * f (trajs j (Fin.last N))
theorem smcWeightedEstimator_def {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    (trajs : Fin K → Fin (N + 1) → X) (f : X → ℝ) :
    smcWeightedEstimator β Φ trajs f =
      ∑ j : Fin K, smcNormalizedWeight β Φ trajs j * f (trajs j (Fin.last N)) := by rfl

/-- Strong-law almost-sure consistency of the self-normalized SMC particle estimator as `K → ∞`:
under anchored initial states and pairwise independent terminal states distributed as `μ₁`, for
every bounded measurable objective `Φ` and bounded measurable test function `f`,
`smcWeightedEstimator` converges `P`-almost surely to `∫ x, f x ∂temperedTarget μ₁ β Φ`. -/
theorem tendsto_smcWeightedEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Type*} [MeasurableSpace X] {μ₁ : Measure X}
    [IsProbabilityMeasure μ₁] {Φ : X → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_bdd : ∃ B, ∀ x, |Φ x| ≤ B) (β : ℝ) (x₀ : X) {N : ℕ}
    {Xtraj : ℕ → Ω → Fin (N + 1) → X} (hinit : ∀ j, ∀ᵐ ω ∂P, Xtraj j ω 0 = x₀)
    (hterm_meas : ∀ j, Measurable (fun ω ↦ Xtraj j ω (Fin.last N)))
    (hterm_indep : Pairwise (fun i j ↦
      IndepFun (fun ω ↦ Xtraj i ω (Fin.last N)) (fun ω ↦ Xtraj j ω (Fin.last N)) P))
    (hterm_law : ∀ j, Measure.map (fun ω ↦ Xtraj j ω (Fin.last N)) P = μ₁)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto
      (fun K : ℕ ↦ smcWeightedEstimator β Φ (fun j : Fin K ↦ Xtraj j ω) f)
      atTop (𝓝 (∫ x, f x ∂temperedTarget μ₁ β Φ)) := by
  obtain ⟨B, hB⟩ := hΦ_bdd; obtain ⟨C, hC⟩ := hf_bdd
  let Xterm (j : ℕ) (ω : Ω) : X := Xtraj j ω (Fin.last N)
  let gden (x : X) : ℝ := Real.exp (β * Φ x)
  let gnum (x : X) : ℝ := Real.exp (β * Φ x) * f x
  let Yden (j : ℕ) : Ω → ℝ := gden ∘ Xterm j
  let Ynum (j : ℕ) : Ω → ℝ := gnum ∘ Xterm j
  have hgden_meas : Measurable gden := (hΦ_meas.const_mul β).exp
  have hgnum_meas : Measurable gnum := hgden_meas.mul hf_meas
  have hexp_le (x : X) : Real.exp (β * Φ x) ≤ Real.exp (|β| * |B|) :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hB x).trans (le_abs_self B)) (abs_nonneg β)))
  have hgden_int_μ₁ : Integrable gden μ₁ :=
    Integrable.of_bound hgden_meas.aestronglyMeasurable (Real.exp (|β| * |B|))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_le x)
  have hYden_int : Integrable (Yden 0) P :=
    Integrable.of_bound (hgden_meas.comp (hterm_meas 0)).aestronglyMeasurable
      (Real.exp (|β| * |B|)) (ae_of_all _ fun _ ↦ by
        dsimp only [Yden, Function.comp_apply, gden]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_le _)
  have hYnum_int : Integrable (Ynum 0) P :=
    Integrable.of_bound (hgnum_meas.comp (hterm_meas 0)).aestronglyMeasurable
      (Real.exp (|β| * |B|) * |C|) (ae_of_all _ fun _ ↦ by
        dsimp only [Ynum, Function.comp_apply, gnum]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_le _) ((hC _).trans (le_abs_self C))
          (abs_nonneg _) (Real.exp_pos _).le)
  have hident (i : ℕ) : IdentDistrib (Xterm i) (Xterm 0) P P :=
    ⟨(hterm_meas i).aemeasurable, (hterm_meas 0).aemeasurable,
      (hterm_law i).trans (hterm_law 0).symm⟩
  have hlln_num := strong_law_ae_real Ynum hYnum_int
    (fun i j hij ↦ (hterm_indep hij).comp hgnum_meas hgnum_meas)
    (fun i ↦ (hident i).comp hgnum_meas)
  have hlln_den := strong_law_ae_real Yden hYden_int
    (fun i j hij ↦ (hterm_indep hij).comp hgden_meas hgden_meas)
    (fun i ↦ (hident i).comp hgden_meas)
  have hE_den : (∫ ω, Yden 0 ω ∂P) = ∫ x, gden x ∂μ₁ := by
    rw [← hterm_law 0, integral_map (hterm_meas 0).aemeasurable hgden_meas.aestronglyMeasurable]
    rfl
  have hE_num : (∫ ω, Ynum 0 ω ∂P) = ∫ x, gnum x ∂μ₁ := by
    rw [← hterm_law 0, integral_map (hterm_meas 0).aemeasurable hgnum_meas.aestronglyMeasurable]
    rfl
  have hZ_pos : 0 < ∫ x, gden x ∂μ₁ := integral_exp_pos hgden_int_μ₁
  have htarget_eq : (∫ x, f x ∂temperedTarget μ₁ β Φ) =
      (∫ ω, Ynum 0 ω ∂P) / (∫ ω, Yden 0 ω ∂P) := by
    rw [hE_num, hE_den, temperedTarget_def, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div]; exact integral_div _ _
  filter_upwards [ae_all_iff.2 hinit, hlln_num, hlln_den] with ω hω_init hω_num hω_den
  rw [htarget_eq]
  refine (hω_num.div hω_den (hE_den ▸ hZ_pos.ne')).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK1
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hest : smcWeightedEstimator β Φ (fun j : Fin K ↦ Xtraj j ω) f =
      (∑ i ∈ Finset.range K, Ynum i ω) / (∑ i ∈ Finset.range K, Yden i ω) := by
    rw [smcWeightedEstimator_def]
    have hterm (j : Fin K) :
        smcNormalizedWeight β Φ (fun m : Fin K ↦ Xtraj m ω) j * f (Xtraj j ω (Fin.last N)) =
          Ynum j.1 ω / ∑ m : Fin K, Yden m.1 ω := by
      rw [smcNormalizedWeight_eq_terminal_boltzmann β Φ (fun m : Fin K ↦ hω_init m.1) j,
        div_mul_eq_mul_div]; rfl
    simp_rw [hterm, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Ynum i ω), Fin.sum_univ_eq_sum_range (fun i ↦ Yden i ω)]
  dsimp only [Pi.div_apply]; rw [hest, div_div_div_cancel_right₀ hKne]

/-! ### 6. Cross-Module Masked Peptide Sequence Bridge Synthesis -/

/-- Unified intended-domain synthesis on length-2 masked peptide sequences `PeptideSeq AminoAcid 2`
(441 states) with edit-graph reference rates `jumpSeqRefRates`, target net charge `cStar = 2`
(`chargeWindowObjective 2`), inverse temperature `β = 1`, and penalty `lam = 1 / 10`,
simultaneously verifying boundedness, probability path law, exact tempered terminal marginal,
closed-form level-set marginal at `v = 2` with strictly positive partition denominator, positive
initial outgoing rate, and the per-state reverse Girsanov action gauge decomposition for the Doob
control at `allMaskedSeq AminoAcid 2`. -/
theorem gdsbm_peptide_bridge_synthesis :
    let X := PeptideSeq AminoAcid 2
    let _ : MeasurableSpace X := ⊤
    let x₀ : X := allMaskedSeq AminoAcid 2
    let R0 : ℝ → X → X → ℝ := jumpSeqRefRates (fun _ ↦ 1) (fun _ _ _ _ ↦ 1 / 20)
    let Φ : X → ℝ := chargeWindowObjective 2
    let β : ℝ := 1
    let lam : ℝ := 1 / 10
    let μ₁ : Measure X := terminalLaw (jumpPathLaw R0 x₀ 1) 1
    let u₀ : X → ℝ := doobControl R0 (fun x ↦ β * Φ x) 1 0 x₀
    Fintype.card X = 441 ∧
      0 < lam ∧
      IsBoundedJumpRate R0 1 ∧
      IsProbabilityMeasure (doobPathLaw R0 (fun x ↦ β * Φ x) x₀ 1) ∧
      terminalLaw (doobPathLaw R0 (fun x ↦ β * Φ x) x₀ 1) 1 = temperedTarget μ₁ β Φ ∧
      0 < (∑ v' ∈ peptideNetChargeRange 2,
          μ₁.real {x | peptideNetCharge x = v'} * Real.exp (β * (- (v' - 2) ^ 2))) ∧
      (temperedTarget μ₁ β Φ).real {x | peptideNetCharge x = 2} =
        (μ₁.real {x | peptideNetCharge x = 2} * Real.exp (β * (- (2 - 2 : ℝ) ^ 2))) /
          ∑ v' ∈ peptideNetChargeRange 2,
            μ₁.real {x | peptideNetCharge x = v'} * Real.exp (β * (- (v' - 2) ^ 2)) ∧
      0 < totalRefRate (R0 0 x₀) ∧
      perStateReverseAction (R0 0 x₀) u₀ =
        totalRefRate (R0 0 x₀) * discreteKL (refDist (R0 0 x₀)) (controlledDist (R0 0 x₀) u₀) +
          totalRefRate (R0 0 x₀) * gaugeExcess (rateInflation (R0 0 x₀) u₀) := by
  intro X _ x₀ R0 Φ β lam μ₁ u₀
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card X = 441 := by rw [card_peptideSeq AminoAcid 2]; decide
  have hlam : 0 < lam := by norm_num [lam]
  have hR0 : IsBoundedJumpRate R0 1 :=
    isBoundedJumpRate_jumpSeqRefRates (L := 2) (V := AminoAcid) (T := 1) zero_le_one
      measurable_const (fun _ _ _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
      ⟨1, zero_le_one, fun _ _ ↦ le_rfl⟩ (fun _ _ _ _ _ ↦ by norm_num)
      (fun _ _ _ _ _ ↦ by norm_num)
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ : IsProbabilityMeasure μ₁ := instIsProbabilityMeasureTerminalLaw (jumpPathLaw R0 x₀ 1) 1
  have hu := isBoundedControl_doobControl hR0 (fun x ↦ β * Φ x)
  have hRh := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have hprob_doob := isProbabilityMeasure_jumpPathLaw hRh x₀
  have hterm_eq := terminalLaw_doobPathLaw_eq_temperedTarget hR0 β Φ x₀
  have hc_meas : Measurable (peptideNetCharge : X → ℝ) := measurable_of_countable _
  let ψ : ℝ → ℝ := fun v ↦ - (v - 2) ^ 2
  have hΦ_comp : Φ = ψ ∘ peptideNetCharge := rfl
  obtain ⟨_, hZ_pos⟩ := integral_exp_comp_eq_sum_levelSet μ₁ β hc_meas peptideNetCharge_mem_range ψ
  have hlevel := temperedTarget_levelSet_eq μ₁ β hc_meas peptideNetCharge_mem_range ψ 2
  have hν_pos : 0 < totalRefRate (R0 0 x₀) := by
    let y₁ : X := seqUnmask x₀ 0 aaLys
    have hy₁_pos : 0 < R0 0 x₀ y₁ := by
      have hval := jumpSeqRefRates_apply_update (fun _ : ℝ ↦ (1 : ℝ))
        (fun _ _ _ _ ↦ (1 / 20 : ℝ)) 0 (x := x₀) (i := 0) rfl aaLys
      change 0 < jumpSeqRefRates _ _ 0 x₀ y₁
      rw [hval]; norm_num
    exact lt_of_lt_of_le hy₁_pos (Finset.single_le_sum
      (fun y _ ↦ hR0.rate_nonneg 0 ⟨le_rfl, zero_le_one⟩ x₀ y) (Finset.mem_univ y₁))
  have hact := perStateReverseAction_eq_add_gaugeExcess
    (fun y ↦ hR0.rate_nonneg 0 ⟨le_rfl, zero_le_one⟩ x₀ y) hν_pos u₀
  exact ⟨hcard, hlam, hR0, hprob_doob, hterm_eq, hZ_pos, hΦ_comp ▸ hlevel, hν_pos, hact⟩

end Papers.arxiv_2610_31361
