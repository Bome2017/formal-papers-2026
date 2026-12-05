module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.StateDependentExample
public import Papers.arxiv_2608_30579.SubsequenceDeBruijn

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem

Complete formalization of the main theorem (**Theorem 2.1**, `\label{th:main}`), **Remark 2.2**
(`\label{rem:comparison}`), **Remark 2.3** (`\label{rem:relative-entropy}`), and **Example 2.4**
(`\label{ex:state-dependent-noise}`) of `arXiv:2608.30579v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2608.30579».tendsto_condDiffEntropyRV_iff_exists_bot_lt`: **Theorem 2.1**
  (`\label{th:main}`), finite-entropy criterion for the entropic conditional CLT.
- `Papers.«arxiv-2608.30579».tendsto_condDiffEntropyRV_of_bot_lt_first`,
  `Papers.«arxiv-2608.30579».memLp_two_implies_condVariance_integrable`: **Remark 2.2**
  (`\label{rem:comparison}`), the $n_0 = 1$ criterion and comparison with
  $\mathrm{Var}(\xi) < \infty$.
- `Papers.«arxiv-2608.30579».condGaussianKLDivRV_normSum_le_sub_toReal`,
  `Papers.«arxiv-2608.30579».tendsto_condGaussianKLDivRV_zero`,
  `Papers.«arxiv-2608.30579».tendsto_condSetDiff_sq_zero`,
  `Papers.«arxiv-2608.30579».tendsto_diffEntropy_and_klDiv_unconditional`,
  `Papers.«arxiv-2608.30579».tendsto_klDiv_gaussianReal_zero_of_mean_zero`,
  `Papers.«arxiv-2608.30579».tendsto_diffEntropy_and_klDiv_of_indepFun`: **Remark 2.3**
  (`\label{rem:relative-entropy}`), conditional relative entropy convergence, conditional Pinsker
  total-variation convergence, and recovery of Barron's unconditional entropic CLT.
- `Papers.«arxiv-2608.30579».tendsto_condDiffEntropyRV_stateNoise`,
  `Papers.«arxiv-2608.30579».tendsto_condGaussianKLDivRV_stateNoise_zero`: **Example 2.4**
  (`\label{ex:state-dependent-noise}`), asymptotic entropy $\frac{1}{2}\log(5\pi e / 3)$ and
  vanishing conditional relative entropy for state-dependent uniform noise.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 2 (`\label{th:main}`, `\label{rem:comparison}`, `\label{rem:relative-entropy}`,
    `\label{ex:state-dependent-noise}`), lines 125–225.
  - Section 4 (`\label{sec:proof}`), Eqs. (4.1)–(4.49), lines 454–699.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2608.30579/AppendixCounterexamples.lean`
for Appendix A (`\label{A.7}` and line 764) discrepancies and their compiling counterexamples.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

section MainResults

private lemma condDiffEntropyRV_normSum_le_log {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hσ : 0 < condVarianceRV (ξ 0) (η 0) P) {n : ℕ} (hn : 1 ≤ n) :
    condDiffEntropyRV (normSum ξ n) (covarVec η n) P ≤
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P) : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have hσ_eq : condVariance (piNormSumKernel (condDistrib (ξ 0) (η 0) P) n) (νPi (P.map (η 0)) n) =
      condVarianceRV (ξ 0) (η 0) P := by
    rw [condVariance_piNormSumKernel_eq _ h2 hvar_int hn, condVarianceRV_def, condVariance_def]
  have hle := condDiffEntropy_le_log_condVariance
    (piNormSumKernel (condDistrib (ξ 0) (η 0) P) n)
    (ae_memLp_id_two_piNormSumKernel _ h2 n)
    (integrable_variance_piNormSumKernel _ h2 hvar_int hn)
    (hσ_eq ▸ hσ)
  rw [← νPi_def] at hle
  rw [hσ_eq] at hle
  rwa [condDiffEntropyRV_normSum_eq hξ hη hind hident n]

private lemma convex_superadditive_of_condDiffEntropyRV {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hσ : 0 < condVarianceRV (ξ 0) (η 0) P) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) *
        condDiffEntropyRV (normSum ξ n) (covarVec η n) P +
      (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) *
        condDiffEntropyRV (normSum ξ m) (covarVec η m) P ≤
      condDiffEntropyRV (normSum ξ (m + n)) (covarVec η (m + n)) P := by
  let h : ℕ → EReal := fun k ↦ condDiffEntropyRV (normSum ξ k) (covarVec η k) P
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  change _ * h n + _ * h m ≤ h (m + n)
  by_cases hn_bot : h n = ⊥
  · have hc_pos : (0 : EReal) < (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) :=
      EReal.coe_pos.mpr (div_pos hn_pos hmn_pos)
    rw [hn_bot, EReal.mul_bot_of_pos hc_pos, EReal.bot_add]; exact bot_le
  by_cases hm_bot : h m = ⊥
  · have hc_pos : (0 : EReal) < (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) :=
      EReal.coe_pos.mpr (div_pos hm_pos hmn_pos)
    rw [hm_bot, EReal.mul_bot_of_pos hc_pos, EReal.add_bot]; exact bot_le
  have hn_top : h n ≠ ⊤ :=
    ((condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ hn).trans_lt
      (EReal.coe_lt_top _)).ne
  have hm_top : h m ≠ ⊤ :=
    ((condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ hm).trans_lt
      (EReal.coe_lt_top _)).ne
  have hmn_top : h (m + n) ≠ ⊤ :=
    ((condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ (by omega)).trans_lt
      (EReal.coe_lt_top _)).ne
  have hsup := condDiffEntropyRV_add_superadditive hξ hη hind hident h2 hvar_int hm hn
  change ((m : ℝ) : EReal) * h m + ((n : ℝ) : EReal) * h n ≤ (((m + n : ℕ) : ℝ) : EReal) * h (m + n)
    at hsup
  by_cases hmn_bot : h (m + n) = ⊥
  · rw [hmn_bot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hmn_pos), ← EReal.coe_toReal hm_top hm_bot,
      ← EReal.coe_toReal hn_top hn_bot, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hsup
    exact absurd hsup (EReal.bot_lt_coe _).not_ge
  rw [← EReal.coe_toReal hm_top hm_bot, ← EReal.coe_toReal hn_top hn_bot,
    ← EReal.coe_toReal hmn_top hmn_bot] at hsup ⊢
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at hsup
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdiv := div_le_div_of_nonneg_right hsup hmn_pos.le
  rw [mul_div_cancel_left₀ _ hmn_pos.ne'] at hdiv
  linarith [show ((m : ℝ) * (h m).toReal + (n : ℝ) * (h n).toReal) / ((m + n : ℕ) : ℝ) =
    (n : ℝ) / ((m + n : ℕ) : ℝ) * (h n).toReal + (m : ℝ) / ((m + n : ℕ) : ℝ) * (h m).toReal by
    ring]

/-- **Theorem 2.1 (`\label{th:main}`, Finite-entropy criterion for the entropic CCLT)**:
let `((η i, ξ i))_{i ∈ ℕ}` be i.i.d. pairs with square-integrable conditional distributions
`κ y = condDistrib (ξ 0) (η 0) P y` (`a.e.`), integrable conditional variance
`σ² = 𝔼[Var(ξ 0 | η 0)]`, and `κ y ≪ volume` for `P.map (η 0)`-a.e. `y`. Then
`𝔼[h(W_n | η_n)] → (1/2) log(2πe σ²)` in `EReal` if and only if there exists `n₀ ≥ 1` such that
`⊥ < 𝔼[h(W_{n₀} | η_{n₀})]`. -/
theorem tendsto_condDiffEntropyRV_iff_exists_bot_lt {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hac : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume) :
    Tendsto (fun n : ℕ ↦ condDiffEntropyRV (normSum ξ n) (covarVec η n) P) atTop
        (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P) : ℝ) :
          EReal)) ↔
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have hσ : 0 < condVarianceRV (ξ 0) (η 0) P :=
    sigma_sq_pos_of_ae_ac (hη 0).aemeasurable h2 hvar_int hac
  constructor
  · intro hlim
    have hev_gt : ∀ᶠ n in atTop,
        ⊥ < condDiffEntropyRV (normSum ξ n) (covarVec η n) P :=
      hlim.eventually (Ioi_mem_nhds (EReal.bot_lt_coe _))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_gt
    exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩
  · rintro ⟨n₀, hn₀, hbot_n₀⟩
    set κ := condDistrib (ξ 0) (η 0) P
    set ν₀ := P.map (η 0)
    set U : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P)
    have h_ub (n : ℕ) (hn : 1 ≤ n) :
        condDiffEntropyRV (normSum ξ n) (covarVec η n) P ≤ (U : EReal) :=
      condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ hn
    have h_super (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
        (((n : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) *
            condDiffEntropyRV (normSum ξ n) (covarVec η n) P +
          (((m : ℝ) / ((m + n : ℕ) : ℝ) : ℝ) : EReal) *
            condDiffEntropyRV (normSum ξ m) (covarVec η m) P ≤
          condDiffEntropyRV (normSum ξ (m + n)) (covarVec η (m + n)) P :=
      convex_superadditive_of_condDiffEntropyRV hξ hη hind hident h2 hvar_int hσ m hm n hn
    have h_fin : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ n : ℕ, m₀ ≤ n →
        ⊥ < condDiffEntropyRV (normSum ξ n) (covarVec η n) P := by
      refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
      rcases hn.eq_or_lt with rfl | hlt
      · exact hbot_n₀
      · have hge := condDiffEntropyRV_normSum_ge hξ hη hind hident h2 hvar_int hn₀ hlt
        have hbot_add : ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P +
            ((2⁻¹ * Real.log ((n₀ : ℝ) / n) : ℝ) : EReal) := by
          have htop : condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P ≠ ⊤ :=
            ((h_ub n₀ hn₀).trans_lt (EReal.coe_lt_top U)).ne
          rw [← EReal.coe_toReal htop hbot_n₀.ne', ← EReal.coe_add]
          exact EReal.bot_lt_coe _
        exact hbot_add.trans_le hge
    let φ : ℕ → ℕ := fun m ↦ 2 ^ m * n₀
    have hφ_top : Tendsto φ atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
        have hp : m < 2 ^ m := Nat.lt_two_pow_self
        exact hm.trans (le_trans hp.le (Nat.le_mul_of_pos_right _ hn₀))⟩
    have hbot_k : ⊥ < condDiffEntropy (piNormSumKernel κ n₀) (νPi ν₀ n₀) := by
      rwa [νPi_def, ← condDiffEntropyRV_normSum_eq hξ hη hind hident n₀]
    have hφ_lim : Tendsto (fun m ↦ condDiffEntropyRV (normSum ξ (φ m)) (covarVec η (φ m)) P)
        atTop (𝓝 (U : EReal)) := by
      have hsub := tendsto_condDiffEntropy_piNormSumKernel_dyadic κ h2 hvar_int
        (by simpa [condVarianceRV_def] using hσ) hn₀ hbot_k
      refine hsub.congr fun m ↦ ?_
      rw [condDiffEntropyRV_normSum_eq hξ hη hind hident (φ m), νPi_def]
    exact (tendsto_ereal_eq_of_subseq h_ub h_super h_fin hφ_top hφ_lim).1

private lemma condDiffEntropyRV_normSum_one {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y)) :
    condDiffEntropyRV (normSum ξ 1) (covarVec η 1) P = condDiffEntropyRV (ξ 0) (η 0) P := by
  set κ := condDistrib (ξ 0) (η 0) P
  set ν₀ := P.map (η 0)
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  let e : (Fin 1 → 𝓨) ≃ᵐ 𝓨 := MeasurableEquiv.funUnique (Fin 1) 𝓨
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ ν₀) ν₀ :=
    measurePreserving_funUnique ν₀ (Fin 1)
  have hker (y : Fin 1 → 𝓨) : piNormSumKernel κ 1 y = κ (e y) := by
    rw [piNormSumKernel_apply,
      show (fun x : Fin 1 → ℝ ↦ (Real.sqrt (1 : ℕ))⁻¹ * ∑ i : Fin 1, x i) =
        fun x : Fin 1 → ℝ ↦ x 0 by ext x; simp,
      (measurePreserving_eval (fun i : Fin 1 ↦ κ (y i)) 0).map_eq]
    rfl
  rw [condDiffEntropyRV_normSum_eq hξ hη hind hident 1, condDiffEntropyRV_def,
    condDiffEntropy_def, condDiffEntropy_def]
  have hker_fun : (fun y : Fin 1 → 𝓨 ↦ diffEntropy (piNormSumKernel κ 1 y)) =
      fun y : Fin 1 → 𝓨 ↦ diffEntropy (κ (e y)) :=
    funext fun y ↦ congrArg diffEntropy (hker y)
  change erealExpect (fun y : Fin 1 → 𝓨 ↦ diffEntropy (piNormSumKernel κ 1 y))
      (Measure.pi fun _ : Fin 1 ↦ ν₀) = erealExpect (fun z : 𝓨 ↦ diffEntropy (κ z)) ν₀
  rw [hker_fun]
  have hae_m :
      AEMeasurable (fun z : 𝓨 ↦ diffEntropy (κ z)) ((Measure.pi fun _ : Fin 1 ↦ ν₀).map e) := by
    rw [hmp.map_eq]; exact aemeasurable_diffEntropy_kernel κ h2
  conv_rhs => rw [← hmp.map_eq]
  rw [erealExpect_map e.measurable.aemeasurable hae_m]

/-- **Remark 2.2 (`\label{rem:comparison}`, special case $n_0 = 1$)**:
when `⊥ < 𝔼[h(ξ_0 | η_0)]`, the finite-entropy criterion of Theorem 2.1 holds with $n_0 = 1$, so
`𝔼[h(W_n | η_n)] → (1/2) log(2πe σ²)`. -/
theorem tendsto_condDiffEntropyRV_of_bot_lt_first {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hac : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume)
    (hbot1 : ⊥ < condDiffEntropyRV (ξ 0) (η 0) P) :
    Tendsto (fun n : ℕ ↦ condDiffEntropyRV (normSum ξ n) (covarVec η n) P) atTop
      (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P) : ℝ) :
        EReal)) := by
  refine (tendsto_condDiffEntropyRV_iff_exists_bot_lt hξ hη hind hident h2 hvar_int hac).mpr
    ⟨1, le_rfl, ?_⟩
  rwa [condDiffEntropyRV_normSum_one hξ hη hind hident h2]

/-- **Remark 2.2 (`\label{rem:comparison}`, finite unconditional variance is stronger)**:
if `ξ` has finite unconditional second moment (`MemLp ξ 2 P`), then its conditional distributions
given `η` are `a.e.` square-integrable, `Var[id; condDistrib ξ η P ·]` is integrable, and
`𝔼[Var(ξ | η)] ≤ Var(ξ)`. -/
theorem memLp_two_implies_condVariance_integrable {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} {η : Ω → 𝓨}
    (hξ : Measurable ξ) (hη : Measurable η) (h2 : MemLp ξ 2 P) :
    (∀ᵐ y ∂(P.map η), MemLp id 2 (condDistrib ξ η P y)) ∧
      Integrable (fun y ↦ Var[id; condDistrib ξ η P y]) (P.map η) ∧
      condVarianceRV ξ η P ≤ Var[ξ; P] := by
  set m : ℝ := ∫ ω, ξ ω ∂P
  set κ := condDistrib ξ η P
  have hsq_P : Integrable (fun ω ↦ (ξ ω - m) ^ 2) P := (h2.sub (memLp_const m)).integrable_sq
  have hsq_comp : Integrable (fun p : 𝓨 × ℝ ↦ (p.2 - m) ^ 2) ((P.map η) ⊗ₘ κ) := by
    dsimp only [κ]
    rw [compProd_map_condDistrib hη.aemeasurable hξ.aemeasurable,
      integrable_map_measure (by fun_prop) (hη.prodMk hξ).aemeasurable]
    exact hsq_P
  rw [Measure.integrable_compProd_iff (by fun_prop)] at hsq_comp
  have h2_ae : ∀ᵐ y ∂(P.map η), MemLp id 2 (κ y) := by
    filter_upwards [hsq_comp.1] with y hy
    have hsub : MemLp (fun x : ℝ ↦ x - m) 2 (κ y) :=
      (memLp_two_iff_integrable_sq (measurable_sub_const m).aestronglyMeasurable).mpr hy
    exact (hsub.add (memLp_const m)).ae_eq
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, id]; ring)
  have hvar_le_sq : ∀ᵐ y ∂(P.map η), Var[id; κ y] ≤ ∫ x, (x - m) ^ 2 ∂(κ y) := by
    filter_upwards [h2_ae, hsq_comp.1] with y hy2 _
    set μy : ℝ := ∫ x, x ∂(κ y)
    have hshift : (fun x : ℝ ↦ (x - m) ^ 2) =
        fun x : ℝ ↦ ((x - μy) ^ 2 + (2 * (μy - m)) * (x - μy)) + (μy - m) ^ 2 := by
      ext x; ring
    have hint_id : Integrable (fun x : ℝ ↦ x) (κ y) := hy2.integrable one_le_two
    have hint1 : Integrable (fun x : ℝ ↦ (x - μy) ^ 2) (κ y) :=
      (hy2.sub (memLp_const μy)).integrable_sq
    have hint2 : Integrable (fun x : ℝ ↦ (2 * (μy - m)) * (x - μy)) (κ y) :=
      (hint_id.sub (integrable_const μy)).const_mul _
    have hint12 : Integrable (fun x : ℝ ↦ (x - μy) ^ 2 + (2 * (μy - m)) * (x - μy)) (κ y) :=
      hint1.add hint2
    have hzero2 : ∫ x : ℝ, (2 * (μy - m)) * (x - μy) ∂(κ y) = 0 := by
      rw [integral_const_mul, integral_sub hint_id (integrable_const μy),
        integral_const, probReal_univ, one_smul]
      simp [μy]
    rw [hshift, integral_add hint12 (integrable_const _), integral_add hint1 hint2,
      hzero2, add_zero, integral_const, probReal_univ, one_smul,
      variance_eq_integral measurable_id.aemeasurable]
    change ∫ x : ℝ, (x - μy) ^ 2 ∂(κ y) ≤ ∫ x : ℝ, (x - μy) ^ 2 ∂(κ y) + (μy - m) ^ 2
    linarith [sq_nonneg (μy - m)]
  have hint_sq_int : Integrable (fun y ↦ ∫ x, (x - m) ^ 2 ∂(κ y)) (P.map η) := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq_comp.2
  have hvar_int : Integrable (fun y ↦ Var[id; κ y]) (P.map η) :=
    hint_sq_int.mono' (measurable_condVariance κ).aestronglyMeasurable
      (hvar_le_sq.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (variance_nonneg _ _)]; exact hy)
  have hcond_le : condVarianceRV ξ η P ≤ Var[ξ; P] := by
    rw [condVarianceRV_def, condVariance_def]
    refine (integral_mono_ae hvar_int hint_sq_int hvar_le_sq).trans_eq ?_
    rw [← Measure.integral_compProd (f := fun p : 𝓨 × ℝ ↦ (p.2 - m) ^ 2)
        ((Measure.integrable_compProd_iff (by fun_prop)).mpr hsq_comp)]
    dsimp only [κ]
    rw [compProd_map_condDistrib hη.aemeasurable hξ.aemeasurable,
      integral_map (hη.prodMk hξ).aemeasurable (by fun_prop),
      variance_eq_integral hξ.aemeasurable]
  exact ⟨h2_ae, hvar_int, hcond_le⟩

/-- **Remark 2.3 (`\label{rem:relative-entropy}`, inequality for finite-entropy tail)**:
whenever `1 ≤ n₀ ≤ n` and `⊥ < 𝔼[h(W_{n₀} | η_{n₀})]`, the expected conditional Gaussian
relative entropy satisfies `𝔼[D(W_n | η_n)] ≤ (1/2) log(2πe σ²) - 𝔼[h(W_n | η_n)]`. -/
theorem condGaussianKLDivRV_normSum_le_sub_toReal {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hac : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn₀n : n₀ ≤ n)
    (hbot : ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P) :
    condGaussianKLDivRV (normSum ξ n) (covarVec η n) P ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P) -
        (condDiffEntropyRV (normSum ξ n) (covarVec η n) P).toReal := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (covarVec η n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_covarVec hη n).aemeasurable).mpr inferInstance
  have hn : 1 ≤ n := hn₀.trans hn₀n
  have hσ_pos : 0 < condVarianceRV (ξ 0) (η 0) P :=
    sigma_sq_pos_of_ae_ac (hη 0).aemeasurable h2 hvar_int hac
  have hσ_n : 0 < condVarianceRV (normSum ξ n) (covarVec η n) P := by
    rwa [condVarianceRV_normSum_eq hξ hη hind hident h2 hvar_int hn]
  have hbot_n : ⊥ < condDiffEntropyRV (normSum ξ n) (covarVec η n) P := by
    rcases hn₀n.eq_or_lt with rfl | hlt
    · exact hbot
    · have hge := condDiffEntropyRV_normSum_ge hξ hη hind hident h2 hvar_int hn₀ hlt
      have htop : condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P ≠ ⊤ :=
        ((condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ_pos hn₀).trans_lt
          (EReal.coe_lt_top _)).ne
      have hadd : ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P +
          ((2⁻¹ * Real.log ((n₀ : ℝ) / n) : ℝ) : EReal) := by
        rw [← EReal.coe_toReal htop hbot.ne', ← EReal.coe_add]; exact EReal.bot_lt_coe _
      exact hadd.trans_le hge
  have hle := condGaussianKLDiv_le_sub_toReal_condDiffEntropy
    (condDistrib (normSum ξ n) (covarVec η n) P)
    (ae_memLp_id_two_condDistrib_normSum hξ hη hind hident h2 n)
    (integrable_condVariance_normSum hξ hη hind hident h2 hvar_int n)
    (by simpa [condVarianceRV_def] using hσ_n)
    (by simpa [condDiffEntropyRV_def] using hbot_n)
  rw [← condGaussianKLDivRV_def, ← condVarianceRV_def, ← condDiffEntropyRV_def,
    condVarianceRV_normSum_eq hξ hη hind hident h2 hvar_int hn] at hle
  exact hle

/-- **Remark 2.3 (`\label{rem:relative-entropy}`, conditional relative entropy convergence)**:
under the finite-entropy condition `∃ n₀ ≥ 1, ⊥ < 𝔼[h(W_{n₀} | η_{n₀})]`, the expected conditional
Gaussian relative entropy vanishes: `𝔼[D(W_n | η_n)] → 0`. -/
theorem tendsto_condGaussianKLDivRV_zero {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hac : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume)
    (hbot : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P) :
    Tendsto (fun n : ℕ ↦ condGaussianKLDivRV (normSum ξ n) (covarVec η n) P) atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀, hbot_n₀⟩ := hbot
  set U : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVarianceRV (ξ 0) (η 0) P)
  have hlim := (tendsto_condDiffEntropyRV_iff_exists_bot_lt hξ hη hind hident h2 hvar_int hac).mpr
    ⟨n₀, hn₀, hbot_n₀⟩
  have hlim_toReal : Tendsto (fun n ↦ (condDiffEntropyRV (normSum ξ n) (covarVec η n) P).toReal)
      atTop (𝓝 U) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top U) (EReal.coe_ne_bot U)).comp hlim
  have hsub_zero : Tendsto (fun n ↦ U - (condDiffEntropyRV (normSum ξ n) (covarVec η n) P).toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := U)).sub hlim_toReal
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    rw [condGaussianKLDivRV_def, condGaussianKLDiv_def]
    exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) ?_ hsub_zero
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact condGaussianKLDivRV_normSum_le_sub_toReal hξ hη hind hident h2 hvar_int hac hn₀ hn hbot_n₀

/-- **Remark 2.3
(`\label{rem:relative-entropy}`, conditional Pinsker total-variation convergence)**:
for any measurable set `S : Set ℝ`, the expected squared conditional event difference against the
matched conditional Gaussian converges to `0`. -/
theorem tendsto_condSetDiff_sq_zero {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (hac : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume)
    (hbot : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n : ℕ ↦
      ∫ y : Fin n → 𝓨,
        ((condDistrib (normSum ξ n) (covarVec η n) P y).real S -
          (gaussianReal (∫ x, x ∂(condDistrib (normSum ξ n) (covarVec η n) P y))
            (Var[id; condDistrib (normSum ξ n) (covarVec η n) P y]).toNNReal).real S) ^ 2
        ∂(P.map (covarVec η n))) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  obtain ⟨n₀, hn₀, hbot_n₀⟩ := hbot
  have hσ_pos : 0 < condVarianceRV (ξ 0) (η 0) P :=
    sigma_sq_pos_of_ae_ac (hη 0).aemeasurable h2 hvar_int hac
  have hkl_zero := tendsto_condGaussianKLDivRV_zero hξ hη hind hident h2 hvar_int hac
    ⟨n₀, hn₀, hbot_n₀⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by simpa only [mul_zero] using hkl_zero.const_mul (2⁻¹ : ℝ))
  filter_upwards [eventually_ge_atTop n₀] with n hn₀n
  have hn : 1 ≤ n := hn₀.trans hn₀n
  set κn := condDistrib (normSum ξ n) (covarVec η n) P
  set νn := P.map (covarVec η n)
  have _ : IsProbabilityMeasure νn :=
    (Measure.isProbabilityMeasure_map_iff (measurable_covarVec hη n).aemeasurable).mpr inferInstance
  have h2_n := ae_memLp_id_two_condDistrib_normSum hξ hη hind hident h2 n
  have hvar_n := integrable_condVariance_normSum hξ hη hind hident h2 hvar_int n
  have hσ_n : 0 < condVariance κn νn := by
    rw [← condVarianceRV_def, condVarianceRV_normSum_eq hξ hη hind hident h2 hvar_int hn]
    exact hσ_pos
  have hbot_n : ⊥ < condDiffEntropy κn νn := by
    rw [← condDiffEntropyRV_def]
    rcases hn₀n.eq_or_lt with rfl | hlt
    · exact hbot_n₀
    · have hge := condDiffEntropyRV_normSum_ge hξ hη hind hident h2 hvar_int hn₀ hlt
      have htop : condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P ≠ ⊤ :=
        ((condDiffEntropyRV_normSum_le_log hξ hη hind hident h2 hvar_int hσ_pos hn₀).trans_lt
          (EReal.coe_lt_top _)).ne
      have hadd : ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P +
          ((2⁻¹ * Real.log ((n₀ : ℝ) / n) : ℝ) : EReal) := by
        rw [← EReal.coe_toReal htop hbot_n₀.ne', ← EReal.coe_add]; exact EReal.bot_lt_coe _
      exact hadd.trans_le hge
  have hpos_lt : ∫⁻ y, (diffEntropy (κn y)).toENNReal ∂νn < ∞ := by
    rw [show νn = νPi (P.map (η 0)) n from by
      rw [νPi_def]; exact map_covarVec_eq_pi_of_pairs hξ hη hind hident n]
    have hae_ent := (condDistrib_normSum_ae hξ hη hind hident n).mono fun y hy ↦ congrArg
      (fun μ ↦ (diffEntropy μ).toENNReal) hy
    rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n] at hae_ent
    rw [νPi_def, lintegral_congr_ae hae_ent]
    exact lintegral_diffEntropy_toENNReal_lt_top (piNormSumKernel (condDistrib (ξ 0) (η 0) P) n)
      (ae_memLp_id_two_piNormSumKernel _ h2 n)
      (integrable_variance_piNormSumKernel _ h2 hvar_int hn)
  obtain ⟨hae_fin, hint_h, _⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel κn h2_n) hpos_lt (by rwa [← condDiffEntropy_def])
  have hae_var_pos : ∀ᵐ y ∂νn, 0 < Var[id; κn y] := by
    filter_upwards [h2_n, hae_fin] with y hy ⟨hb, _⟩
    rcases (variance_nonneg id (κn y)).eq_or_lt with hv0 | hv_pos
    · exfalso; rw [diffEntropy_of_variance_id_eq_zero hy hv0.symm] at hb; exact lt_irrefl _ hb
    · exact hv_pos
  have hae_kl_ne : ∀ᵐ y ∂νn,
      klDiv (κn y) (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal) ≠ ∞ := by
    filter_upwards [h2_n, hae_fin, hae_var_pos] with y hy ⟨hb, _⟩ hv_pos
    have hpyth := diffEntropy_eq_gaussian_sub_klDiv hy hv_pos
    intro hinf; rw [hinf, EReal.coe_ennreal_top, EReal.sub_top] at hpyth; exact hb.ne hpyth.symm
  have hae_kl_eq : ∀ᵐ y ∂νn,
      (klDiv (κn y) (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal)).toReal =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κn y]) -
          (diffEntropy (κn y)).toReal := by
    filter_upwards [h2_n, hae_fin, hae_var_pos, hae_kl_ne] with y hy ⟨hb, ht⟩ hv_pos hD
    have hpyth := diffEntropy_eq_gaussian_sub_klDiv hy hv_pos
    rw [← EReal.coe_toReal ht.ne hb.ne', ← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff] at hpyth
    linarith
  have hint_kl : Integrable (fun y ↦
      (klDiv (κn y) (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal)).toReal) νn := by
    have hae_ub : ∀ᵐ y ∂νn,
        (klDiv (κn y) (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal)).toReal ≤
          2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κn νn) +
            Var[id; κn y] / condVariance κn νn - 1) - (diffEntropy (κn y)).toReal := by
      filter_upwards [hae_kl_eq, hae_var_pos] with y _ hv_pos
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hσ_n)
      rw [Real.log_div hv_pos.ne' hσ_n.ne'] at hlog1
      have hlog2 : Real.log (2 * Real.pi * Real.exp 1 * Var[id; κn y]) =
          Real.log (2 * Real.pi * Real.exp 1 * condVariance κn νn) +
            (Real.log (Var[id; κn y]) - Real.log (condVariance κn νn)) := by
        rw [Real.log_mul (by positivity) hv_pos.ne', Real.log_mul (by positivity) hσ_n.ne']; ring
      linarith
    have hint_ub : Integrable (fun y ↦
        2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κn νn) +
          Var[id; κn y] / condVariance κn νn - 1) - (diffEntropy (κn y)).toReal) νn :=
      ((((integrable_const _).add (hvar_n.div_const _)).sub (integrable_const 1)).const_mul
        2⁻¹).sub hint_h
    refine hint_ub.mono' ?_ (hae_ub.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hy)
    have hsub_ae : AEStronglyMeasurable (fun y ↦
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κn y]) -
          (diffEntropy (κn y)).toReal) νn :=
      ((Real.measurable_log.comp (measurable_const.mul
        (measurable_condVariance κn))).const_mul 2⁻¹).aestronglyMeasurable.sub
        (aemeasurable_diffEntropy_kernel κn h2_n).ereal_toReal.aestronglyMeasurable
    exact hsub_ae.congr (EventuallyEq.symm hae_kl_eq)
  have hgauss_m : Measurable (fun y : Fin n → 𝓨 ↦
      (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal).real S) := by
    have heq (y : Fin n → 𝓨) :
        (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal).real S =
          ∫ z : ℝ, S.indicator (fun _ ↦ (1 : ℝ))
            ((∫ x, x ∂(κn y)) + Real.sqrt (Var[id; κn y]) * z) ∂(gaussianReal 0 1) := by
      have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul (0 : ℝ) (1 : ℝ≥0)
        (∫ x, x ∂(κn y)) (Real.sqrt (Var[id; κn y]))
      have hv_eq : NNReal.mk ((Real.sqrt (Var[id; κn y])) ^ 2) (sq_nonneg _) * 1 =
          (Var[id; κn y]).toNNReal := by
        ext; simp [Real.sq_sqrt (variance_nonneg id (κn y)),
          Real.coe_toNNReal _ (variance_nonneg id (κn y))]
      rw [mul_zero, add_zero, hv_eq] at hmap
      rw [← hmap, Measure.real_def, Measure.map_apply (by fun_prop) hS, ← Measure.real_def,
        ← integral_indicator_one ((by fun_prop : Measurable fun z : ℝ ↦
          (∫ x, x ∂(κn y)) + Real.sqrt (Var[id; κn y]) * z) hS)]
      rfl
    simp_rw [heq]
    have hsm : StronglyMeasurable (Function.uncurry fun (y : Fin n → 𝓨) (z : ℝ) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) ((∫ x, x ∂(κn y)) + Real.sqrt (Var[id; κn y]) * z)) := by
      have hm_arg : Measurable (fun p : (Fin n → 𝓨) × ℝ ↦
          (∫ x, x ∂(κn p.1)) + Real.sqrt (Var[id; κn p.1]) * p.2) :=
        ((measurable_condMean κn).comp measurable_fst).add
          ((Real.continuous_sqrt.measurable.comp
            ((measurable_condVariance κn).comp measurable_fst)).mul measurable_snd)
      exact ((measurable_const.indicator hS).comp hm_arg).stronglyMeasurable
    exact (hsm.integral_kernel_prod_right (κ := Kernel.const (Fin n → 𝓨)
      (gaussianReal 0 1))).measurable
  have hdiff_int : Integrable (fun y : Fin n → 𝓨 ↦
      ((κn y).real S -
        (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal).real S) ^ 2) νn := by
    have hm_κ : Measurable (fun y : Fin n → 𝓨 ↦ (κn y).real S) :=
      (κn.measurable_coe hS).ennreal_toReal
    refine (integrable_const (1 : ℝ)).mono' ((hm_κ.sub hgauss_m).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have h1 : 0 ≤ (κn y).real S := measureReal_nonneg
    have h2' : (κn y).real S ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h3 : 0 ≤ (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal).real S :=
      measureReal_nonneg
    have h4 : (gaussianReal (∫ x, x ∂(κn y)) (Var[id; κn y]).toNNReal).real S ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  rw [condGaussianKLDivRV_def]
  exact condSetDiff_sq_le_half_condGaussianKLDiv κn hint_kl hae_kl_ne (fun _ ↦ S) (fun _ ↦ hS)
    hdiff_int

private lemma condDistrib_subsingleton_ae {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Subsingleton β] {P : Measure Ω} [IsProbabilityMeasure P] (b₀ : β) {X : Ω → ℝ}
    (hX : Measurable X) {f : Ω → β} (hf : Measurable f) :
    condDistrib X f P =ᵐ[P.map f] Kernel.const β (P.map X) := by
  have hjoint : P.map (fun ω ↦ (f ω, X ω)) = (P.map f) ⊗ₘ Kernel.const β (P.map X) := by
    rw [Measure.compProd_const]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply (hf.prodMk hX) (hA.prod hB), Measure.prod_prod,
      Measure.map_apply hf hA, Measure.map_apply hX hB]
    by_cases hmem : b₀ ∈ A
    · have hfa : f ⁻¹' A = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
        simpa [Subsingleton.elim (f ω) b₀] using hmem
      have hpre : (fun ω ↦ (f ω, X ω)) ⁻¹' (A ×ˢ B) = X ⁻¹' B := by
        ext ω; simp [hmem, Subsingleton.elim (f ω) b₀]
      rw [hfa, hpre, measure_univ, one_mul]
    · have hfa : f ⁻¹' A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦
        hmem (Subsingleton.elim (f ω) b₀ ▸ h)
      have hpre : (fun ω ↦ (f ω, X ω)) ⁻¹' (A ×ˢ B) = ∅ := by
        ext ω; simp [hmem, Subsingleton.elim (f ω) b₀]
      rw [hfa, hpre, measure_empty, zero_mul]
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hf hX hjoint

/-- **Remark 2.3 (`\label{rem:relative-entropy}`, unconditional Barron entropic CLT)**:
specializing Theorem 2.1 and Remark 2.3 to constant trivial covariates recovers Barron's
entropic central limit theorem (`diffEntropy (P.map (normSum ξ n)) → (1/2) log(2πe Var(ξ_0))`
and `klDiv (P.map (normSum ξ n)) 𝒩(√n 𝔼[ξ_0], Var(ξ_0)) → 0`) under standard Lean axioms. -/
theorem tendsto_diffEntropy_and_klDiv_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hident : ∀ i, P.map (ξ i) = P.map (ξ 0)) (h2 : MemLp (ξ 0) 2 P)
    (hac : P.map (ξ 0) ≪ volume)
    (hbot : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < diffEntropy (P.map (normSum ξ n₀))) :
    Tendsto (fun n : ℕ ↦ diffEntropy (P.map (normSum ξ n))) atTop
        (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[ξ 0; P]) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦
        (klDiv (P.map (normSum ξ n))
          (gaussianReal (Real.sqrt n * ∫ ω, ξ 0 ω ∂P) (Var[ξ 0; P]).toNNReal)).toReal)
        atTop (𝓝 0) := by
  let η : ℕ → Ω → Unit := fun _ _ ↦ ()
  have hη : ∀ i, Measurable (η i) := fun _ ↦ measurable_const
  have hind_pair : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P :=
    hind.comp (fun _ x ↦ ((), x)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hident_pair (i : ℕ) :
      P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)) := by
    have hmap (j : ℕ) : P.map (fun ω ↦ (η j ω, ξ j ω)) = (P.map (ξ j)).map ((), ·) := by
      conv_rhs =>
        rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ ((), x)) (hξ j)]
      rfl
    rw [hmap i, hident i, ← hmap 0]
  have hcd0 : condDistrib (ξ 0) (η 0) P =ᵐ[P.map (η 0)] Kernel.const Unit (P.map (ξ 0)) :=
    condDistrib_subsingleton_ae () (hξ 0) (hη 0)
  have h2_0_map : MemLp id 2 (P.map (ξ 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hξ 0).aemeasurable).mpr h2
  have h2_cd : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y) :=
    hcd0.mono fun _ hy ↦ hy ▸ h2_0_map
  have hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)) :=
    (integrable_const (Var[id; P.map (ξ 0)])).congr
      (hcd0.mono fun _ hy ↦ by dsimp only; rw [hy, Kernel.const_apply])
  have hac_cd : ∀ᵐ y ∂(P.map (η 0)), condDistrib (ξ 0) (η 0) P y ≪ volume :=
    hcd0.mono fun _ hy ↦ hy ▸ hac
  have hvar_eq : condVarianceRV (ξ 0) (η 0) P = Var[ξ 0; P] := by
    rw [condVarianceRV_def, condVariance_def,
      integral_congr_ae (hcd0.mono fun y hy ↦
        show Var[id; condDistrib (ξ 0) (η 0) P y] = Var[id; P.map (ξ 0)] by
          rw [hy, Kernel.const_apply]),
      integral_const, probReal_univ, one_smul, ← variance_id_map (hξ 0).aemeasurable]
  have hbot' : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P := by
    obtain ⟨n₀, hn₀, hlt⟩ := hbot
    refine ⟨n₀, hn₀, ?_⟩
    have hcd := condDistrib_subsingleton_ae (P := P) (fun _ : Fin n₀ ↦ ())
      (measurable_normSum hξ n₀) (measurable_covarVec hη n₀)
    have _ : IsProbabilityMeasure (P.map (covarVec η n₀)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_covarVec hη n₀).aemeasurable).mpr inferInstance
    rw [condDiffEntropyRV_def, condDiffEntropy_def,
      erealExpect_congr_ae (hcd.mono fun _ hy ↦ congrArg diffEntropy hy)]
    simp only [Kernel.const_apply]
    rwa [erealExpect_const]
  have hent_eq (n : ℕ) :
      condDiffEntropyRV (normSum ξ n) (covarVec η n) P = diffEntropy (P.map (normSum ξ n)) := by
    have hcd := condDistrib_subsingleton_ae (P := P) (fun _ : Fin n ↦ ())
      (measurable_normSum hξ n) (measurable_covarVec hη n)
    have _ : IsProbabilityMeasure (P.map (covarVec η n)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_covarVec hη n).aemeasurable).mpr inferInstance
    rw [condDiffEntropyRV_def, condDiffEntropy_def,
      erealExpect_congr_ae (hcd.mono fun _ hy ↦ congrArg diffEntropy hy)]
    simp only [Kernel.const_apply]
    exact erealExpect_const _ _
  have hkl_ev : (fun n : ℕ ↦ condGaussianKLDivRV (normSum ξ n) (covarVec η n) P) =ᶠ[atTop]
      fun n : ℕ ↦ (klDiv (P.map (normSum ξ n))
        (gaussianReal (Real.sqrt n * ∫ ω, ξ 0 ω ∂P) (Var[ξ 0; P]).toNNReal)).toReal := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcd := condDistrib_subsingleton_ae (P := P) (fun _ : Fin n ↦ ())
      (measurable_normSum hξ n) (measurable_covarVec hη n)
    have _ : IsProbabilityMeasure (P.map (covarVec η n)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_covarVec hη n).aemeasurable).mpr inferInstance
    have hint_ξ (i : ℕ) : Integrable (ξ i) P :=
      ((memLp_map_measure_iff aestronglyMeasurable_id (hξ i).aemeasurable).mp
        (hident i ▸ h2_0_map)).integrable one_le_two
    have hmean_i (i : ℕ) : ∫ ω, ξ i ω ∂P = ∫ ω, ξ 0 ω ∂P := by
      rw [← integral_map (hξ i).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
        hident i, integral_map (hξ 0).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    have hmean_n : ∫ x, x ∂(P.map (normSum ξ n)) = Real.sqrt n * ∫ ω, ξ 0 ω ∂P := by
      rw [integral_map (measurable_normSum hξ n).aemeasurable
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
      simp_rw [normSum_def]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_ξ i]
      simp_rw [hmean_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      rw [← mul_assoc]
      congr 1
      calc (Real.sqrt n)⁻¹ * (n : ℝ)
        _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ = Real.sqrt n := by field_simp [hn_pos.ne']
    have hvar_n : Var[id; P.map (normSum ξ n)] = Var[ξ 0; P] := by
      have heq_cond : condVarianceRV (normSum ξ n) (covarVec η n) P =
          Var[id; P.map (normSum ξ n)] := by
        rw [condVarianceRV_def, condVariance_def,
          integral_congr_ae (hcd.mono fun y hy ↦
            show Var[id; condDistrib (normSum ξ n) (covarVec η n) P y] =
                Var[id; P.map (normSum ξ n)] by
              rw [hy, Kernel.const_apply]),
          integral_const, probReal_univ, one_smul]
      rw [← heq_cond, condVarianceRV_normSum_eq hξ hη hind_pair hident_pair h2_cd hvar_int hn,
        hvar_eq]
    rw [condGaussianKLDivRV_def, condGaussianKLDiv_def,
      integral_congr_ae (hcd.mono fun y hy ↦
        show (klDiv ((condDistrib (normSum ξ n) (covarVec η n) P) y)
              (gaussianReal (∫ x, x ∂((condDistrib (normSum ξ n) (covarVec η n) P) y))
                (Var[id; (condDistrib (normSum ξ n) (covarVec η n) P) y]).toNNReal)).toReal =
            (klDiv (P.map (normSum ξ n))
              (gaussianReal (Real.sqrt n * ∫ ω, ξ 0 ω ∂P) (Var[ξ 0; P]).toNNReal)).toReal by
          rw [hy, Kernel.const_apply, hmean_n, hvar_n]),
      integral_const, probReal_univ, one_smul]
  refine ⟨?_, ?_⟩
  · have hlim := (tendsto_condDiffEntropyRV_iff_exists_bot_lt hξ hη hind_pair hident_pair h2_cd
      hvar_int hac_cd).mpr hbot'
    simp_rw [hent_eq, hvar_eq] at hlim
    exact hlim
  · have hlim := tendsto_condGaussianKLDivRV_zero hξ hη hind_pair hident_pair h2_cd hvar_int hac_cd
      hbot'
    exact hlim.congr' hkl_ev

/-- **Remark 2.3 (`\label{rem:relative-entropy}`, mean-zero Barron entropic CLT)**:
when `𝔼[ξ_0] = 0`, `tendsto_diffEntropy_and_klDiv_unconditional` gives
`klDiv (P.map (normSum ξ n)) (gaussianReal 0 (Var[ξ 0; P]).toNNReal) → 0` (Eq. (1.1)). -/
theorem tendsto_klDiv_gaussianReal_zero_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hident : ∀ i, P.map (ξ i) = P.map (ξ 0)) (h2 : MemLp (ξ 0) 2 P)
    (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hac : P.map (ξ 0) ≪ volume)
    (hbot : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < diffEntropy (P.map (normSum ξ n₀))) :
    Tendsto (fun n : ℕ ↦
      (klDiv (P.map (normSum ξ n)) (gaussianReal 0 (Var[ξ 0; P]).toNNReal)).toReal)
      atTop (𝓝 0) := by
  simpa [hmean, mul_zero] using
    (tendsto_diffEntropy_and_klDiv_unconditional hξ hind hident h2 hac hbot).2

/-- **Remark 2.3 (`\label{rem:relative-entropy}`, independent covariates specialization)**:
when `((η i, ξ i))_{i ∈ ℕ}` are i.i.d. and `ξ 0` is independent of `η 0`, the conditional
distribution `condDistrib (ξ 0) (η 0) P` is `a.e.` constant `P.map (ξ 0)` and Theorem 2.1 plus
Remark 2.3 recover `diffEntropy (P.map (normSum ξ n)) → (1/2) log(2πe Var(ξ_0))` and
`klDiv (P.map (normSum ξ n)) 𝒩(√n 𝔼[ξ_0], Var(ξ_0)) → 0`. -/
theorem tendsto_diffEntropy_and_klDiv_of_indepFun {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (hind_xy : IndepFun (η 0) (ξ 0) P) (h2 : MemLp (ξ 0) 2 P) (hac : P.map (ξ 0) ≪ volume)
    (hbot : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P) :
    Tendsto (fun n : ℕ ↦ diffEntropy (P.map (normSum ξ n))) atTop
        (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[ξ 0; P]) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦
        (klDiv (P.map (normSum ξ n))
          (gaussianReal (Real.sqrt n * ∫ ω, ξ 0 ω ∂P) (Var[ξ 0; P]).toNNReal)).toReal)
        atTop (𝓝 0) := by
  have hind_ξ : iIndepFun ξ P := hind.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hident_ξ (i : ℕ) : P.map (ξ i) = P.map (ξ 0) := by
    have hmap (j : ℕ) : P.map (ξ j) = (P.map (fun ω ↦ (η j ω, ξ j ω))).map Prod.snd := by
      rw [Measure.map_map measurable_snd ((hη j).prodMk (hξ j))]; rfl
    rw [hmap i, hident i, ← hmap 0]
  have hcd0 : condDistrib (ξ 0) (η 0) P =ᵐ[P.map (η 0)] Kernel.const 𝓨 (P.map (ξ 0)) := by
    have hjoint : P.map (fun ω ↦ (η 0 ω, ξ 0 ω)) =
        (P.map (η 0)) ⊗ₘ Kernel.const 𝓨 (P.map (ξ 0)) := by
      rw [Measure.compProd_const]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hη 0).aemeasurable (hξ 0).aemeasurable).mp
        hind_xy
    exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hη 0) (hξ 0) hjoint
  have hbot_uncond : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ⊥ < diffEntropy (P.map (normSum ξ n₀)) := by
    obtain ⟨n₀, hn₀, hlt⟩ := hbot
    refine ⟨n₀, hn₀, ?_⟩
    have _ : IsProbabilityMeasure (P.map (η 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
    have hpi_eq (y : Fin n₀ → 𝓨)
        (hy : ∀ i : Fin n₀, condDistrib (ξ 0) (η 0) P (y i) = P.map (ξ 0)) :
        piNormSumKernel (condDistrib (ξ 0) (η 0) P) n₀ y = P.map (normSum ξ n₀) := by
      rw [piNormSumKernel_apply,
        show (Measure.pi fun i : Fin n₀ ↦ condDistrib (ξ 0) (η 0) P (y i)) =
          Measure.pi fun _ : Fin n₀ ↦ P.map (ξ 0) from congrArg Measure.pi (funext hy)]
      have hmap_fin : P.map (fun ω (i : Fin n₀) ↦ ξ i.1 ω) =
          Measure.pi fun _ : Fin n₀ ↦ P.map (ξ 0) :=
        ((hind_ξ.precomp Fin.val_injective).map_fun_eq_pi_map
          (fun i : Fin n₀ ↦ (hξ i.1).aemeasurable)).trans (by simp_rw [hident_ξ])
      rw [← hmap_fin,
        Measure.map_map
          (by fun_prop : Measurable fun x : Fin n₀ → ℝ ↦ (Real.sqrt n₀)⁻¹ * ∑ i : Fin n₀, x i)
          (measurable_pi_iff.mpr fun i : Fin n₀ ↦ hξ i.1)]
      congr 1; ext ω; simp only [Function.comp_apply, normSum_def]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ξ k ω) n₀]
    have hae_pi : (fun y : Fin n₀ → 𝓨 ↦
          diffEntropy (piNormSumKernel (condDistrib (ξ 0) (η 0) P) n₀ y)) =ᵐ[
            Measure.pi fun _ : Fin n₀ ↦ P.map (η 0)]
        fun _ ↦ diffEntropy (P.map (normSum ξ n₀)) := by
      have hae_coord : ∀ᵐ y ∂(Measure.pi fun _ : Fin n₀ ↦ P.map (η 0)),
          ∀ i : Fin n₀, condDistrib (ξ 0) (η 0) P (y i) = P.map (ξ 0) :=
        ae_all_iff.mpr fun i ↦
          (measurePreserving_eval (fun _ : Fin n₀ ↦ P.map (η 0)) i).quasiMeasurePreserving.ae hcd0
      filter_upwards [hae_coord] with y hy; rw [hpi_eq y hy]
    rw [condDiffEntropyRV_normSum_eq hξ hη hind hident n₀, condDiffEntropy_def,
      erealExpect_congr_ae hae_pi, erealExpect_const] at hlt
    exact hlt
  exact tendsto_diffEntropy_and_klDiv_unconditional hξ hind_ξ hident_ξ h2 hac hbot_uncond

/-- **Example 2.4 (`\label{ex:state-dependent-noise}`, entropic CCLT for state-dependent noise)**:
for `η_i ~ Bernoulli(1/2)` and `ξ_i | (η_i = 0) ~ Unif(-1, 1)`, `ξ_i | (η_i = 1) ~ Unif(-2, 2)`,
`𝔼[h(W_n | η_n)] → (1/2) log(5πe / 3)`. -/
theorem tendsto_condDiffEntropyRV_stateNoise :
    Tendsto (fun n : ℕ ↦
      condDiffEntropyRV (normSum stateNoiseXi n) (covarVec stateNoiseEta n) stateNoiseProb)
      atTop (𝓝 ((2⁻¹ * Real.log (5 * Real.pi * Real.exp 1 / 3) : ℝ) : EReal)) := by
  have hξ : ∀ i, Measurable (stateNoiseXi i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hη : ∀ i, Measurable (stateNoiseEta i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hind : iIndepFun (fun i ω ↦ (stateNoiseEta i ω, stateNoiseXi i ω)) stateNoiseProb :=
    iIndepFun_stateNoise.comp (fun _ ↦ Prod.swap) (fun _ ↦ measurable_swap)
  have hident (i : ℕ) :
      stateNoiseProb.map (fun ω ↦ (stateNoiseEta i ω, stateNoiseXi i ω)) =
        stateNoiseProb.map (fun ω ↦ (stateNoiseEta 0 ω, stateNoiseXi 0 ω)) := by
    have hmap (j : ℕ) :
        stateNoiseProb.map (fun ω ↦ (stateNoiseEta j ω, stateNoiseXi j ω)) =
          (stateNoiseProb.map (fun ω ↦ (stateNoiseXi j ω, stateNoiseEta j ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap ((hξ j).prodMk (hη j))]; rfl
    rw [hmap i, map_stateNoise_eq i, ← hmap 0]
  have h2 : ∀ᵐ y ∂(stateNoiseProb.map (stateNoiseEta 0)),
      MemLp id 2 (condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y) :=
    condDistrib_stateNoise_ae.mono fun y hy ↦ hy ▸ memLp_id_two_stateNoiseKernel y
  have hvar_int : Integrable (fun y ↦
      Var[id; condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y])
      (stateNoiseProb.map (stateNoiseEta 0)) := by
    have _ : IsFiniteMeasure (stateNoiseProb.map (stateNoiseEta 0)) := inferInstance
    exact .of_finite
  have hac : ∀ᵐ y ∂(stateNoiseProb.map (stateNoiseEta 0)),
      condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y ≪ volume :=
    condDistrib_stateNoise_ae.mono fun y hy ↦ hy ▸ stateNoiseKernel_absolutelyContinuous y
  have hlim := tendsto_condDiffEntropyRV_of_bot_lt_first hξ hη hind hident h2 hvar_int hac
    bot_lt_condDiffEntropyRV_stateNoise
  rw [condVarianceRV_stateNoise] at hlim
  rwa [show 2 * Real.pi * Real.exp 1 * (5 / 6 : ℝ) = 5 * Real.pi * Real.exp 1 / 3 by ring] at hlim

/-- **Example 2.4 (`\label{ex:state-dependent-noise}`, vanishing conditional relative entropy)**:
for the state-dependent uniform noise sequence, `𝔼[D(W_n | η_n)] → 0`. -/
theorem tendsto_condGaussianKLDivRV_stateNoise_zero :
    Tendsto (fun n : ℕ ↦
      condGaussianKLDivRV (normSum stateNoiseXi n) (covarVec stateNoiseEta n) stateNoiseProb)
      atTop (𝓝 0) := by
  have hξ : ∀ i, Measurable (stateNoiseXi i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hη : ∀ i, Measurable (stateNoiseEta i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hind : iIndepFun (fun i ω ↦ (stateNoiseEta i ω, stateNoiseXi i ω)) stateNoiseProb :=
    iIndepFun_stateNoise.comp (fun _ ↦ Prod.swap) (fun _ ↦ measurable_swap)
  have hident (i : ℕ) :
      stateNoiseProb.map (fun ω ↦ (stateNoiseEta i ω, stateNoiseXi i ω)) =
        stateNoiseProb.map (fun ω ↦ (stateNoiseEta 0 ω, stateNoiseXi 0 ω)) := by
    have hmap (j : ℕ) :
        stateNoiseProb.map (fun ω ↦ (stateNoiseEta j ω, stateNoiseXi j ω)) =
          (stateNoiseProb.map (fun ω ↦ (stateNoiseXi j ω, stateNoiseEta j ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap ((hξ j).prodMk (hη j))]; rfl
    rw [hmap i, map_stateNoise_eq i, ← hmap 0]
  have h2 : ∀ᵐ y ∂(stateNoiseProb.map (stateNoiseEta 0)),
      MemLp id 2 (condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y) :=
    condDistrib_stateNoise_ae.mono fun y hy ↦ hy ▸ memLp_id_two_stateNoiseKernel y
  have hvar_int : Integrable (fun y ↦
      Var[id; condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y])
      (stateNoiseProb.map (stateNoiseEta 0)) := by
    have _ : IsFiniteMeasure (stateNoiseProb.map (stateNoiseEta 0)) := inferInstance
    exact .of_finite
  have hac : ∀ᵐ y ∂(stateNoiseProb.map (stateNoiseEta 0)),
      condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb y ≪ volume :=
    condDistrib_stateNoise_ae.mono fun y hy ↦ hy ▸ stateNoiseKernel_absolutelyContinuous y
  have hbot1 : ⊥ < condDiffEntropyRV (normSum stateNoiseXi 1) (covarVec stateNoiseEta 1)
      stateNoiseProb := by
    rw [condDiffEntropyRV_normSum_one hξ hη hind hident h2]
    exact bot_lt_condDiffEntropyRV_stateNoise
  exact tendsto_condGaussianKLDivRV_zero hξ hη hind hident h2 hvar_int hac ⟨1, le_rfl, hbot1⟩

end MainResults

end Papers.arxiv_2608_30579
