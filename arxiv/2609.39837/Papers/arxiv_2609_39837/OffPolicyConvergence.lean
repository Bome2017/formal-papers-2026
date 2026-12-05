module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.OffPolicyOperatorDrift

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy TD--PMD: Markov Noise, Initial Propagation, and Expected Value-Gap Bound

Formalization of the Markov-noise bound, initial propagation
bounds,
and the main expected value-gap theorem of
Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- Markov-noise bound: `abs_integral_termF_le`,
  `abs_integral_sum_termF_le`.
- Initial propagation: `abs_termB_zero_le`, `weighted_expected_abs_termB_zero_le`.
- Main expected value-gap bound:
  `offPolicyC1`, `offPolicyC2`, `offPolicyC3`,
  `one_sub_inv_pmdContraction_mul_criticContraction_ge`,
  `two_le_inv_pmdContraction_pow_of_ceil_le`, `offPolicy_expected_value_gap_le`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex`
and `appendix.tex` §B.3.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Markov-Noise Bound (`lem:F-noise-bound`) -/

section NoiseBound
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- One-step Markov-noise expectation bound:
for $1 \le j \le k$,
$|\mathbb{E}[F_j^{(k)}(s)]| \le \frac{4 \alpha m_b (1 + \tau\gamma H_h)}{1 - \gamma} q_b^{k - j}
\frac{\kappa_b^B}{\kappa_b - \vartheta}$. -/
theorem abs_integral_termF_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) {r : S → A → ℝ} (hr : IsNormalizedReward r)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : S → PMF A) (hη : 0 < η) {α ϑ m_b κ_b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) {B : ℕ} (hB_pos : 1 ≤ B)
    (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
      (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
    {k j : ℕ} (hj : 1 ≤ j) (s : S) :
    |∫ ω, termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη (fun _ ↦ B) (expBatchWeights ϑ B) α k j ω s
        ∂(behaviorPathMeasure P π_b s₀)| ≤
      (4 * α * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
        criticContraction P π_b hErg γ α ^ (k - j) * (κ_b ^ B / (κ_b - ϑ)) := by
  let μp := behaviorPathMeasure P π_b s₀
  let Bf : ℕ → ℕ := fun _ ↦ B
  let cf := expBatchWeights ϑ B
  have hB : IsOffPolicyBatchParams Bf cf α :=
    isOffPolicyBatchParams_expBatchWeights hϑ hB_pos hα₀ hα₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hj
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁
  let u : BehaviorPath A S → S × A → ℝ := fun ω ↦
    ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω) ^
        (k - (m + 1)))ᵀ) *ᵥ
      stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω)
  let e : BehaviorPath A S → S × A → ℝ := fun ω ↦
    stochAvgError P π_b hErg r h τ γ Bf cf α π₀ hη hh hτ m ω
  let ce : BehaviorPath A S → S × A → ℝ := fun ω sa ↦
    μp[fun ω' ↦ e ω' sa | histFiltration A S Bf m] ω
  have hu_pref (sa : S × A) : ∃ F : (Fin (batchOffset Bf m + 1) → BehaviorStep A S) → ℝ,
      ∀ ω, u ω sa = F (pathPrefix (batchOffset Bf m) ω) := by
    obtain ⟨Fπ, hFπ⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη Bf cf α m
    exact ⟨fun w ↦ (((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - (m + 1)))ᵀ) *ᵥ
        stateSelectVec s πStar (Fπ w)) sa,
      fun ω ↦ by dsimp only [u]; rw [hFπ ω]⟩
  have hu_sm (sa : S × A) : StronglyMeasurable[histFiltration A S Bf m] (fun ω ↦ u ω sa) :=
    stronglyMeasurable_histFiltration_of_factors_prefix Bf m (hu_pref sa)
  have hu_prod_int (sa : S × A) : Integrable (fun ω ↦ u ω sa * e ω sa) μp := by
    obtain ⟨Fu, hFu⟩ := hu_pref sa
    obtain ⟨Fe, hFe⟩ := stochAvgError_factors_prefix P π_b hErg r h τ γ Bf cf α π₀ hη hh hτ m
    have hle : batchOffset Bf m ≤ batchOffset Bf (m + 1) := batchOffset_mono Bf (Nat.le_succ m)
    obtain ⟨Fu', hFu'⟩ := factors_prefix_of_le hle ⟨Fu, hFu⟩
    exact integrable_of_factors_prefix μp (batchOffset Bf (m + 1))
      ⟨fun w ↦ Fu' w * Fe w sa, fun ω ↦ by
        dsimp only [e]; rw [hFu' ω, congr_fun (hFe ω) sa]⟩
  have he_int (sa : S × A) : Integrable (fun ω ↦ e ω sa) μp :=
    integrable_stochAvgError μp P π_b hErg r h τ γ Bf cf α π₀ hη hh hτ m sa
  have hu_ce_int (sa : S × A) : Integrable (fun ω ↦ u ω sa * ce ω sa) μp := by
    obtain ⟨Fu, hFu⟩ := hu_pref sa
    have hbd : ∀ ω, ‖u ω sa‖ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun w : Fin (batchOffset Bf m + 1) → BehaviorStep A S ↦ ‖Fu w‖) := fun ω ↦ by
      rw [hFu ω]; exact Finset.le_sup' (fun w ↦ ‖Fu w‖) (Finset.mem_univ _)
    exact Integrable.bdd_mul integrable_condExp
      ((hu_sm sa).mono (histFiltration_le A S Bf m)).aestronglyMeasurable
      (ae_of_all _ hbd)
  have htower (sa : S × A) : ∫ ω, u ω sa * e ω sa ∂μp = ∫ ω, u ω sa * ce ω sa ∂μp := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hu_sm sa) (hu_prod_int sa) (he_int sa)
    calc ∫ ω, u ω sa * e ω sa ∂μp
        = ∫ ω, μp[fun ω' ↦ u ω' sa * e ω' sa | histFiltration A S Bf m] ω ∂μp :=
          (integral_condExp (histFiltration_le A S Bf m)).symm
      _ = ∫ ω, u ω sa * ce ω sa ∂μp := integral_congr_ae hpull
  have htermF_eq : (fun ω ↦ termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη Bf cf α k (m + 1) ω s) =
      fun ω ↦ -α * ∑ sa : S × A, u ω sa * e ω sa := by
    ext ω
    rw [termF_def, Nat.add_sub_cancel, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      ← dotProduct_transpose_mulVec]
    simp only [u, e, πStar, dotProduct, neg_mul]
  have hce_sum_int : Integrable (fun ω ↦ ∑ sa : S × A, u ω sa * ce ω sa) μp :=
    integrable_finsetSum _ fun sa _ ↦ hu_ce_int sa
  have hint_eq : ∫ ω, termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη Bf cf α k (m + 1) ω s ∂μp =
      -α * ∫ ω, (∑ sa : S × A, u ω sa * ce ω sa) ∂μp := by
    rw [htermF_eq, integral_const_mul, integral_finsetSum _ fun sa _ ↦ hu_prod_int sa,
      Finset.sum_congr rfl fun sa _ ↦ htower sa, ← integral_finsetSum _ fun sa _ ↦ hu_ce_int sa]
  rw [hint_eq, abs_mul, abs_neg, abs_of_pos hα₀]
  have hq₀ := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁
  let C_bias : ℝ := (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
    (κ_b ^ B / (κ_b - ϑ))
  have hae_bd : ∀ᵐ ω ∂μp, |∑ sa : S × A, u ω sa * ce ω sa| ≤
      2 * criticContraction P π_b hErg γ α ^ (k - (m + 1)) * C_bias := by
    filter_upwards [ae_norm_condExp_stochAvgError_le hErg s₀ hr hh hτ hγ₀ hγ₁ π₀ hη hB hmix m] with
      ω hω
    have hdot : ∑ sa : S × A, u ω sa * ce ω sa =
        dotProduct (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω))
          ((criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω) ^ (k - (m + 1))) *ᵥ
            ce ω) := by
      dsimp only [u]; rw [← dotProduct_transpose_mulVec]; rfl
    rw [hdot]
    have hmix_sum := sum_expBatchWeights_mul_pow_le hϑ hϑκ hB_pos m
    have hm_nn : 0 ≤ m_b := by
      have h0 := hmix 0 s₀
      have htv : 0 ≤ tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ 0) s₀ s')
          (behaviorStatState P π_b hErg) := tvDistVec_nonneg _ _
      simpa only [pow_zero, mul_one] using htv.trans h0
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hH := hh.mirrorBound_nonneg
    have hce_le : ‖ce ω‖ ≤ C_bias :=
      hω.trans (mul_le_mul_of_nonneg_left hmix_sum (by positivity))
    calc |dotProduct (stateSelectVec s πStar
            (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω))
            ((criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω) ^ (k - (m + 1))) *ᵥ
              ce ω)|
        ≤ l1VecNorm (stateSelectVec s πStar
            (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω)) *
            ‖(criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ π₀ η hη Bf cf α (m + 1) ω) ^ (k - (m + 1))) *ᵥ
              ce ω‖ := abs_dotProduct_le_l1VecNorm_mul_norm _ _
      _ ≤ 2 * (criticContraction P π_b hErg γ α ^ (k - (m + 1)) * ‖ce ω‖) :=
          mul_le_mul (l1VecNorm_stateSelectVec_le_two _ _ _)
            (norm_pow_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hα₀.le hα₁ _ _ _)
            (norm_nonneg _) zero_le_two
      _ ≤ 2 * (criticContraction P π_b hErg γ α ^ (k - (m + 1)) * C_bias) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hce_le (pow_nonneg hq₀ _))
            zero_le_two
      _ = 2 * criticContraction P π_b hErg γ α ^ (k - (m + 1)) * C_bias := by ring
  calc α * |∫ ω, (∑ sa : S × A, u ω sa * ce ω sa) ∂μp|
      ≤ α * ∫ ω, |∑ sa : S × A, u ω sa * ce ω sa| ∂μp :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hα₀.le
    _ ≤ α * ∫ _ω : BehaviorPath A S,
          2 * criticContraction P π_b hErg γ α ^ (k - (m + 1)) * C_bias ∂μp :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae hce_sum_int.abs (integrable_const _) hae_bd) hα₀.le
    _ = (4 * α * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
          criticContraction P π_b hErg γ α ^ (k - (m + 1)) * (κ_b ^ B / (κ_b - ϑ)) := by
        simp only [integral_const, probReal_univ, one_smul, C_bias]; ring

/-- **Bound for the Markov-noise term**:
for every $k \ge 0$ (in particular $k \ge 1$) and $s \in \mathcal{S}$,
$\left|\mathbb{E}\left[\sum_{j=1}^k F_j^{(k)}(s)\right]\right| \le
\frac{4 m_b (1 + \tau\gamma H_h)}{(1 - \gamma)^2 \widetilde{\sigma}_b}
\frac{\kappa_b^B}{\kappa_b - \vartheta}$. -/
theorem abs_integral_sum_termF_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) {r : S → A → ℝ} (hr : IsNormalizedReward r)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : S → PMF A) (hη : 0 < η) {α ϑ m_b κ_b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) {B : ℕ} (hB_pos : 1 ≤ B)
    (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
      (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
    (k : ℕ) (s : S) :
    |∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη (fun _ ↦ B) (expBatchWeights ϑ B) α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)| ≤
      (4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
          ((1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) *
        (κ_b ^ B / (κ_b - ϑ)) := by
  let μp := behaviorPathMeasure P π_b s₀
  let Bf : ℕ → ℕ := fun _ ↦ B
  let cf := expBatchWeights ϑ B
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hκ₀ : 0 ≤ κ_b := hϑ.trans hϑκ.le
  have hdiff : 0 < κ_b - ϑ := sub_pos.mpr hϑκ
  have hm_nn : 0 ≤ m_b := by
    have h0 := hmix 0 s₀
    have htv : 0 ≤ tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ 0) s₀ s')
        (behaviorStatState P π_b hErg) := tvDistVec_nonneg _ _
    simpa only [pow_zero, mul_one] using htv.trans h0
  have hsum_q : ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j) ≤
      (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ := by
    have hbij : ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j) =
        ∑ ℓ ∈ Finset.range k, criticContraction P π_b hErg γ α ^ ℓ := by
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro ℓ hℓ
        refine ⟨k - ℓ, ?_, by simp only [Finset.mem_range] at hℓ; omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hℓ ⊢; omega
      · intro _ _; rfl
    rw [hbij]
    exact sum_pow_criticContraction_le P π_b hErg hγ₀ hγ₁ hα₀ hα₁ k
  rw [integral_finsetSum _ fun j _ ↦
    integrable_termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη Bf cf α μp k j s]
  calc |∑ j ∈ Finset.Icc 1 k, ∫ ω,
          termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη Bf cf α k j ω s ∂μp|
      ≤ ∑ j ∈ Finset.Icc 1 k, |∫ ω,
          termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη Bf cf α k j ω s ∂μp| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 k, ((4 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
          (κ_b ^ B / (κ_b - ϑ)) * α) * criticContraction P π_b hErg γ α ^ (k - j) :=
        Finset.sum_le_sum fun j hj ↦
          (abs_integral_termF_le hErg s₀ hr hh hτ hγ₀ hγ₁ π₀ hη hα₀ hα₁ hϑ hϑκ hB_pos hmix
            (Finset.mem_Icc.mp hj).1 s).trans_eq (by ring)
    _ = ((4 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) * (κ_b ^ B / (κ_b - ϑ))) *
          (α * ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((4 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) * (κ_b ^ B / (κ_b - ϑ))) *
          (α * (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_q hα₀.le) (by positivity)
    _ = (4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
          ((1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) * (κ_b ^ B / (κ_b - ϑ)) := by
        field_simp [hα₀.ne', h1γ.ne', hσ.ne']

end NoiseBound

/-! ### 2. Initial Propagation and Expected Value-Gap Bound (`thm:off-policy-markov-value-gap`) -/

section MainTheorem
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

section InitialProp
variable [DecidableEq A]

/-- Pointwise initial propagation bound:
$|B_0^{(k)}(s)| \le 2 q_b^k \|Q_\tau^{\pi_0} - Q_\tau^0\|_\infty$. -/
theorem abs_termB_zero_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    |termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s| ≤
      2 * criticContraction P π_b hErg γ α ^ k *
        ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - (0 : S × A → ℝ)‖ := by
  rw [termB_def, Nat.sub_zero, stochPolicy_zero, stochCritic_zero]
  calc |dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) π₀)
          ((criticPropOp P π_b hErg γ α π₀ ^ k) *ᵥ (regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0))|
      ≤ l1VecNorm (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) π₀) *
          ‖(criticPropOp P π_b hErg γ α π₀ ^ k) *ᵥ (regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0)‖ :=
        abs_dotProduct_le_l1VecNorm_mul_norm _ _
    _ ≤ 2 * (criticContraction P π_b hErg γ α ^ k *
          ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖) :=
        mul_le_mul (l1VecNorm_stateSelectVec_le_two _ _ _)
          (norm_pow_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hα₀ hα₁ π₀ k _)
          (norm_nonneg _) zero_le_two
    _ = 2 * criticContraction P π_b hErg γ α ^ k * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖ := by
        ring

/-- Exponentially weighted initial propagation bound. -/
theorem weighted_expected_abs_termB_zero_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hrq : (pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α < 1)
    {K : ℕ} (hK : 0 < K) (s : S) :
    (((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, |termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k 0 ω s|
            ∂(behaviorPathMeasure P π_b s₀) ≤
      (2 * ((pmdContraction η τ)⁻¹ - 1) *
          (1 - ((pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α) ^ K) /
        (((pmdContraction η τ)⁻¹ ^ K - 1) *
          (1 - (pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α))) *
        ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - (0 : S × A → ℝ)‖ := by
  let μp := behaviorPathMeasure P π_b s₀
  let rInv := (pmdContraction η τ)⁻¹
  let q := criticContraction P π_b hErg γ α
  have hrInv_gt : 1 < rInv := by dsimp only [rInv]; rw [inv_pmdContraction]; nlinarith
  have hrInv_sub_pos : 0 < rInv - 1 := sub_pos.mpr hrInv_gt
  have hrInvK_sub_pos : 0 < rInv ^ K - 1 := sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hden : 0 < 1 - rInv * q := sub_pos.mpr hrq
  have hgeom : ∑ k ∈ Finset.range K, (rInv * q) ^ k = (1 - (rInv * q) ^ K) / (1 - rInv * q) := by
    have hrq' : rInv * q ≠ 1 := hrq.ne
    rw [geom_sum_eq hrq', ← neg_div_neg_eq]
    congr 1 <;> ring
  have hint_le (k : ℕ) : ∫ ω, |termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k 0 ω s| ∂μp ≤
      2 * q ^ k * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖ := by
    calc ∫ ω, |termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k 0 ω s| ∂μp
        ≤ ∫ _ω : BehaviorPath A S, 2 * q ^ k * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖ ∂μp :=
          integral_mono (integrable_termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α μp k 0 s).abs
            (integrable_const _) fun ω ↦
              abs_termB_zero_le hErg r hh hτ.le hγ₀ hγ₁ π₀ hη B c hα₀ hα₁ k ω s
      _ = 2 * q ^ k * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖ := by simp [integral_const]
  calc ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k *
          ∫ ω, |termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k 0 ω s| ∂μp
      ≤ ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K,
          (rInv * q) ^ k * (2 * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (mul_le_mul_of_nonneg_left (hint_le k)
            (pow_nonneg (zero_le_one.trans hrInv_gt.le) k)).trans_eq (by rw [mul_pow]; ring))
          (div_nonneg hrInv_sub_pos.le hrInvK_sub_pos.le)
    _ = ((rInv - 1) / (rInv ^ K - 1)) * ((1 - (rInv * q) ^ K) / (1 - rInv * q)) *
          (2 * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖) := by
        rw [← Finset.sum_mul, hgeom, mul_assoc]
    _ = (2 * (rInv - 1) * (1 - (rInv * q) ^ K) / ((rInv ^ K - 1) * (1 - rInv * q))) *
          ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - 0‖ := by
        field_simp [hrInvK_sub_pos.ne', hden.ne']

end InitialProp

/-- Optimization-error constant $C_1$ in Theorem . -/
def offPolicyC1 (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η α : ℝ) (μ : PMF S) : ℝ :=
  τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ hγ₀ hγ₁)
      (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) / (1 - γ) +
    4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
      (α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg)

lemma offPolicyC1_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η α : ℝ) (μ : PMF S) :
    offPolicyC1 P π_b hErg r hh π₀ hτ hγ₀ hγ₁ η α μ =
      τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) / (1 - γ) +
        4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
          (α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) := by
  unfold offPolicyC1; rfl

/-- Constant-stepsize tracking-bias constant $C_2$ in
Theorem . -/
def offPolicyC2 (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (lam τ γ α : ℝ) : ℝ :=
  4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 +
    2 * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) +
    2 * (1 + τ * γ * simplexMirrorBound h) *
        (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
      (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
    2 * γ * (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
        (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
      (lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg)

lemma offPolicyC2_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (lam τ γ α : ℝ) :
    offPolicyC2 P π_b hErg h π₀ lam τ γ α =
      4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 +
        2 * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) +
        2 * (1 + τ * γ * simplexMirrorBound h) *
            (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
          (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
        2 * γ * (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
            (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
          (lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg) := by
  unfold offPolicyC2; rfl

/-- Finite-batch Markov mixing-bias constant $C_3$ in
Theorem . -/
def offPolicyC3 (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (τ γ m_b : ℝ) : ℝ :=
  4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
    ((1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg)

lemma offPolicyC3_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (τ γ m_b : ℝ) :
    offPolicyC3 P π_b hErg h τ γ m_b =
      4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
        ((1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) := by
  unfold offPolicyC3; rfl

/-- Stability margin $1 - \rho^{-1} q_b \ge \frac{1}{2} \rho^{-1} \alpha (1 - \gamma)
\widetilde{\sigma}_b > 0$ under the stepsize condition of
Theorem . -/
theorem one_sub_inv_pmdContraction_mul_criticContraction_ge
    (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    {τ γ η α : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hη_le : η ≤ α * (1 - γ) * behaviorSigmaMin P π_b hErg /
      (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg))) :
    (1 / 2 : ℝ) * (pmdContraction η τ)⁻¹ * (α * (1 - γ) * behaviorSigmaMin P π_b hErg) ≤
      1 - (pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α := by
  let a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have ha_le : a ≤ 1 := by
    have h1 : α * (1 - γ) ≤ 1 := by nlinarith
    have h2 : behaviorSigmaMin P π_b hErg ≤ 1 := behaviorSigmaMin_le_one P π_b hErg
    dsimp only [a]; nlinarith
  have h2a : 0 < 2 - a := by linarith
  have hη_mul : η * τ * (2 - a) ≤ a := by
    have h := (le_div_iff₀ (mul_pos hτ h2a)).mp hη_le
    dsimp only [a]; linarith
  rw [inv_pmdContraction, criticContraction_def]
  dsimp only [a] at hη_mul ⊢
  nlinarith

/-- Implication $\rho^{-K} \ge 2$ from $K \ge \lceil \log 2 / \log(1/\rho) \rceil$ for
$K \in \mathbb{N}$ and $\eta, \tau > 0$. -/
theorem two_le_inv_pmdContraction_pow_of_ceil_le {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    {K : ℕ} (hK : ⌈Real.log 2 / Real.log (pmdContraction η τ)⁻¹⌉₊ ≤ K) :
    2 ≤ (pmdContraction η τ)⁻¹ ^ K := by
  have hrInv_gt : 1 < (pmdContraction η τ)⁻¹ := by rw [inv_pmdContraction]; nlinarith
  have hlog_pos : 0 < Real.log (pmdContraction η τ)⁻¹ := Real.log_pos hrInv_gt
  have hK_real : Real.log 2 / Real.log (pmdContraction η τ)⁻¹ ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
  have hlog_le : Real.log 2 ≤ (K : ℝ) * Real.log (pmdContraction η τ)⁻¹ :=
    (div_le_iff₀ hlog_pos).mp hK_real
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log zero_lt_two, Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans hrInv_gt)] at hexp
  exact hexp

private lemma signedCriticError_integral_five_split [DecidableEq A]
    {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b) (s₀ : S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    {α : ℝ} (hB : IsOffPolicyBatchParams B c α) (k : ℕ) (s : S) :
    ∫ ω, stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s
        ∂(behaviorPathMeasure P π_b s₀) ≤
      (∫ ω, |termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s|
        ∂(behaviorPathMeasure P π_b s₀)) +
      (∫ ω, (∑ j ∈ Finset.Icc 1 k,
        |termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|)
        ∂(behaviorPathMeasure P π_b s₀)) +
      (∫ ω, (∑ j ∈ Finset.Icc 1 k,
        |termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|)
        ∂(behaviorPathMeasure P π_b s₀)) +
      (∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)) +
      |∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)| := by
  let μp := behaviorPathMeasure P π_b s₀
  let fB := fun ω ↦ termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s
  let fCS := fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
    termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fDS := fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
    termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fES := fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
    termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fFS := fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
    termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  have hiB : Integrable fB μp :=
    integrable_termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k 0 s
  have hiC : Integrable fCS μp := integrable_finsetSum _ fun j _ ↦
    integrable_termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiD : Integrable fDS μp := integrable_finsetSum _ fun j _ ↦
    integrable_termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiE : Integrable fES μp := integrable_finsetSum _ fun j _ ↦
    integrable_termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiF : Integrable fFS μp := integrable_finsetSum _ fun j _ ↦
    integrable_termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hi12 : Integrable (fun ω ↦ fB ω + fCS ω) μp := hiB.add hiC
  have hi123 : Integrable (fun ω ↦ fB ω + fCS ω + fDS ω) μp := hi12.add hiD
  have hi1234 : Integrable (fun ω ↦ fB ω + fCS ω + fDS ω + fES ω) μp := hi123.add hiE
  have hiCA : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
      |termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|) μp :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s).abs
  have hiDA : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
      |termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|) μp :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s).abs
  have hfun : (fun ω ↦ stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) =
      fun ω ↦ fB ω + fCS ω + fDS ω + fES ω + fFS ω := by
    ext ω
    rw [five_term_pathwise_decomposition P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη hB k ω s]
    simp only [fB, fCS, fDS, fES, fFS, Finset.sum_add_distrib]; ring
  rw [hfun, integral_add hi1234 hiF, integral_add hi123 hiE, integral_add hi12 hiD,
    integral_add hiB hiC]
  have h1 : ∫ ω, fB ω ∂μp ≤ ∫ ω, |fB ω| ∂μp := integral_mono hiB hiB.abs fun _ ↦ le_abs_self _
  have h2 : ∫ ω, fCS ω ∂μp ≤ ∫ ω, (∑ j ∈ Finset.Icc 1 k,
      |termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|) ∂μp :=
    integral_mono hiC hiCA fun _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _
  have h3 : ∫ ω, fDS ω ∂μp ≤ ∫ ω, (∑ j ∈ Finset.Icc 1 k,
      |termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|) ∂μp :=
    integral_mono hiD hiDA fun _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _
  linarith [h1, h2, h3, le_abs_self (∫ ω, fFS ω ∂μp)]

private lemma weighted_const_avg_le {rInv C : ℝ} {K : ℕ} (hK : 0 < K) (hrInv : 1 < rInv)
    {f : ℕ → ℝ} (hf : ∀ k ∈ Finset.range K, f k ≤ C) :
    ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k * f k ≤ C := by
  have hrInv_sub : 0 < rInv - 1 := sub_pos.mpr hrInv
  have hrInvK_sub : 0 < rInv ^ K - 1 := sub_pos.mpr (one_lt_pow₀ hrInv hK.ne')
  have hwt : ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k = 1 := by
    rw [geom_sum_eq hrInv.ne']; field_simp [hrInv_sub.ne', hrInvK_sub.ne']
  calc ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k * f k
      ≤ ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k * C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hf k hk) (pow_nonneg (zero_le_one.trans hrInv.le) k))
          (div_nonneg hrInv_sub.le hrInvK_sub.le)
    _ = C := by rw [← Finset.sum_mul, ← mul_assoc, hwt, one_mul]

private lemma weighted_termB0_bound [DecidableEq A]
    {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b) (s₀ : S)
    {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ η α : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) (hη : 0 < η)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hη_le : η ≤ α * (1 - γ) * behaviorSigmaMin P π_b hErg /
      (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg)))
    {K : ℕ} (hK : 0 < K) (s : S) :
    (((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, |termB P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k 0 ω s|
            ∂(behaviorPathMeasure P π_b s₀) ≤
      4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
        (α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg * ((pmdContraction η τ)⁻¹ ^ K - 1)) := by
  let rInv := (pmdContraction η τ)⁻¹
  let q := criticContraction P π_b hErg γ α
  let a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hrInv_gt : 1 < rInv := by dsimp only [rInv]; rw [inv_pmdContraction]; nlinarith
  have hrInvK_sub : 0 < rInv ^ K - 1 := sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hmargin := one_sub_inv_pmdContraction_mul_criticContraction_ge P π_b hErg hτ hγ₀ hγ₁ hα₀ hα₁
    hη_le
  have hmargin_pos : 0 < 1 - rInv * q := lt_of_lt_of_le (by positivity) hmargin
  have hrq : rInv * q < 1 := sub_pos.mp hmargin_pos
  have hq₀ : 0 ≤ q := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁
  have hlow : (1 / 2 : ℝ) * a ≤ 1 - rInv * q :=
    (show (1 / 2 : ℝ) * a ≤ (1 / 2 : ℝ) * rInv * a by nlinarith).trans hmargin
  have hQ0 : ‖regPolicyQValue P r h τ hγ₀ hγ₁ π₀ - (0 : S × A → ℝ)‖ ≤
      (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
    rw [sub_zero]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun sa ↦ by
      simpa only [Real.norm_eq_abs] using abs_regPolicyQValue_le hr hh hτ.le hγ₀ hγ₁ π₀ sa
  have hnum_le : 1 - (rInv * q) ^ K ≤ 1 :=
    sub_le_self 1 (pow_nonneg (mul_nonneg (zero_le_one.trans hrInv_gt.le) hq₀) K)
  have h1 := weighted_expected_abs_termB_zero_le hErg s₀ r hh hτ hγ₀ hγ₁ π₀ hη B c hα₀.le hα₁
    hrq hK s
  have hstep1 : 2 * (rInv - 1) * (1 - (rInv * q) ^ K) / ((rInv ^ K - 1) * (1 - rInv * q)) ≤
      4 * η * τ / (a * (rInv ^ K - 1)) := by
    have hnum : 2 * (rInv - 1) * (1 - (rInv * q) ^ K) ≤ 2 * (η * τ) := by
      rw [show rInv - 1 = η * τ from inv_pmdContraction_sub_one η τ]; nlinarith [mul_pos hη hτ]
    have hdiv1 : 2 * (rInv - 1) * (1 - (rInv * q) ^ K) / ((rInv ^ K - 1) * (1 - rInv * q)) ≤
        2 * (η * τ) / ((rInv ^ K - 1) * ((1 / 2 : ℝ) * a)) :=
      (div_le_div_of_nonneg_right hnum (mul_pos hrInvK_sub hmargin_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlow hrInvK_sub.le))
    exact hdiv1.trans_eq (by field_simp [ha_pos.ne', hrInvK_sub.ne']; ring)
  exact h1.trans <| (mul_le_mul hstep1 hQ0 (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [a, rInv]; field_simp [hα₀.ne', h1γ.ne', hσ.ne', hrInvK_sub.ne'])

private lemma weighted_termE_bound [DecidableEq A]
    {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b) (s₀ : S)
    {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A}
    (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ η α : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hB : IsOffPolicyBatchParams B c α)
    (hη_le : η ≤ α * (1 - γ) * behaviorSigmaMin P π_b hErg /
      (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg)))
    {K : ℕ} (hK : 0 < K) (s : S) :
    (((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, (∑ j ∈ Finset.Icc 1 k,
            termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s)
            ∂(behaviorPathMeasure P π_b s₀) ≤
      16 * γ * η * (1 + τ * γ * simplexMirrorBound h) *
          (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
        (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) := by
  let rInv := (pmdContraction η τ)⁻¹
  let q := criticContraction P π_b hErg γ α
  let a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hα₀ : 0 < α := hB.alpha_pos
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hrInv_gt : 1 < rInv := by dsimp only [rInv]; rw [inv_pmdContraction]; nlinarith
  have hmargin := one_sub_inv_pmdContraction_mul_criticContraction_ge P π_b hErg hτ hγ₀ hγ₁ hα₀
    hB.alpha_le_one hη_le
  have hrq : rInv * q < 1 := sub_pos.mp (lt_of_lt_of_le (by positivity) hmargin)
  have hlow : (1 / 2 : ℝ) * a ≤ 1 - rInv * q :=
    (show (1 / 2 : ℝ) * a ≤ (1 / 2 : ℝ) * rInv * a by nlinarith).trans hmargin
  have hE_eq : ((rInv - 1) / (rInv ^ K - 1)) * ∑ k ∈ Finset.range K, rInv ^ k *
        ∫ ω, (∑ j ∈ Finset.Icc 1 k,
          termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s)
          ∂(behaviorPathMeasure P π_b s₀) =
      ∫ p : BehaviorPath A S × Fin K,
        (∑ j ∈ Finset.Icc 1 p.2.1,
          termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α p.2.1 j p.1 s)
        ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ) := by
    have hprod := (integral_offPolicyProdMeasure P π_b s₀ K hK hη hτ
      (f := fun ω (k : Fin K) ↦ ∑ j ∈ Finset.Icc 1 k.1,
        termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k.1 j ω s)
      (fun k ↦ integrable_finsetSum _ fun j _ ↦
        integrable_termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α _ k.1 j s)).2
    rw [hprod]
    simp_rw [kHatPMF_toReal_eq_inv_pow K hK hη hτ, mul_assoc, ← Finset.mul_sum]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ rInv ^ k *
      ∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)) K).symm
  rw [hE_eq]
  have hE1 := (le_abs_self _).trans
    (abs_weighted_expected_termE_le hErg s₀ hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB hrq hK s)
  have hlow_sq : (1 / 4 : ℝ) * a ^ 2 ≤ (1 - rInv * q) ^ 2 := by nlinarith [ha_pos]
  have hAR : (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ =
      (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) / (1 - γ) := by
    field_simp [h1γ.ne']
  have hdiv : 4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
        (lam * (1 - γ) * (1 - rInv * q) ^ 2) ≤
      4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
        (lam * (1 - γ) * ((1 / 4 : ℝ) * a ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlow_sq (by positivity))
  have hE2 : (4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
        (lam * (1 - γ) * (1 - rInv * q) ^ 2)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) ≤
      (4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
        (lam * (1 - γ) * ((1 / 4 : ℝ) * a ^ 2))) *
        ((1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) / (1 - γ)) := by
    rw [hAR]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  exact hE1.trans <| hE2.trans_eq
    (by dsimp only [a]; field_simp [hlam.ne', hα₀.ne', h1γ.ne', hσ.ne']; ring)

private lemma weighted_signedCriticError_state_le
    {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b) (s₀ : S)
    {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A}
    (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ η α ϑ m_b κ_b : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hη : 0 < η) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b)
    {B : ℕ} (hB_pos : 1 ≤ B)
    (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
      (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
    (hη_le : η ≤ α * (1 - γ) * behaviorSigmaMin P π_b hErg /
      (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg)))
    {K : ℕ} (hK : 0 < K) (s : S) :
    (((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη
            (fun _ ↦ B) (expBatchWeights ϑ B) α k ω s ∂(behaviorPathMeasure P π_b s₀) ≤
      4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
          (α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg * ((pmdContraction η τ)⁻¹ ^ K - 1)) +
        2 * γ * η * (1 + τ * γ * simplexMirrorBound h +
            τ * (1 - γ) * trajLipschitz h π₀ τ γ) ^ 2 /
          (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
        2 * η * (1 + τ * γ * simplexMirrorBound h) *
            (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
          (lam * α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) +
        16 * γ * η * (1 + τ * γ * simplexMirrorBound h) *
            (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
          (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
        4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
            ((1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg) *
          (κ_b ^ B / (κ_b - ϑ)) := by
  classical
  have hB : IsOffPolicyBatchParams (fun _ ↦ B) (expBatchWeights ϑ B) α :=
    isOffPolicyBatchParams_expBatchWeights hϑ hB_pos hα₀ hα₁
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hrInv_gt : 1 < (pmdContraction η τ)⁻¹ := by rw [inv_pmdContraction]; nlinarith
  have hrInv_sub : 0 < (pmdContraction η τ)⁻¹ - 1 := sub_pos.mpr hrInv_gt
  have hrInvK_sub : 0 < (pmdContraction η τ)⁻¹ ^ K - 1 :=
    sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hsum_le := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range K) fun k _ ↦
      mul_le_mul_of_nonneg_left
        (signedCriticError_integral_five_split hErg s₀ r hh hτ.le hγ₀ hγ₁ π₀ hη hB k s)
        (pow_nonneg (zero_le_one.trans hrInv_gt.le) k))
    (div_nonneg hrInv_sub.le hrInvK_sub.le)
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add] at hsum_le
  have hB0_bd := weighted_termB0_bound hErg s₀ hr hh hτ hγ₀ hγ₁ π₀ hη hα₀ hα₁
    (fun _ ↦ B) (expBatchWeights ϑ B) hη_le hK s
  have hC_bd := weighted_const_avg_le
    (C := 2 * γ * η * (1 + τ * γ * simplexMirrorBound h +
        τ * (1 - γ) * trajLipschitz h π₀ τ γ) ^ 2 /
      (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg)) hK hrInv_gt fun k _ ↦ by
    have hW : (2 * γ * η / (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) ^ 2 =
        2 * γ * η * (1 + τ * γ * simplexMirrorBound h +
            τ * (1 - γ) * trajLipschitz h π₀ τ γ) ^ 2 /
          (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) := by
      field_simp [hlam.ne', hα₀.ne', h1γ.ne', hσ.ne']
    exact (integral_mono (integrable_finsetSum _ fun j _ ↦
      (integrable_termC P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη (fun _ ↦ B) (expBatchWeights ϑ B)
        α (behaviorPathMeasure P π_b s₀) k j s).abs) (integrable_const _) fun ω ↦
      (sum_abs_termC_le hErg hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB k ω s).trans_eq hW).trans_eq
      (by simp [integral_const])
  have hD_bd := weighted_const_avg_le
    (C := 2 * η * (1 + τ * γ * simplexMirrorBound h) *
        (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
      (lam * α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg)) hK hrInv_gt fun k _ ↦ by
    have hW : (2 * η * (1 + τ * γ * simplexMirrorBound h) /
          (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) =
        2 * η * (1 + τ * γ * simplexMirrorBound h) *
            (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
          (lam * α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) := by
      field_simp [hlam.ne', hα₀.ne', h1γ.ne', hσ.ne']
    exact (integral_mono (integrable_finsetSum _ fun j _ ↦
      (integrable_termD P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη (fun _ ↦ B) (expBatchWeights ϑ B)
        α (behaviorPathMeasure P π_b s₀) k j s).abs) (integrable_const _) fun ω ↦
      (sum_abs_termD_le hErg hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB k ω s).trans_eq hW).trans_eq
      (by simp [integral_const])
  have hE_bd := weighted_termE_bound hErg s₀ hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB hη_le hK s
  have hF_bd := weighted_const_avg_le hK hrInv_gt fun k _ ↦
    abs_integral_sum_termF_le hErg s₀ hr hh hτ.le hγ₀ hγ₁ π₀ hη hα₀ hα₁ hϑ hϑκ hB_pos hmix k s
  linarith [hsum_le, hB0_bd, hC_bd, hD_bd, hE_bd, hF_bd]

omit [DecidableEq S] [Nonempty S] in
private lemma weighted_visitation_swap {P : S → A → PMF S} {π_b : S → PMF A} (s₀ : S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 < τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (α : ℝ) (μ : PMF S) {K : ℕ} (hK : 0 < K) :
    (((pmdContraction η τ)⁻¹ - 1) / ((1 - γ) * ((pmdContraction η τ)⁻¹ ^ K - 1))) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, (∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
            stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s)
            ∂(behaviorPathMeasure P π_b s₀) =
      (∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
        ((((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
          ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
            ∫ ω, stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s
              ∂(behaviorPathMeasure P π_b s₀))) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hrInv_gt : 1 < (pmdContraction η τ)⁻¹ := by rw [inv_pmdContraction]; nlinarith
  have hrInvK_sub : 0 < (pmdContraction η τ)⁻¹ ^ K - 1 :=
    sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hint_s (k : ℕ) :
      ∫ ω, (∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
        stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s)
        ∂(behaviorPathMeasure P π_b s₀) =
      ∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
        ∫ ω, stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s
          ∂(behaviorPathMeasure P π_b s₀) := by
    rw [integral_finsetSum _ fun s _ ↦
      (integrable_stochSignedCriticError _ P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  simp_rw [hint_s, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [h1γ.ne', hrInvK_sub.ne']

/-- **Expected value-gap bound**:
Under Assumptions , , ,
, , and
, with exponential batch weights $\vartheta \in [0, \kappa_b)$,
stepsize $0 < \eta \le \frac{\alpha (1 - \gamma) \widetilde{\sigma}_b}{\tau (2 - \alpha (1 - \gamma)
\widetilde{\sigma}_b)}$, and $K \ge \lceil \log 2 / \log(1 / \rho) \rceil$,
$\mathbb{E}[V_\tau^*(\mu) - V_\tau^{\pi_{\widehat{K}}}(\mu)] \le
\frac{C_1}{\rho^{-K} - 1} + C_2 \eta + C_3 \frac{\kappa_b^B}{\kappa_b - \vartheta}$. -/
theorem offPolicy_expected_value_gap_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) {r : S → A → ℝ} (hr : IsNormalizedReward r)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {lam : ℝ}
    (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀)
    {τ γ η α ϑ m_b κ_b : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) {B : ℕ} (hB_pos : 1 ≤ B)
    (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
      (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
    (hη_le : η ≤ α * (1 - γ) * behaviorSigmaMin P π_b hErg /
      (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg)))
    (μ : PMF S) {K : ℕ} (hK_ceil : ⌈Real.log 2 / Real.log (pmdContraction η τ)⁻¹⌉₊ ≤ K)
    (hK : 0 < K := Nat.lt_of_lt_of_le (Nat.ceil_pos.mpr
      (div_pos (Real.log_pos one_lt_two)
        (Real.log_pos (by rw [inv_pmdContraction]; nlinarith)))) hK_ceil) :
    ∫ p : BehaviorPath A S × Fin K,
        (regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ.le hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη (fun _ ↦ B) (expBatchWeights ϑ B) α
              p.2.1 p.1) μ)
        ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ) ≤
      offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ / ((pmdContraction η τ)⁻¹ ^ K - 1) +
        offPolicyC2 P π_b hErg h π₀ lam τ γ α * η +
        offPolicyC3 P π_b hErg h τ γ m_b * (κ_b ^ B / (κ_b - ϑ)) := by
  classical
  have hB : IsOffPolicyBatchParams (fun _ ↦ B) (expBatchWeights ϑ B) α :=
    isOffPolicyBatchParams_expBatchWeights hϑ hB_pos hα₀ hα₁
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hrInv_gt : 1 < (pmdContraction η τ)⁻¹ := by rw [inv_pmdContraction]; nlinarith
  have hrInvK_ge_two : 2 ≤ (pmdContraction η τ)⁻¹ ^ K :=
    two_le_inv_pmdContraction_pow_of_ceil_le hη hτ hK_ceil
  have hrInvK_sub : 0 < (pmdContraction η τ)⁻¹ ^ K - 1 := by linarith
  have hred := weighted_value_gap_reduction (P := P) (π_b := π_b) s₀ hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη
    hB μ hK
  have hterm2 : 2 * ((pmdContraction η τ)⁻¹ - 1) * (pmdContraction η τ)⁻¹ ^ (K - 1) *
      (1 + τ * simplexMirrorBound h) / ((1 - γ) ^ 2 * ((pmdContraction η τ)⁻¹ ^ K - 1)) ≤
      4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 * η := by
    have hK_eq : K = (K - 1) + 1 := by omega
    have hpow_le : (pmdContraction η τ)⁻¹ ^ (K - 1) ≤ 2 * ((pmdContraction η τ)⁻¹ ^ K - 1) := by
      have h1 : (pmdContraction η τ)⁻¹ ^ (K - 1) ≤ (pmdContraction η τ)⁻¹ ^ K := by
        conv_rhs => rw [hK_eq, pow_succ]
        nlinarith [pow_nonneg (zero_le_one.trans hrInv_gt.le) (K - 1)]
      linarith
    have hpos_m : (0 : ℝ) ≤ 1 + τ * simplexMirrorBound h := by positivity
    rw [inv_pmdContraction_sub_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hfac : 0 ≤ 2 * (η * τ) * (1 + τ * simplexMirrorBound h) * (1 - γ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow_le hfac]
  set W_tot : ℝ :=
    4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
        (α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg * ((pmdContraction η τ)⁻¹ ^ K - 1)) +
      2 * γ * η * (1 + τ * γ * simplexMirrorBound h +
          τ * (1 - γ) * trajLipschitz h π₀ τ γ) ^ 2 /
        (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
      2 * η * (1 + τ * γ * simplexMirrorBound h) *
          (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
        (lam * α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) +
      16 * γ * η * (1 + τ * γ * simplexMirrorBound h) *
          (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
        (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
      4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
          ((1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg) *
        (κ_b ^ B / (κ_b - ϑ))
  have hvis_bd : (((pmdContraction η τ)⁻¹ - 1) / ((1 - γ) * ((pmdContraction η τ)⁻¹ ^ K - 1))) *
        ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
          ∫ ω, (∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
            stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη
              (fun _ ↦ B) (expBatchWeights ϑ B) α k ω s)
            ∂(behaviorPathMeasure P π_b s₀) ≤ W_tot / (1 - γ) := by
    rw [weighted_visitation_swap s₀ r hh hτ hγ₀ hγ₁ π₀ hη (fun _ ↦ B) (expBatchWeights ϑ B) α μ hK]
    refine div_le_div_of_nonneg_right ?_ h1γ.le
    calc ∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
            ((((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
              ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
                ∫ ω, stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη
                  (fun _ ↦ B) (expBatchWeights ϑ B) α k ω s ∂(behaviorPathMeasure P π_b s₀))
        ≤ ∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal * W_tot :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (weighted_signedCriticError_state_le hErg s₀ hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hα₀ hα₁ hϑ
              hϑκ hB_pos hmix hη_le hK s)
            ENNReal.toReal_nonneg
      _ = W_tot := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have halg :
      τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) /
          ((1 - γ) * ((pmdContraction η τ)⁻¹ ^ K - 1)) +
        4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 * η +
        2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) + W_tot / (1 - γ) =
      offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ / ((pmdContraction η τ)⁻¹ ^ K - 1) +
        offPolicyC2 P π_b hErg h π₀ lam τ γ α * η +
        offPolicyC3 P π_b hErg h τ γ m_b * (κ_b ^ B / (κ_b - ϑ)) := by
    rw [offPolicyC1_def, offPolicyC2_def, offPolicyC3_def]
    have hdiff_ne : κ_b - ϑ ≠ 0 := (sub_pos.mpr hϑκ).ne'
    dsimp only [W_tot]
    field_simp [h1γ.ne', hlam.ne', hα₀.ne', hσ.ne', hrInvK_sub.ne', hdiff_ne]
    ring
  linarith [hred, hterm2, hvis_bd, halg]

end MainTheorem

end Papers.arxiv_2609_39837

end
end
