module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Papers.arxiv_2608_10491.CompanionSpectral
public import Papers.arxiv_2608_10491.StochasticProcess
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bot-Augmented Opinion Dynamics, Single-Bot Thresholds, and Multi-Bot Cancellation

Formalization of the bot-augmented stochastic opinion process, global equilibrium convergence,
exact perturbation identities, single-bot threshold conditions, and multi-bot cancellation and rank
characterizations (`arXiv:2608.10491`), proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`sec:bots`):
* `\label{eqn:ratio_X_bots}`, `\label{eqn:C_bots}`:
  `BotNetwork.externalDrift`, `botIndividualPMF`, `botOpinionMeasure`, `botOpinionBelief`,
  `botOpinionBelief_post`, `botFixedPt_spec`, `botFixedPt_unique`, `tendsto_botOpinionBelief`.
* `\label{eqn:Y_limit_calc_two}`,
  `\label{eqn:multi_bots_proof}`:
  `one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo`, `botFixedPt_sub_homoFixedPt`,
  `botFixedPt_sub_eq_comparison_sum`, `oneBot_fixedPt_sub_eq_matrix_eqn`,
  `oneBot_fixedPt_sub_homoFixedPt`, `tendsto_botOpinionBelief_sub_opinionBelief`.
* `\label{thm:lower_bound_one_bot}`, `\label{eqn:eta_equals_fixedpt}`:
  `inv_one_sub_smul_regMatrix_mulVec_botCol_pos_iff`, `everyNodeReachesBot_of_isIrreducible`,
  `oneBot_fixedPt_gt_iff`, `oneBot_fixedPt_lt_iff`, `oneBot_fixedPt_ge_and_exists_gt_of_gt`,
  `oneBot_fixedPt_eq_iff`.
* `\label{thm:multi_bots}`, `\label{rem:bot_cancellation}`:
  `multiBot_fixedPt_eq_iff`, `exists_opposing_bots_of_cancellation`,
  `exists_nontrivial_cancellation_iff_rank_lt`,
  `exists_nontrivial_cancellation_iff_not_linearIndependent`,
  `cancellation_trivial_of_isUnit_botMatrix`.

## Formalization Notes

See `README.md#formalization-notes` regarding the reachability hypothesis `EveryNodeReachesBot`
required for strict entrywise shift in the single-bot threshold theorem when `G.regMatrix` is
reducible.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix BigOperators Topology

namespace Papers.arxiv_2608_10491

/-! ### 1. Bot-augmented stochastic process and global convergence -/

/-- Constant external drift `i ↦ ∑ k, G.botMatrix i k * G.strength k` exerted by bots. -/
@[expose] def BotNetwork.externalDrift {N K : ℕ} (G : BotNetwork N K) : Fin N → ℝ :=
  fun i ↦ ∑ k, G.botMatrix i k * G.strength k

theorem BotNetwork.externalDrift_def {N K : ℕ} (G : BotNetwork N K) :
    G.externalDrift = fun i ↦ ∑ k, G.botMatrix i k * G.strength k := rfl

@[simp, grind =]
theorem BotNetwork.externalDrift_apply {N K : ℕ} (G : BotNetwork N K) (i : Fin N) :
    G.externalDrift i = ∑ k, G.botMatrix i k * G.strength k := rfl

/-- In a stochastic bot network, `G.regMatrix` is row-substochastic. -/
theorem IsStochasticBotNetwork.regMatrix_isRowSubstochastic {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) : G.regMatrix.IsRowSubstochastic := by
  obtain ⟨hreg, hbot, hrow, _⟩ := (isStochasticBotNetwork_def G).mp hG
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨hreg, fun i ↦ ?_⟩
  have hbot_nn : 0 ≤ ∑ k : Fin K, G.botMatrix i k := Finset.sum_nonneg fun k _ ↦ hbot i k
  linarith [hrow i]

/-- External bot drift is entrywise nonnegative in a stochastic bot network. -/
theorem IsStochasticBotNetwork.externalDrift_nonneg {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (i : Fin N) : 0 ≤ G.externalDrift i := by
  obtain ⟨_, hbot, _, hstr⟩ := (isStochasticBotNetwork_def G).mp hG
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hbot i k) (hstr k).1.le

/-- Regular row sum plus external bot drift is at most `1` in a stochastic bot network. -/
theorem IsStochasticBotNetwork.rowSum_add_externalDrift_le_one {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (i : Fin N) :
    ∑ j, G.regMatrix i j + G.externalDrift i ≤ 1 := by
  obtain ⟨_, hbot, hrow, hstr⟩ := (isStochasticBotNetwork_def G).mp hG
  have hle : ∑ k, G.botMatrix i k * G.strength k ≤ ∑ k, G.botMatrix i k :=
    Finset.sum_le_sum fun k _ ↦ by simpa using mul_le_mul_of_nonneg_left (hstr k).2 (hbot i k)
  rw [BotNetwork.externalDrift_apply]; linarith [hrow i]

/-- Independent Bernoulli PMF governing stubborn bot opinions: bot `k` expresses `true` (`1`) with
constant probability `G.strength k`. -/
@[expose] noncomputable def botIndividualPMF {N K : ℕ} (G : BotNetwork N K)
    (hG : IsStochasticBotNetwork G) : PMF (Fin K → Bool) :=
  piBernoulliPMF G.strength fun k ↦
    ⟨(((isStochasticBotNetwork_def G).mp hG).2.2.2 k).1.le,
      (((isStochasticBotNetwork_def G).mp hG).2.2.2 k).2⟩

theorem botIndividualPMF_def {N K : ℕ} (G : BotNetwork N K) (hG : IsStochasticBotNetwork G) :
    botIndividualPMF G hG = piBernoulliPMF G.strength fun k ↦
      ⟨(((isStochasticBotNetwork_def G).mp hG).2.2.2 k).1.le,
        (((isStochasticBotNetwork_def G).mp hG).2.2.2 k).2⟩ := rfl

@[simp, grind =]
theorem botIndividualPMF_apply {N K : ℕ} (G : BotNetwork N K) (hG : IsStochasticBotNetwork G)
    (b : Fin K → Bool) :
    botIndividualPMF G hG b =
      ∏ k : Fin K, ENNReal.ofReal (if b k then G.strength k else 1 - G.strength k) := rfl

/-- Marginal probability that bot `k` expresses `true` equals `ENNReal.ofReal (G.strength k)`. -/
theorem botIndividualPMF_toMeasure_setOf_true {N K : ℕ} (G : BotNetwork N K)
    (hG : IsStochasticBotNetwork G) (k : Fin K) :
    (botIndividualPMF G hG).toMeasure {b : Fin K → Bool | b k = true} =
      ENNReal.ofReal (G.strength k) :=
  piBernoulliPMF_toMeasure_setOf_true G.strength _ k

/-- Marginal probability that bot `k` expresses `false` equals
`ENNReal.ofReal (1 - G.strength k)`. -/
theorem botIndividualPMF_toMeasure_setOf_false {N K : ℕ} (G : BotNetwork N K)
    (hG : IsStochasticBotNetwork G) (k : Fin K) :
    (botIndividualPMF G hG).toMeasure {b : Fin K → Bool | b k = false} =
      ENNReal.ofReal (1 - G.strength k) := by
  have hstr := ((isStochasticBotNetwork_def G).mp hG).2.2.2 k
  have hcompl : {b : Fin K → Bool | b k = false} = {b : Fin K → Bool | b k = true}ᶜ := by
    ext b; simp
  rw [hcompl, prob_compl_eq_one_sub .of_discrete, botIndividualPMF_toMeasure_setOf_true,
    ENNReal.ofReal_sub _ hstr.1.le, ENNReal.ofReal_one]

/-- Effective drift for `(G.regMatrix, G.externalDrift, c₁)` equals `G.botForcing c₁`. -/
@[simp]
theorem effectiveDrift_bot_eq_botForcing {N K : ℕ} (G : BotNetwork N K) (c₁ : ℝ) :
    effectiveDrift G.regMatrix G.externalDrift (fun _ ↦ c₁) = G.botForcing c₁ := by
  ext i; rw [effectiveDrift_apply, BotNetwork.externalDrift_apply, BotNetwork.botForcing_apply]

private lemma tendsto_forcedBelief_homo {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : IsPreActivationFeasible S.activationTime S.memorySize c₁ c₂) :
    Tendsto (fun t ↦ forcedBelief hS hS_nn hb_nn hrow hX₀
        (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
        (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1) t)
      atTop
      (𝓝 (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (S.memorySize : ℝ)) • S_mat)⁻¹ *ᵥ
        effectiveDrift S_mat b (fun _ ↦ c₁))) := by
  have hhomo := ((isPreActivationFeasible_def _ _ _ _).mp hpre).1
  have hc₂ : |c₂| * S.memorySize < 1 := ((isHomogeneousFeasible_def _ _ _).mp hhomo).2.2
  have hsto : S_mat.IsRowSubstochastic :=
    Matrix.isRowSubstochastic_iff.mpr ⟨hS_nn, fun i ↦ by linarith [hrow i, hb_nn i]⟩
  have hrec : ∀ t, S.activationTime + 1 ≤ t →
      beliefBlockVec hS hS_nn hb_nn hrow hX₀
          (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
          (fun _ ↦ hhomo) (t + 1) =
        blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix (fun _ ↦ c₂) S_mat)
            (memoryDepth S)) *ᵥ
          beliefBlockVec hS hS_nn hb_nn hrow hX₀
            (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
            (fun _ ↦ hhomo) t +
          headBlockVec (effectiveDrift S_mat b (fun _ ↦ c₁)) := fun t ht ↦ by
    rw [← repairedCompanion_def]; exact beliefBlockVec_recurrence hS hS_nn hb_nn hrow hX₀ _ _ ht
  have htend := tendsto_blockCompanion_affine_from _
    (sum_abs_shiftedBlockCoeffs_lt_one hS hsto (c₂ := fun _ ↦ c₂) (fun _ ↦ hc₂)) hrec
  rw [sum_shiftedBlockCoeffs_eq hS, nonHomoCoeffMatrix_const, homoCoeffMatrix_def, smul_smul,
    mul_comm] at htend
  have hcont : Continuous
      (fun x : (Fin (memoryDepth S + 1) × Fin N) → ℝ ↦ fun i : Fin N ↦ x (0, i)) :=
    continuous_pi fun i ↦ continuous_apply (0, i)
  exact ((hcont.tendsto _).comp htend).congr fun _ ↦ by ext _; rfl

section BotProcess

variable {N K : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S) {G : BotNetwork N K}
  (hG : IsStochasticBotNetwork G) {c₁ c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
  (hpre : IsPreActivationFeasible S.activationTime S.memorySize c₁ c₂)

/-- Canonical Ionescu–Tulcea path measure on `ℕ → (Fin N → Bool)` for regular agents in a
homogeneous bot-augmented network `G`. -/
@[expose] noncomputable def botOpinionMeasure : Measure (ℕ → (Fin N → Bool)) :=
  forcedOpinionMeasure hS (S_mat := G.regMatrix) (b := G.externalDrift)
    (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂)
    ((isStochasticBotNetwork_def G).mp hG).1 hG.externalDrift_nonneg
    hG.rowSum_add_externalDrift_le_one hX₀
    (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
    (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1)

theorem botOpinionMeasure_def :
    botOpinionMeasure hS hG hX₀ hpre =
      forcedOpinionMeasure hS (S_mat := G.regMatrix) (b := G.externalDrift)
        (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂)
        ((isStochasticBotNetwork_def G).mp hG).1 hG.externalDrift_nonneg
        hG.rowSum_add_externalDrift_le_one hX₀
        (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
        (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1) := rfl

noncomputable instance instIsProbabilityMeasureBotOpinionMeasure :
    IsProbabilityMeasure (botOpinionMeasure hS hG hX₀ hpre) :=
  instIsProbabilityMeasureForcedOpinionMeasure hS _ _ _ hX₀ _ _

/-- Marginal belief `P_i^{(B)}(t) = ℙ(Z_{i, t}^{(B)} = 1)` of regular agent `i` at time `t` in the
bot-augmented opinion process. -/
@[expose] noncomputable def botOpinionBelief (t : ℕ) (i : Fin N) : ℝ :=
  (botOpinionMeasure hS hG hX₀ hpre).real {ω | ω t i = true}

theorem botOpinionBelief_def (t : ℕ) (i : Fin N) :
    botOpinionBelief hS hG hX₀ hpre t i =
      (botOpinionMeasure hS hG hX₀ hpre).real {ω | ω t i = true} := rfl

/-- Identification of `botOpinionBelief` with `forcedBelief`. -/
theorem botOpinionBelief_eq_forcedBelief (t : ℕ) (i : Fin N) :
    botOpinionBelief hS hG hX₀ hpre t i =
      forcedBelief hS (S_mat := G.regMatrix) (b := G.externalDrift)
        (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂)
        ((isStochasticBotNetwork_def G).mp hG).1 hG.externalDrift_nonneg
        hG.rowSum_add_externalDrift_le_one hX₀
        (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
        (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1) t i := rfl

/-- Post-activation delayed linear belief recursion for regular agents in the bot-augmented
opinion dynamics process (`t ≥ S.activationTime + 2`). -/
theorem botOpinionBelief_post {t : ℕ} (ht : S.activationTime + 2 ≤ t) (i : Fin N) :
    botOpinionBelief hS hG hX₀ hpre t i =
      c₁ * ∑ j : Fin N, G.regMatrix i j +
        ∑ k : Fin K, G.botMatrix i k * G.strength k +
        c₂ * ∑ j : Fin N, G.regMatrix i j *
          ∑ k ∈ delayOffsets S j i, botOpinionBelief hS hG hX₀ hpre (t - 1 - k) j := by
  have h := forcedBelief_post hS ((isStochasticBotNetwork_def G).mp hG).1
    hG.externalDrift_nonneg hG.rowSum_add_externalDrift_le_one hX₀
    (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
    (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1) ht i
  rw [effectiveDrift_apply, BotNetwork.externalDrift_apply] at h
  exact h

/-- **Global convergence of bot-augmented beliefs**: `botOpinionBelief hS hG hX₀ hpre t` converges
as `t → ∞` to `G.fixedPt S.memorySize c₁ c₂`. -/
theorem tendsto_botOpinionBelief :
    Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t) atTop
      (𝓝 (G.fixedPt S.memorySize c₁ c₂)) := by
  have ht := tendsto_forcedBelief_homo hS ((isStochasticBotNetwork_def G).mp hG).1
    hG.externalDrift_nonneg hG.rowSum_add_externalDrift_le_one hX₀ hpre
  rwa [effectiveDrift_bot_eq_botForcing, ← BotNetwork.fixedPt_def] at ht

/-- Componentwise global convergence of each regular agent's belief `P_i^{(B)}(t)` to
`G.fixedPt S.memorySize c₁ c₂ i`. -/
theorem tendsto_botOpinionBelief_apply (i : Fin N) :
    Tendsto (fun t ↦ botOpinionBelief hS hG hX₀ hpre t i) atTop
      (𝓝 (G.fixedPt S.memorySize c₁ c₂ i)) :=
  (tendsto_pi_nhds.mp (tendsto_botOpinionBelief hS hG hX₀ hpre)) i

end BotProcess

/-- `G.fixedPt M c₁ c₂` solves `P = (c₂ * M) • G.regMatrix *ᵥ P + G.botForcing c₁`. -/
theorem botFixedPt_spec {N K : ℕ} {G : BotNetwork N K} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ =
      (c₂ * (M : ℝ)) • G.regMatrix *ᵥ G.fixedPt M c₁ c₂ + G.botForcing c₁ := by
  have hunit := isUnit_one_sub_smul_rowSubstochastic M hG.regMatrix_isRowSubstochastic hc₂
  have hmul : ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix) *ᵥ
      G.fixedPt M c₁ c₂ = G.botForcing c₁ := by
    rw [BotNetwork.fixedPt_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  ext i
  have hi := congrFun hmul i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply] at hi
  rw [Pi.add_apply]; linarith

/-- Uniqueness of the fixed point solving `P = (c₂ * M) • G.regMatrix *ᵥ P + G.botForcing c₁`. -/
theorem botFixedPt_unique {N K : ℕ} {G : BotNetwork N K} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) {P : Fin N → ℝ}
    (hP : P = (c₂ * (M : ℝ)) • G.regMatrix *ᵥ P + G.botForcing c₁) :
    P = G.fixedPt M c₁ c₂ := by
  have hunit := isUnit_one_sub_smul_rowSubstochastic M hG.regMatrix_isRowSubstochastic hc₂
  have hmul : ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix) *ᵥ P =
      G.botForcing c₁ := by
    ext i
    have hi := congrFun hP i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply]
    rw [Pi.add_apply] at hi; linarith
  calc P = (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *
          ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)) *ᵥ P := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    _ = ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ G.botForcing c₁ := by
        rw [← Matrix.mulVec_mulVec, hmul]
    _ = G.fixedPt M c₁ c₂ := (BotNetwork.fixedPt_def G M c₁ c₂).symm

/-! ### 2. Exact perturbation identity and bot-free comparison -/

private lemma one_sub_mul_pos_of_abs_mul_lt_one (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    0 < 1 - c₂ * M := by
  linarith [mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg (α := ℝ) M)]

private lemma homoFixedPtScalar_eq_add_mul (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    c₁ + c₂ * (M : ℝ) * homoFixedPtScalar M c₁ c₂ = homoFixedPtScalar M c₁ c₂ := by
  have hden : 1 - c₂ * (M : ℝ) ≠ 0 := (one_sub_mul_pos_of_abs_mul_lt_one M hc₂).ne'
  rw [homoFixedPtScalar_def]; field_simp [hden]; ring

/-- Exact linear perturbation equation satisfied by the equilibrium shift
`G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂`. -/
theorem one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix) *ᵥ
        (G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂) =
      G.botMatrix *ᵥ G.centeredStrength M c₁ c₂ := by
  obtain ⟨_, _, hrow, _⟩ := (isStochasticBotNetwork_def G).mp hG
  have hfp := botFixedPt_spec hG M c₁ hc₂
  have hp := homoFixedPtScalar_eq_add_mul M c₁ hc₂
  ext i
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.sub_apply,
    Pi.sub_apply]
  have hfpi : G.fixedPt M c₁ c₂ i - ((c₂ * (M : ℝ)) • (G.regMatrix *ᵥ G.fixedPt M c₁ c₂)) i =
      G.botForcing c₁ i := by
    have hi := congrFun hfp i; rw [Pi.add_apply] at hi; linarith
  have hhomo_mv : ((c₂ * (M : ℝ)) • (G.regMatrix *ᵥ homoFixedPtVec N M c₁ c₂)) i =
      (c₂ * (M : ℝ) * homoFixedPtScalar M c₁ c₂) * ∑ j : Fin N, G.regMatrix i j := by
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp only [homoFixedPtVec_apply, ← Finset.sum_mul]; ring
  rw [hfpi, hhomo_mv, homoFixedPtVec_apply, BotNetwork.botForcing_apply, Matrix.mulVec,
    dotProduct]
  simp_rw [BotNetwork.centeredStrength_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ k : Fin K, G.botMatrix i k = 1 - ∑ j : Fin N, G.regMatrix i j by linarith [hrow i]]
  linear_combination (∑ j : Fin N, G.regMatrix i j) * hp

/-- **Closed-form equilibrium perturbation formula** for a bot-augmented network. -/
theorem botFixedPt_sub_homoFixedPt {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂ =
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
        (G.botMatrix *ᵥ G.centeredStrength M c₁ c₂) := by
  have hunit := isUnit_one_sub_smul_rowSubstochastic M hG.regMatrix_isRowSubstochastic hc₂
  calc G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂
      = (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *
          ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)) *ᵥ
          (G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂) := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    _ = ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
          (G.botMatrix *ᵥ G.centeredStrength M c₁ c₂) := by
        rw [← Matrix.mulVec_mulVec, one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo hG M c₁ hc₂]

/-- Total incoming bot weight at regular node `i` equals the row-weight deficit against any
bot-free row-stochastic interaction matrix `S_mat`. -/
theorem sum_botMatrix_eq_sum_sub_of_rowStochastic {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (i : Fin N) :
    ∑ k : Fin K, G.botMatrix i k = ∑ j : Fin N, (S_mat i j - G.regMatrix i j) := by
  rw [Finset.sum_sub_distrib, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i]
  linarith [((isStochasticBotNetwork_def G).mp hG).2.2.1 i]

/-- Entrywise comparison identity linking the equilibrium shift to any bot-free row-stochastic
comparison matrix `S_mat`. -/
theorem botFixedPt_sub_eq_comparison_sum {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) (i : Fin N) :
    G.fixedPt M c₁ c₂ i - homoFixedPtScalar M c₁ c₂ =
      (∑ k : Fin K, G.botMatrix i k * (G.strength k - c₁)) +
        c₂ * (M : ℝ) * ∑ j : Fin N,
          (G.regMatrix i j * (G.fixedPt M c₁ c₂ j - homoFixedPtScalar M c₁ c₂) +
            (G.regMatrix i j - S_mat i j) * homoFixedPtScalar M c₁ c₂) := by
  have hlin := congrFun (one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo hG M c₁ hc₂) i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, homoFixedPtVec_apply, Matrix.mulVec, dotProduct, Matrix.mulVec,
    dotProduct] at hlin
  simp only [Pi.sub_apply, homoFixedPtVec_apply, BotNetwork.centeredStrength_apply] at hlin
  have hp := homoFixedPtScalar_eq_add_mul M c₁ hc₂
  have hdiff : ∑ j : Fin N, (G.regMatrix i j - S_mat i j) = -(∑ k : Fin K, G.botMatrix i k) := by
    rw [sum_botMatrix_eq_sum_sub_of_rowStochastic hG hsto i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdiff]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hlin ⊢
  linear_combination hlin + (∑ k : Fin K, G.botMatrix i k) * hp

/-- Single-bot matrix equilibrium shift equation with diagonal bot-weight matrix
`Matrix.diagonal (fun i ↦ G.botMatrix i 0)`. -/
theorem oneBot_fixedPt_sub_eq_matrix_eqn {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂ =
      ((G.strength 0 * (1 - c₂ * M) - c₁) / (1 - c₂ * M)) •
          (Matrix.diagonal (fun i ↦ G.botMatrix i 0) *ᵥ (fun _ ↦ (1 : ℝ))) +
        (c₂ * (M : ℝ)) • G.regMatrix *ᵥ (G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂) := by
  have hlin := one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo hG M c₁ hc₂
  have hden : 1 - c₂ * (M : ℝ) ≠ 0 := (one_sub_mul_pos_of_abs_mul_lt_one M hc₂).ne'
  have hfrac : (G.strength 0 * (1 - c₂ * M) - c₁) / (1 - c₂ * M) =
      G.strength 0 - homoFixedPtScalar M c₁ c₂ := by
    rw [homoFixedPtScalar_def]; field_simp [hden]
  ext i
  have hi := congrFun hlin i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, BotNetwork.centeredStrength_apply] at hi
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, mul_one, hfrac]; linarith

/-- Single-bot closed-form shift formula factoring out `G.strength 0 - homoFixedPtScalar M c₁ c₂`.
-/
theorem oneBot_fixedPt_sub_homoFixedPt {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ - homoFixedPtVec N M c₁ c₂ =
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) •
        (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
          fun i ↦ G.botMatrix i 0) := by
  rw [botFixedPt_sub_homoFixedPt hG M c₁ hc₂, ← Matrix.mulVec_smul]
  congr 1; ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, BotNetwork.centeredStrength_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private lemma inv_one_sub_smul_rowStochastic_mulVec_const {N : ℕ}
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat)⁻¹ *ᵥ (fun _ ↦ c₁) =
      homoFixedPtVec N M c₁ c₂ := by
  have hunit := isUnit_one_sub_smul_rowSubstochastic M
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) hc₂
  have hmul : ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat) *ᵥ
      homoFixedPtVec N M c₁ c₂ = fun _ ↦ c₁ := by
    have hp := homoFixedPtScalar_eq_add_mul M c₁ hc₂
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, homoFixedPtVec_apply, Matrix.mulVec, dotProduct]
    simp only [homoFixedPtVec_apply, ← Finset.sum_mul,
      (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i, one_mul]
    linarith
  calc ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat)⁻¹ *ᵥ (fun _ ↦ c₁)
      = (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat)⁻¹ *
          ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat)) *ᵥ
          homoFixedPtVec N M c₁ c₂ := by rw [← Matrix.mulVec_mulVec, hmul]
    _ = homoFixedPtVec N M c₁ c₂ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Limit comparison between the bot-augmented belief process and any bot-free homogeneous belief
process sharing the same memory schedule and bias parameters. -/
theorem tendsto_botOpinionBelief_sub_opinionBelief {N K : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {G : BotNetwork N K} (hG : IsStochasticBotNetwork G)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : IsPreActivationFeasible S.activationTime S.memorySize c₁ c₂) :
    Tendsto
      (fun t ↦ botOpinionBelief hS hG hX₀ hpre t -
        opinionBelief hS hsto hX₀
          (fun _ K hK ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).2 K hK)
          (fun _ ↦ ((isPreActivationFeasible_def _ _ _ _).mp hpre).1) t)
      atTop (𝓝 (G.fixedPt S.memorySize c₁ c₂ - homoFixedPtVec N S.memorySize c₁ c₂)) := by
  have hc₂ : |c₂| * S.memorySize < 1 :=
    ((isHomogeneousFeasible_def _ _ _).mp ((isPreActivationFeasible_def _ _ _ _).mp hpre).1).2.2
  have ht_free := tendsto_forcedBelief_homo hS (S_mat := S_mat) (b := 0)
    (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (fun _ ↦ le_rfl)
    (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
    hX₀ hpre
  rw [effectiveDrift_rowStochastic_zero hsto,
    inv_one_sub_smul_rowStochastic_mulVec_const hsto S.memorySize c₁ hc₂] at ht_free
  exact (tendsto_botOpinionBelief hS hG hX₀ hpre).sub
    (ht_free.congr fun t ↦ by ext i; exact (opinionBelief_eq_forcedBelief hS hsto hX₀ _ _ t i).symm)

/-! ### 3. Single-bot threshold theorem and Neumann-series sensitivity characterization -/

/-- Entrywise nonnegativity of `(1 - (c₂ * M) • G.regMatrix)⁻¹` for `0 ≤ c₂` and `c₂ * M < 1`. -/
theorem inv_one_sub_smul_regMatrix_nonneg {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) {M : ℕ} {c₂ : ℝ} (hc₂_nn : 0 ≤ c₂)
    (hc₂ : c₂ * M < 1) (i j : Fin N) :
    0 ≤ ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (fun r c ↦ mul_nonneg (mul_nonneg hc₂_nn (Nat.cast_nonneg M))
      (((isStochasticBotNetwork_def G).mp hG).1 r c))
    (perronRoot_smul_rowSubstochastic_lt_one M hG.regMatrix_isRowSubstochastic
      (by rwa [abs_of_nonneg hc₂_nn])) i j

private lemma inv_one_sub_smul_regMatrix_diag_ge_one {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) {M : ℕ} {c₂ : ℝ} (hc₂_nn : 0 ≤ c₂)
    (hc₂ : c₂ * M < 1) (i : Fin N) :
    1 ≤ ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i i := by
  have hρ := perronRoot_smul_rowSubstochastic_lt_one M hG.regMatrix_isRowSubstochastic
    (by rwa [abs_of_nonneg hc₂_nn])
  have hsum := Pi.hasSum.mp
    (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) i) i
  have hle := hsum.summable.le_tsum 0 fun m _ ↦ by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg (mul_nonneg hc₂_nn (Nat.cast_nonneg M)) m)
      ((hG.regMatrix_isRowSubstochastic.pow m).nonneg i i)
  rwa [hsum.tsum_eq, pow_zero, Matrix.one_apply_eq] at hle

/-- Exact Neumann-series positivity characterization: entry `(i, j)` of
`(1 - (c₂ * M) • G.regMatrix)⁻¹` is positive iff `i` has a directed walk to `j` in
`G.regMatrix`. -/
theorem inv_one_sub_smul_regMatrix_pos_iff {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) {M : ℕ} (hM : 0 < M) {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    (hc₂ : c₂ * M < 1) (i j : Fin N) :
    0 < ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i j ↔
      ∃ m : ℕ, 0 < (G.regMatrix ^ m) i j := by
  have hc₂M_pos : 0 < c₂ * (M : ℝ) := mul_pos hc₂_pos (Nat.cast_pos.mpr hM)
  have hρ := perronRoot_smul_rowSubstochastic_lt_one M hG.regMatrix_isRowSubstochastic
    (by rwa [abs_of_pos hc₂_pos])
  have hsum : HasSum (fun m : ℕ ↦ (c₂ * (M : ℝ)) ^ m * (G.regMatrix ^ m) i j)
      (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i j) := by
    simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul] using Pi.hasSum.mp
      (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) i) j
  constructor
  · intro hpos; by_contra hno; push Not at hno
    have hzero : ∀ m : ℕ, (c₂ * (M : ℝ)) ^ m * (G.regMatrix ^ m) i j = 0 := fun m ↦ by
      rw [le_antisymm (hno m) ((hG.regMatrix_isRowSubstochastic.pow m).nonneg i j), mul_zero]
    rw [← hsum.tsum_eq] at hpos; simp [hzero] at hpos
  · rintro ⟨m, hm⟩; rw [← hsum.tsum_eq]
    exact lt_of_lt_of_le (mul_pos (pow_pos hc₂M_pos m) hm) (hsum.summable.le_tsum m fun n _ ↦
      mul_nonneg (pow_nonneg hc₂M_pos.le n) ((hG.regMatrix_isRowSubstochastic.pow n).nonneg i j))

/-- Entrywise nonnegativity of the single-bot sensitivity vector. -/
theorem inv_one_sub_smul_regMatrix_mulVec_botCol_nonneg {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {M : ℕ} {c₂ : ℝ} (hc₂_nn : 0 ≤ c₂)
    (hc₂ : c₂ * M < 1) (i : Fin N) :
    0 ≤ (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
      fun j ↦ G.botMatrix j 0) i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_one_sub_smul_regMatrix_nonneg hG hc₂_nn hc₂ i j)
    (((isStochasticBotNetwork_def G).mp hG).2.1 j 0)

/-- Entrywise strict positivity characterization of the single-bot sensitivity vector: node `i` has
positive sensitivity iff `i` has a directed walk in `G.regMatrix` to some bot-influenced node. -/
theorem inv_one_sub_smul_regMatrix_mulVec_botCol_pos_iff {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {M : ℕ} (hM : 0 < M) {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    (hc₂ : c₂ * M < 1) (i : Fin N) :
    0 < (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
        fun j ↦ G.botMatrix j 0) i ↔
      ∃ j : Fin N, ∃ m : ℕ, 0 < (G.regMatrix ^ m) i j ∧ 0 < G.botMatrix j 0 := by
  have hinv_nn := inv_one_sub_smul_regMatrix_nonneg hG hc₂_pos.le hc₂ i
  have hbot_nn : ∀ j : Fin N, 0 ≤ G.botMatrix j 0 := fun j ↦
    ((isStochasticBotNetwork_def G).mp hG).2.1 j 0
  rw [Matrix.mulVec, dotProduct]
  constructor
  · intro hsum_pos; by_contra hno; push Not at hno
    have hzero : ∀ j : Fin N,
        ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i j *
          G.botMatrix j 0 = 0 := fun j ↦ by
      by_cases hj : 0 < G.botMatrix j 0
      · have hnot : ¬ 0 < ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i j :=
          fun hpos ↦ by
            obtain ⟨m, hm⟩ := (inv_one_sub_smul_regMatrix_pos_iff hG hM hc₂_pos hc₂ i j).mp hpos
            exact (hno j m hm).not_gt hj
        rw [le_antisymm (not_lt.mp hnot) (hinv_nn j), zero_mul]
      · rw [le_antisymm (not_lt.mp hj) (hbot_nn j), mul_zero]
    rw [Finset.sum_eq_zero fun j _ ↦ hzero j] at hsum_pos; exact lt_irrefl 0 hsum_pos
  · rintro ⟨j, m, hm, hj⟩
    exact lt_of_lt_of_le
      (mul_pos ((inv_one_sub_smul_regMatrix_pos_iff hG hM hc₂_pos hc₂ i j).mpr ⟨m, hm⟩) hj)
      (Finset.single_le_sum (f := fun r : Fin N ↦
        ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i r * G.botMatrix r 0)
        (fun r _ ↦ mul_nonneg (hinv_nn r) (hbot_nn r)) (Finset.mem_univ j))

/-- Irreducibility of `G.regMatrix` and `EveryBotInfluences G` imply `EveryNodeReachesBot G`
whenever `[NeZero K]`. -/
theorem everyNodeReachesBot_of_isIrreducible {N K : ℕ} [NeZero K] {G : BotNetwork N K}
    (hirr : G.regMatrix.IsIrreducible) (hinf : EveryBotInfluences G) :
    EveryNodeReachesBot G := by
  rw [everyNodeReachesBot_def]
  obtain ⟨j, hj⟩ := (everyBotInfluences_def G).mp hinf 0
  intro i; obtain ⟨m, _, hm⟩ := hirr.hasAccess i j; exact ⟨j, 0, m, hm, hj⟩

private lemma oneBot_sensitivity_pos {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {M : ℕ} (hM : 0 < M) {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    (hc₂ : c₂ * M < 1) (hreach : EveryNodeReachesBot G) (i : Fin N) :
    0 < (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
      fun j ↦ G.botMatrix j 0) i := by
  obtain ⟨j, k, m, hm, hbot⟩ := (everyNodeReachesBot_def G).mp hreach i
  rw [Fin.eq_zero k] at hbot
  exact (inv_one_sub_smul_regMatrix_mulVec_botCol_pos_iff hG hM hc₂_pos hc₂ i).mpr ⟨j, m, hm, hbot⟩

/-- **Single-bot upward threshold theorem** (repaired with `EveryNodeReachesBot G`): every regular
agent's equilibrium belief strictly exceeds `homoFixedPtScalar M c₁ c₂` iff the bot's strength
strictly exceeds `homoFixedPtScalar M c₁ c₂`. -/
theorem oneBot_fixedPt_gt_iff {N : ℕ} [NeZero N] {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {M : ℕ} (hM : 0 < M) {c₁ c₂ : ℝ}
    (hfeas : IsHomogeneousFeasible M c₁ c₂) (hc₂_pos : 0 < c₂)
    (hreach : EveryNodeReachesBot G) :
    (∀ i : Fin N, homoFixedPtScalar M c₁ c₂ < G.fixedPt M c₁ c₂ i) ↔
      homoFixedPtScalar M c₁ c₂ < G.strength 0 := by
  have hc₂_abs : |c₂| * M < 1 := ((isHomogeneousFeasible_def M c₁ c₂).mp hfeas).2.2
  have hv_pos := oneBot_sensitivity_pos hG hM hc₂_pos
    (by rwa [abs_of_pos hc₂_pos] at hc₂_abs) hreach
  have hshift := oneBot_fixedPt_sub_homoFixedPt hG M c₁ hc₂_abs
  refine ⟨fun hall ↦ ?_, fun hgt i ↦ ?_⟩
  · have h0 := congrFun hshift (0 : Fin N)
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at h0
    nlinarith [hall 0, hv_pos 0]
  · have hi := congrFun hshift i
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at hi
    nlinarith [hv_pos i]

/-- **Single-bot downward threshold theorem**: every regular agent's equilibrium belief lies
strictly below `homoFixedPtScalar M c₁ c₂` iff the bot's strength lies strictly below
`homoFixedPtScalar M c₁ c₂`. -/
theorem oneBot_fixedPt_lt_iff {N : ℕ} [NeZero N] {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {M : ℕ} (hM : 0 < M) {c₁ c₂ : ℝ}
    (hfeas : IsHomogeneousFeasible M c₁ c₂) (hc₂_pos : 0 < c₂)
    (hreach : EveryNodeReachesBot G) :
    (∀ i : Fin N, G.fixedPt M c₁ c₂ i < homoFixedPtScalar M c₁ c₂) ↔
      G.strength 0 < homoFixedPtScalar M c₁ c₂ := by
  have hc₂_abs : |c₂| * M < 1 := ((isHomogeneousFeasible_def M c₁ c₂).mp hfeas).2.2
  have hv_pos := oneBot_sensitivity_pos hG hM hc₂_pos
    (by rwa [abs_of_pos hc₂_pos] at hc₂_abs) hreach
  have hshift := oneBot_fixedPt_sub_homoFixedPt hG M c₁ hc₂_abs
  refine ⟨fun hall ↦ ?_, fun hlt i ↦ ?_⟩
  · have h0 := congrFun hshift (0 : Fin N)
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at h0
    nlinarith [hall 0, hv_pos 0]
  · have hi := congrFun hshift i
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at hi
    nlinarith [hv_pos i]

/-- Under `EveryBotInfluences G` alone, a bot with strength strictly above
`homoFixedPtScalar M c₁ c₂` shifts every agent nonnegatively and at least one agent strictly
upward. -/
theorem oneBot_fixedPt_ge_and_exists_gt_of_gt {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) (hinf : EveryBotInfluences G) {M : ℕ} {c₁ c₂ : ℝ}
    (hfeas : IsHomogeneousFeasible M c₁ c₂) (hc₂_pos : 0 < c₂)
    (hgt : homoFixedPtScalar M c₁ c₂ < G.strength 0) :
    (∀ i : Fin N, homoFixedPtScalar M c₁ c₂ ≤ G.fixedPt M c₁ c₂ i) ∧
      ∃ i : Fin N, homoFixedPtScalar M c₁ c₂ < G.fixedPt M c₁ c₂ i := by
  have hc₂_abs : |c₂| * M < 1 := ((isHomogeneousFeasible_def M c₁ c₂).mp hfeas).2.2
  have hc₂ : c₂ * M < 1 := by rwa [abs_of_pos hc₂_pos] at hc₂_abs
  have hshift := oneBot_fixedPt_sub_homoFixedPt hG M c₁ hc₂_abs
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi := congrFun hshift i
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at hi
    nlinarith [inv_one_sub_smul_regMatrix_mulVec_botCol_nonneg hG hc₂_pos.le hc₂ i]
  · obtain ⟨i₀, hi₀⟩ := (everyBotInfluences_def G).mp hinf 0
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin N ↦
        ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ i₀ j * G.botMatrix j 0)
      (fun j _ ↦ mul_nonneg (inv_one_sub_smul_regMatrix_nonneg hG hc₂_pos.le hc₂ i₀ j)
        (((isStochasticBotNetwork_def G).mp hG).2.1 j 0)) (Finset.mem_univ i₀)
    have hdiag := inv_one_sub_smul_regMatrix_diag_ge_one hG hc₂_pos.le hc₂ i₀
    have hv_pos : 0 < (((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix)⁻¹ *ᵥ
        fun j ↦ G.botMatrix j 0) i₀ := by rw [Matrix.mulVec, dotProduct]; nlinarith
    have hi := congrFun hshift i₀
    rw [Pi.sub_apply, homoFixedPtVec_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨i₀, by nlinarith⟩

/-! ### 4. Multi-bot cancellation theorem, corollary, and rank characterization -/

/-- **Multi-bot cancellation theorem**: a bot-augmented network retains the exact homogeneous
equilibrium iff `G.centeredStrength M c₁ c₂` lies in the right null space of `G.botMatrix`. -/
theorem multiBot_fixedPt_eq_iff {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ = homoFixedPtVec N M c₁ c₂ ↔
      G.botMatrix *ᵥ G.centeredStrength M c₁ c₂ = 0 := by
  constructor
  · intro heq
    have hlin := one_sub_smul_regMatrix_mulVec_fixedPt_sub_homo hG M c₁ hc₂
    rw [heq, sub_self, Matrix.mulVec_zero] at hlin; exact hlin.symm
  · intro hzero
    have hshift := botFixedPt_sub_homoFixedPt hG M c₁ hc₂
    rw [hzero, Matrix.mulVec_zero] at hshift; exact sub_eq_zero.mp hshift

/-- **Single-bot equilibrium invariance**: under `EveryBotInfluences G` alone (for any `c₂` with
`|c₂| * M < 1`), a single bot leaves the equilibrium unchanged iff its strength equals
`homoFixedPtScalar M c₁ c₂`. -/
theorem oneBot_fixedPt_eq_iff {N : ℕ} {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) (hinf : EveryBotInfluences G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ = homoFixedPtVec N M c₁ c₂ ↔
      G.strength 0 = homoFixedPtScalar M c₁ c₂ := by
  rw [multiBot_fixedPt_eq_iff hG M c₁ hc₂]
  constructor
  · intro hzero
    obtain ⟨i₀, hi₀⟩ := (everyBotInfluences_def G).mp hinf 0
    have h0 := congrFun hzero i₀
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, BotNetwork.centeredStrength_apply,
      Pi.zero_apply] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hi₀.ne')
  · intro heq; ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, BotNetwork.centeredStrength_apply, heq,
      sub_self, mul_zero, Pi.zero_apply]

/-- **Opposing-bots cancellation corollary**: nontrivial cancellation requires at least one bot
strictly below `homoFixedPtScalar M c₁ c₂` and at least one bot strictly above it. -/
theorem exists_opposing_bots_of_cancellation {N K : ℕ} {G : BotNetwork N K}
    (hG : IsStochasticBotNetwork G) (hinf : EveryBotInfluences G) (M : ℕ) {c₁ c₂ : ℝ}
    (hcancel : G.botMatrix *ᵥ G.centeredStrength M c₁ c₂ = 0)
    (hne : ∃ k : Fin K, G.strength k ≠ homoFixedPtScalar M c₁ c₂) :
    ∃ k₁ k₂ : Fin K,
      G.strength k₁ < homoFixedPtScalar M c₁ c₂ ∧
        homoFixedPtScalar M c₁ c₂ < G.strength k₂ := by
  have hbot_nn := ((isStochasticBotNetwork_def G).mp hG).2.1
  obtain ⟨k₀, hk₀⟩ := hne
  obtain ⟨i, hi⟩ := (everyBotInfluences_def G).mp hinf k₀
  have hsum_zero : ∑ k : Fin K, G.botMatrix i k * G.centeredStrength M c₁ c₂ k = 0 :=
    congrFun hcancel i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hsum_zero
  rcases lt_or_gt_of_ne hk₀ with hk₀_lt | hk₀_gt
  · suffices ∃ k₂ : Fin K, homoFixedPtScalar M c₁ c₂ < G.strength k₂ by
      obtain ⟨k₂, hk₂⟩ := this; exact ⟨k₀, k₂, hk₀_lt, hk₂⟩
    by_contra hno; push Not at hno
    have hrest : ∑ k ∈ Finset.univ.erase k₀,
        G.botMatrix i k * G.centeredStrength M c₁ c₂ k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hbot_nn i k)
        (by rw [BotNetwork.centeredStrength_apply]; linarith [hno k])
    have hterm : G.botMatrix i k₀ * G.centeredStrength M c₁ c₂ k₀ < 0 :=
      mul_neg_of_pos_of_neg hi (by rw [BotNetwork.centeredStrength_apply]; linarith)
    linarith
  · suffices ∃ k₁ : Fin K, G.strength k₁ < homoFixedPtScalar M c₁ c₂ by
      obtain ⟨k₁, hk₁⟩ := this; exact ⟨k₁, k₀, hk₁, hk₀_gt⟩
    by_contra hno; push Not at hno
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k₀,
        G.botMatrix i k * G.centeredStrength M c₁ c₂ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hbot_nn i k)
        (by rw [BotNetwork.centeredStrength_apply]; linarith [hno k])
    have hterm : 0 < G.botMatrix i k₀ * G.centeredStrength M c₁ c₂ k₀ :=
      mul_pos hi (by rw [BotNetwork.centeredStrength_apply]; linarith)
    linarith

/-- **Rank characterization of nontrivial bot cancellation**: a nonzero vector lies in the right
null space of `G.botMatrix` iff `G.botMatrix.rank < K`. -/
theorem exists_nontrivial_cancellation_iff_rank_lt {N K : ℕ} (G : BotNetwork N K) :
    (∃ v : Fin K → ℝ, v ≠ 0 ∧ G.botMatrix *ᵥ v = 0) ↔ G.botMatrix.rank < K := by
  have hrn := LinearMap.finrank_range_add_finrank_ker G.botMatrix.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrank : G.botMatrix.rank = Module.finrank ℝ (LinearMap.range G.botMatrix.mulVecLin) := rfl
  rw [hrank]
  have hker_ne : (∃ v : Fin K → ℝ, v ≠ 0 ∧ G.botMatrix *ᵥ v = 0) ↔
      LinearMap.ker G.botMatrix.mulVecLin ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨fun ⟨v, hv0, hv⟩ ↦ ⟨v, by simpa [LinearMap.mem_ker] using hv, hv0⟩,
      fun ⟨v, hv, hv0⟩ ↦ ⟨v, hv0, by simpa [LinearMap.mem_ker] using hv⟩⟩
  rw [hker_ne, ne_eq, ← Submodule.finrank_eq_zero (R := ℝ)]; omega

/-- **Linear-dependence characterization of nontrivial bot cancellation**: a nonzero vector lies in
the right null space of `G.botMatrix` iff the columns of `G.botMatrix` are linearly dependent over
`ℝ`. -/
theorem exists_nontrivial_cancellation_iff_not_linearIndependent {N K : ℕ} (G : BotNetwork N K) :
    (∃ v : Fin K → ℝ, v ≠ 0 ∧ G.botMatrix *ᵥ v = 0) ↔
      ¬ LinearIndependent ℝ (fun k : Fin K ↦ fun i : Fin N ↦ G.botMatrix i k) := by
  rw [Fintype.linearIndependent_iff]
  have hsum_eq : ∀ v : Fin K → ℝ,
      (∑ k : Fin K, v k • fun i : Fin N ↦ G.botMatrix i k) = G.botMatrix *ᵥ v := fun v ↦ by
    ext i; rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hsum_eq]
  exact ⟨fun ⟨v, hv0, hv⟩ hli ↦ hv0 (funext fun k ↦ hli v hv k), fun hnot ↦ by
    push Not at hnot; obtain ⟨v, hv, k, hvk⟩ := hnot; exact ⟨v, fun h ↦ hvk (congrFun h k), hv⟩⟩

/-- When `K = N` and `G.botMatrix` is invertible, exact cancellation occurs only trivially when
every bot strength equals `homoFixedPtScalar M c₁ c₂`. -/
theorem cancellation_trivial_of_isUnit_botMatrix {N : ℕ} {G : BotNetwork N N}
    (hG : IsStochasticBotNetwork G) (hu : IsUnit G.botMatrix) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ = homoFixedPtVec N M c₁ c₂ ↔
      ∀ k : Fin N, G.strength k = homoFixedPtScalar M c₁ c₂ := by
  rw [multiBot_fixedPt_eq_iff hG M c₁ hc₂]
  constructor
  · intro hzero k
    have hcs : G.centeredStrength M c₁ c₂ = 0 := by
      calc G.centeredStrength M c₁ c₂
          = (G.botMatrix⁻¹ * G.botMatrix) *ᵥ G.centeredStrength M c₁ c₂ := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
              Matrix.one_mulVec]
        _ = G.botMatrix⁻¹ *ᵥ 0 := by rw [← Matrix.mulVec_mulVec, hzero]
        _ = 0 := Matrix.mulVec_zero _
    have hk := congrFun hcs k
    rw [BotNetwork.centeredStrength_apply, Pi.zero_apply] at hk; exact sub_eq_zero.mp hk
  · intro hall
    have hcs : G.centeredStrength M c₁ c₂ = 0 := by
      ext k; rw [BotNetwork.centeredStrength_apply, hall k, sub_self, Pi.zero_apply]
    rw [hcs, Matrix.mulVec_zero]

end Papers.arxiv_2608_10491
