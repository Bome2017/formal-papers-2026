module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Decision.Risk.Defs
public import Papers.arxiv_2605_02319.Defs

/-!
# Functional Properties of Optimal Bayesian and Minimax Channel Risks

Implications and counterexamples among functional properties of channel risk maps (data-processing
inequality, direct-sum additivity, direct-sum quasi-convexity, and fixed-alphabet concavity),
verification of these properties and $G$-invariance for optimal Bayesian and minimax decision
risks, Lipschitz continuity of optimal risks on fixed finite output alphabets, and bridges from
`DecisionScenario` to `ProbabilityTheory.bayesRisk` and `ProbabilityTheory.minimaxRisk` for
`arXiv:2605.02319v2`.

## Main declarations

- `Papers.«arxiv-2605.02319».satisfiesCCV_of_dpi_of_dsa`,
  `Papers.«arxiv-2605.02319».satisfiesDSQCVX_of_dsa`,
  `Papers.«arxiv-2605.02319».exists_dpi_dsqcvx_not_ccv`:
  DPI and DSA imply CCV, DSA implies DS-QCVX, while DPI and DS-QCVX do not imply CCV in general.
- `Papers.«arxiv-2605.02319».DecisionScenario.optBayesRisk_satisfiesDPI`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optBayesRisk_satisfiesDSA`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optBayesRisk_satisfiesCCV`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optBayesRisk_satisfiesDSQCVX`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optMinimaxRisk_satisfiesDPI`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optMinimaxRisk_satisfiesDSQCVX`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optBayesRisk_isGInvariantMap`,
  `Papers.«arxiv-2605.02319».DecisionScenario.optMinimaxRisk_isGInvariantMap`,
  `Papers.«arxiv-2605.02319».DecisionScenario.bm_structure`:
  structural functional properties and $G$-invariance of `optBayesRisk` and `optMinimaxRisk`.
- `Papers.«arxiv-2605.02319».DecisionScenario.abs_optBayesRisk_sub_le`,
  `Papers.«arxiv-2605.02319».DecisionScenario.abs_optMinimaxRisk_sub_le`:
  Lipschitz bounds in matrix $\ell_1$ norm for `optBayesRisk` and `optMinimaxRisk` on a fixed
  finite output alphabet.
- `Papers.«arxiv-2605.02319».DecisionScenario.toModelKernel`,
  `Papers.«arxiv-2605.02319».DecisionScenario.ofReal_optBayesRisk_eq_bayesRisk`,
  `Papers.«arxiv-2605.02319».DecisionScenario.ofReal_optMinimaxRisk_eq_minimaxRisk`:
  bridges from `DecisionScenario` channel risks to `ProbabilityTheory.bayesRisk` and
  `ProbabilityTheory.minimaxRisk`.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`):

- Remark 1 (following Definition 9, `\label{def:struct}`): `satisfiesCCV_of_dpi_of_dsa`,
  `satisfiesDSQCVX_of_dsa`, `exists_dpi_dsqcvx_not_ccv`.
- Proposition 3 (`\label{prop:BM_structure}`) and Appendix A-A (`\label{sec:pf_BM_structure}`):
  `DecisionScenario.optBayesRisk_satisfiesDPI`, `DecisionScenario.optBayesRisk_satisfiesDSA`,
  `DecisionScenario.optBayesRisk_satisfiesCCV`, `DecisionScenario.optBayesRisk_satisfiesDSQCVX`,
  `DecisionScenario.optMinimaxRisk_satisfiesDPI`,
  `DecisionScenario.optMinimaxRisk_satisfiesDSQCVX`,
  `DecisionScenario.optBayesRisk_isGInvariantMap`,
  `DecisionScenario.optMinimaxRisk_isGInvariantMap`, `DecisionScenario.bm_structure`.
- Section III-A (`\label{sec:struct}`, supporting attainment in finite-alphabet polytope reductions)
  and Section II-C (`\label{sec:stat_dec}`): `DecisionScenario.abs_optBayesRisk_sub_le`,
  `DecisionScenario.abs_optMinimaxRisk_sub_le`, `DecisionScenario.toModelKernel`,
  `DecisionScenario.ofReal_optBayesRisk_eq_bayesRisk`,
  `DecisionScenario.ofReal_optMinimaxRisk_eq_minimaxRisk`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

universe u

/-! ### 1. Implications between functional properties of channel maps -/

/-- Any channel functional satisfying the data-processing inequality (`SatisfiesDPI`) and
direct-sum additivity (`SatisfiesDSA`) is concave on every fixed finite output alphabet
(`SatisfiesCCV`). -/
theorem satisfiesCCV_of_dpi_of_dsa {X : Type u} {Rstar : FiniteChannel X → ℝ}
    (hdpi : SatisfiesDPI Rstar) (hdsa : SatisfiesDSA Rstar) : SatisfiesCCV Rstar := by
  classical
  rw [satisfiesCCV_iff]
  intro Y _ J _ p hp_nn hp_sum Q hQ
  let Qds : FiniteChannel X :=
    FiniteChannel.directSum p hp_nn hp_sum fun j ↦ FiniteChannel.ofMatrix (Q j) (hQ j)
  have hdsa_eq : Rstar Qds = ∑ j : J, p j * Rstar (FiniteChannel.ofMatrix (Q j) (hQ j)) :=
    satisfiesDSA_iff.mp hdsa p hp_nn hp_sum fun j ↦ FiniteChannel.ofMatrix (Q j) (hQ j)
  rw [← hdsa_eq]
  refine satisfiesDPI_iff.mp hdpi (FiniteChannel.convexComb p hp_nn hp_sum Q hQ) Qds ?_
  let W : Matrix Y (Σ _ : J, Y) ℝ := Matrix.of fun y' z ↦ if y' = z.2 then 1 else 0
  have hW : IsChannelMatrix W := by
    rw [isChannelMatrix_iff]
    refine ⟨fun y' z ↦ ?_, fun z ↦ ?_⟩
    · dsimp [W]; split_ifs <;> norm_num
    · simp [W]
  refine blackwellDom_iff.mpr ⟨W, hW, ?_⟩
  change Matrix.of (fun y' x ↦ ∑ j : J, p j * Q j y' x) =
    W * Matrix.of (fun (z : Σ _ : J, Y) x ↦ p z.1 * Q z.1 z.2 x)
  ext y' x
  simp [W, Matrix.mul_apply, Fintype.sum_sigma]

/-- Direct-sum additivity (`SatisfiesDSA`) implies direct-sum quasi-convexity
(`SatisfiesDSQCVX`). -/
theorem satisfiesDSQCVX_of_dsa {X : Type u} {Rstar : FiniteChannel X → ℝ}
    (hdsa : SatisfiesDSA Rstar) : SatisfiesDSQCVX Rstar := by
  rw [satisfiesDSQCVX_iff]
  intro J _ _ p hp_nn hp_sum Q
  rw [satisfiesDSA_iff.mp hdsa p hp_nn hp_sum Q]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Rstar (Q j)
  calc ∑ j : J, p j * Rstar (Q j)
      ≤ ∑ j : J, p j * M := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i ↦ Rstar (Q i)) (Finset.mem_univ j)) (hp_nn j)
    _ = (∑ j : J, p j) * M := (Finset.sum_mul Finset.univ p M).symm
    _ = M := by rw [hp_sum, one_mul]

private lemma satisfiesDPI_sq {X : Type u} {R₀ : FiniteChannel X → ℝ}
    (hnn : ∀ Q, 0 ≤ R₀ Q) (hdpi : SatisfiesDPI R₀) :
    SatisfiesDPI (fun Q ↦ R₀ Q ^ 2) := by
  rw [satisfiesDPI_iff] at hdpi ⊢
  intro Q Qtilde hdom
  exact pow_le_pow_left₀ (hnn Qtilde) (hdpi Q Qtilde hdom) 2

private lemma satisfiesDSQCVX_sq {X : Type u} {R₀ : FiniteChannel X → ℝ}
    (hnn : ∀ Q, 0 ≤ R₀ Q) (hqcvx : SatisfiesDSQCVX R₀) :
    SatisfiesDSQCVX (fun Q ↦ R₀ Q ^ 2) := by
  rw [satisfiesDSQCVX_iff] at hqcvx ⊢
  intro J _ _ p hp_nn hp_sum Q
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : J ↦ R₀ (Q j))
  have hle : R₀ (FiniteChannel.directSum p hp_nn hp_sum Q) ≤ R₀ (Q j₀) :=
    (hqcvx p hp_nn hp_sum Q).trans_eq hj₀
  exact (pow_le_pow_left₀ (hnn _) hle 2).trans
    (Finset.le_sup' (fun j : J ↦ R₀ (Q j) ^ 2) (Finset.mem_univ j₀))

/-! ### 2. Functional properties and $G$-invariance of optimal Bayesian and minimax risks -/

private lemma bayesRiskOfRule_directSum {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsFiniteMeasure prior]
    {J : Type u} [Fintype J] (p : J → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : J, p j = 1)
    (Q : J → FiniteChannel X)
    (rule : DecisionRule (FiniteChannel.directSum p hp_nn hp_sum Q).Out A) :
    S.bayesRiskOfRule prior (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule =
      ∑ j : J, p j * S.bayesRiskOfRule prior (Q j).matrix (fun y ↦ rule ⟨j, y⟩) := by
  simp only [DecisionScenario.bayesRiskOfRule_apply]
  have hpt : ∀ θ : Θ, S.risk θ (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule =
      ∑ j : J, p j * S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩) :=
    fun θ ↦ S.risk_directSum p hp_nn hp_sum Q θ rule
  simp_rw [hpt]
  have hsum_int : ∀ s : Finset J,
      Integrable (fun θ ↦ ∑ j ∈ s, p j * S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩)) prior ∧
      ∫ θ, (∑ j ∈ s, p j * S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩)) ∂prior =
        ∑ j ∈ s, p j * ∫ θ, S.risk θ (Q j).matrix (fun y ↦ rule ⟨j, y⟩) ∂prior := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j₀ s hj₀ ih =>
      have hj₀_int :=
        (S.integrable_risk prior (Q j₀).matrix (fun y ↦ rule ⟨j₀, y⟩)).const_mul (p j₀)
      simp_rw [Finset.sum_insert hj₀]
      exact ⟨hj₀_int.add ih.1, by rw [integral_add hj₀_int ih.1, integral_const_mul, ih.2]⟩
  exact (hsum_int Finset.univ).2

/-- For any probability prior $\lambda$ on $\Theta$, the optimal Bayesian risk
`S.optBayesRisk prior` satisfies the data-processing inequality (`SatisfiesDPI`). -/
theorem DecisionScenario.optBayesRisk_satisfiesDPI {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior] :
    SatisfiesDPI (S.optBayesRisk prior) := by
  rw [satisfiesDPI_iff]
  intro Q Qtilde hdom
  rcases blackwellDom_iff.mp hdom with ⟨W, hW, heq⟩
  have := DecisionRule.nonempty Q.Out A
  rw [DecisionScenario.optBayesRisk_apply, DecisionScenario.optBayesRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  have hEq : S.bayesRiskOfRule prior Q.matrix rule =
      S.bayesRiskOfRule prior Qtilde.matrix (rule.compMatrix W hW) := by
    simp only [DecisionScenario.bayesRiskOfRule_apply, heq, S.risk_compMatrix _ _ W hW]
  exact (ciInf_le (S.bddBelow_bayesRiskOfRule prior Qtilde.matrix) (rule.compMatrix W hW)).trans_eq
    hEq.symm

/-- For any probability prior $\lambda$ on $\Theta$, the optimal Bayesian risk
`S.optBayesRisk prior` satisfies direct-sum additivity (`SatisfiesDSA`). -/
theorem DecisionScenario.optBayesRisk_satisfiesDSA {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior] :
    SatisfiesDSA (S.optBayesRisk prior) := by
  rw [satisfiesDSA_iff]
  intro J _ p hp_nn hp_sum Q
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hex : ∀ j : J, ∃ r : DecisionRule (Q j).Out A,
        S.bayesRiskOfRule prior (Q j).matrix r < S.optBayesRisk prior (Q j) + δ := fun j ↦ by
      have := DecisionRule.nonempty (Q j).Out A
      rw [DecisionScenario.optBayesRisk_apply]
      exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
    choose r hr using hex
    let rule : DecisionRule (FiniteChannel.directSum p hp_nn hp_sum Q).Out A :=
      fun z ↦ r z.1 z.2
    calc S.optBayesRisk prior (FiniteChannel.directSum p hp_nn hp_sum Q)
        ≤ S.bayesRiskOfRule prior (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule := by
          rw [DecisionScenario.optBayesRisk_apply]
          exact ciInf_le (S.bddBelow_bayesRiskOfRule prior _) rule
      _ = ∑ j : J, p j * S.bayesRiskOfRule prior (Q j).matrix (r j) :=
          bayesRiskOfRule_directSum S prior p hp_nn hp_sum Q rule
      _ ≤ ∑ j : J, p j * (S.optBayesRisk prior (Q j) + δ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hr j).le (hp_nn j)
      _ = (∑ j : J, p j * S.optBayesRisk prior (Q j)) + (∑ j : J, p j) * δ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ j : J, p j * S.optBayesRisk prior (Q j)) + δ := by rw [hp_sum, one_mul]
  · have := DecisionRule.nonempty (FiniteChannel.directSum p hp_nn hp_sum Q).Out A
    rw [DecisionScenario.optBayesRisk_apply]
    refine le_ciInf fun rule ↦ ?_
    rw [bayesRiskOfRule_directSum S prior p hp_nn hp_sum Q rule]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn j)
    rw [DecisionScenario.optBayesRisk_apply]
    exact ciInf_le (S.bddBelow_bayesRiskOfRule prior (Q j).matrix) (fun y ↦ rule ⟨j, y⟩)

/-- For any probability prior $\lambda$ on $\Theta$, the optimal Bayesian risk
`S.optBayesRisk prior` is concave on every fixed finite output alphabet (`SatisfiesCCV`). -/
theorem DecisionScenario.optBayesRisk_satisfiesCCV {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior] :
    SatisfiesCCV (S.optBayesRisk prior) :=
  satisfiesCCV_of_dpi_of_dsa (S.optBayesRisk_satisfiesDPI prior)
    (S.optBayesRisk_satisfiesDSA prior)

/-- For any probability prior $\lambda$ on $\Theta$, the optimal Bayesian risk
`S.optBayesRisk prior` satisfies direct-sum quasi-convexity (`SatisfiesDSQCVX`). -/
theorem DecisionScenario.optBayesRisk_satisfiesDSQCVX {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior] :
    SatisfiesDSQCVX (S.optBayesRisk prior) :=
  satisfiesDSQCVX_of_dsa (S.optBayesRisk_satisfiesDSA prior)

/-- The optimal minimax risk `S.optMinimaxRisk` satisfies the data-processing inequality
(`SatisfiesDPI`). -/
theorem DecisionScenario.optMinimaxRisk_satisfiesDPI {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) :
    SatisfiesDPI S.optMinimaxRisk := by
  rw [satisfiesDPI_iff]
  intro Q Qtilde hdom
  rcases blackwellDom_iff.mp hdom with ⟨W, hW, heq⟩
  have := DecisionRule.nonempty Q.Out A
  rw [DecisionScenario.optMinimaxRisk_apply, DecisionScenario.optMinimaxRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  have hEq : S.worstCaseRisk Q.matrix rule =
      S.worstCaseRisk Qtilde.matrix (rule.compMatrix W hW) := by
    simp only [DecisionScenario.worstCaseRisk_apply, heq, S.risk_compMatrix _ _ W hW]
  exact (ciInf_le (S.bddBelow_worstCaseRisk Qtilde.matrix) (rule.compMatrix W hW)).trans_eq
    hEq.symm

/-- The optimal minimax risk `S.optMinimaxRisk` satisfies direct-sum quasi-convexity
(`SatisfiesDSQCVX`). -/
theorem DecisionScenario.optMinimaxRisk_satisfiesDSQCVX {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty Θ] [Nonempty A]
    (S : DecisionScenario Θ X A) :
    SatisfiesDSQCVX S.optMinimaxRisk := by
  rw [satisfiesDSQCVX_iff]
  intro J _ _ p hp_nn hp_sum Q
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ S.optMinimaxRisk (Q j)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hex : ∀ j : J, ∃ r : DecisionRule (Q j).Out A,
      S.worstCaseRisk (Q j).matrix r < S.optMinimaxRisk (Q j) + δ := fun j ↦ by
    have := DecisionRule.nonempty (Q j).Out A
    rw [DecisionScenario.optMinimaxRisk_apply]
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
  choose r hr using hex
  let rule : DecisionRule (FiniteChannel.directSum p hp_nn hp_sum Q).Out A :=
    fun z ↦ r z.1 z.2
  have hwc : S.worstCaseRisk (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule ≤ M + δ := by
    rw [DecisionScenario.worstCaseRisk_apply]
    refine ciSup_le fun θ ↦ ?_
    have hds : S.risk θ (FiniteChannel.directSum p hp_nn hp_sum Q).matrix rule =
        ∑ j : J, p j * S.risk θ (Q j).matrix (r j) :=
      S.risk_directSum p hp_nn hp_sum Q θ rule
    rw [hds]
    calc ∑ j : J, p j * S.risk θ (Q j).matrix (r j)
        ≤ ∑ j : J, p j * (M + δ) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn j)
          have hθ : S.risk θ (Q j).matrix (r j) ≤ S.worstCaseRisk (Q j).matrix (r j) := by
            rw [DecisionScenario.worstCaseRisk_apply]
            exact le_ciSup (S.bddAbove_risk (Q j).matrix (r j)) θ
          have hjM : S.optMinimaxRisk (Q j) ≤ M :=
            Finset.le_sup' (fun i ↦ S.optMinimaxRisk (Q i)) (Finset.mem_univ j)
          linarith [hr j]
      _ = (∑ j : J, p j) * (M + δ) := (Finset.sum_mul Finset.univ p (M + δ)).symm
      _ = M + δ := by rw [hp_sum, one_mul]
  rw [DecisionScenario.optMinimaxRisk_apply]
  exact (ciInf_le (S.bddBelow_worstCaseRisk _) rule).trans hwc

private noncomputable def decisionRuleActEquiv {G Y A : Type*} [Group G] [MulAction G A]
    [MeasurableSpace A] [MeasurableConstSMul G A] (σ : GroupActionOn G Y) (g : G) :
    DecisionRule Y A ≃ DecisionRule Y A where
  toFun rule := rule.act σ g
  invFun rule := rule.act σ g⁻¹
  left_inv rule := by
    funext y
    apply Subtype.ext
    simp only [DecisionRule.act_val, inv_inv, σ.act_inv_self,
      Measure.map_map (measurable_const_smul g⁻¹) (measurable_const_smul g)]
    have hcomp : ((g⁻¹ • · : A → A) ∘ (g • · : A → A)) = id := by ext a; simp
    rw [hcomp, Measure.map_id]
  right_inv rule := by
    funext y
    apply Subtype.ext
    simp only [DecisionRule.act_val, inv_inv, σ.act_self_inv,
      Measure.map_map (measurable_const_smul g) (measurable_const_smul g⁻¹)]
    have hcomp : ((g • · : A → A) ∘ (g⁻¹ • · : A → A)) = id := by ext a; simp
    rw [hcomp, Measure.map_id]

/-- If a statistical decision-making scenario $S$ is $G$-invariant and the prior measure
$\lambda$ is $G$-invariant, then `S.optBayesRisk prior` is a $G$-invariant channel map
(`IsGInvariantMap`). -/
theorem DecisionScenario.optBayesRisk_isGInvariantMap {G Θ : Type*} {X : Type u} {A : Type*}
    [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    [MeasurableConstSMul G Θ] [MeasurableConstSMul G A]
    {S : DecisionScenario Θ X A} (hS : S.IsGInvariant G)
    {prior : MeasureTheory.Measure Θ}
    (hprior : IsGInvariantPrior G prior) :
    IsGInvariantMap G (S.optBayesRisk prior) := by
  rw [isGInvariantMap_iff]
  intro Q σ g
  have hLHS : S.optBayesRisk prior (Q.act σ g) =
      ⨅ rule : DecisionRule Q.Out A, S.bayesRiskOfRule prior (actMatrix σ g Q.matrix) rule := by
    rw [DecisionScenario.optBayesRisk_apply]; rfl
  rw [hLHS, DecisionScenario.optBayesRisk_apply]
  conv_lhs => rw [← (decisionRuleActEquiv (A := A) σ g).iInf_comp]
  refine iInf_congr fun rule ↦ ?_
  change S.bayesRiskOfRule prior (actMatrix σ g Q.matrix) (rule.act σ g) =
    S.bayesRiskOfRule prior Q.matrix rule
  calc S.bayesRiskOfRule prior (actMatrix σ g Q.matrix) (rule.act σ g)
      = ∫ θ, S.risk (g⁻¹ • θ) Q.matrix rule ∂prior := by
        simp_rw [DecisionScenario.bayesRiskOfRule_apply, S.risk_actMatrix hS]
    _ = ∫ θ, S.risk θ Q.matrix rule ∂(Measure.map (g⁻¹ • ·) prior) :=
        (integral_map_of_stronglyMeasurable (measurable_const_smul g⁻¹)
          (S.stronglyMeasurable_risk Q.matrix rule)).symm
    _ = S.bayesRiskOfRule prior Q.matrix rule := by
        rw [hprior.map_smul_eq g⁻¹, DecisionScenario.bayesRiskOfRule_apply]

/-- If a statistical decision-making scenario $S$ is $G$-invariant, then `S.optMinimaxRisk` is a
$G$-invariant channel map (`IsGInvariantMap`). -/
theorem DecisionScenario.optMinimaxRisk_isGInvariantMap {G Θ : Type*} {X : Type u} {A : Type*}
    [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A]
    [MeasurableConstSMul G A]
    {S : DecisionScenario Θ X A} (hS : S.IsGInvariant G) :
    IsGInvariantMap G S.optMinimaxRisk := by
  rw [isGInvariantMap_iff]
  intro Q σ g
  have hLHS : S.optMinimaxRisk (Q.act σ g) =
      ⨅ rule : DecisionRule Q.Out A, S.worstCaseRisk (actMatrix σ g Q.matrix) rule := by
    rw [DecisionScenario.optMinimaxRisk_apply]; rfl
  rw [hLHS, DecisionScenario.optMinimaxRisk_apply]
  conv_lhs => rw [← (decisionRuleActEquiv (A := A) σ g).iInf_comp]
  refine iInf_congr fun rule ↦ ?_
  change S.worstCaseRisk (actMatrix σ g Q.matrix) (rule.act σ g) = S.worstCaseRisk Q.matrix rule
  simp only [DecisionScenario.worstCaseRisk_apply]
  simp_rw [S.risk_actMatrix hS]
  conv_rhs => rw [← (MulAction.toPerm (β := Θ) g⁻¹).iSup_comp]
  rfl

/-- Combined structural theorem for Bayesian and minimax channel risks:
(1) `S.optBayesRisk prior` satisfies DPI and DSA for every probability prior `prior`;
(2) `S.optMinimaxRisk` satisfies DPI and DS-QCVX; and
(3) under $G$-invariance of `S`, `S.optBayesRisk prior` (for any $G$-invariant probability prior)
and `S.optMinimaxRisk` satisfy `IsGInvariantMap G`. -/
theorem DecisionScenario.bm_structure {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Nonempty Θ] [Nonempty A]
    (S : DecisionScenario Θ X A) :
    (∀ (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior],
      SatisfiesDPI (S.optBayesRisk prior) ∧ SatisfiesDSA (S.optBayesRisk prior)) ∧
    (SatisfiesDPI S.optMinimaxRisk ∧ SatisfiesDSQCVX S.optMinimaxRisk) ∧
    ∀ (G : Type*) [Group G] [MulAction G Θ] [MulAction G X] [MulAction G A]
      [MeasurableConstSMul G Θ] [MeasurableConstSMul G A],
      S.IsGInvariant G →
      (∀ (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior],
        IsGInvariantPrior G prior → IsGInvariantMap G (S.optBayesRisk prior)) ∧
        IsGInvariantMap G S.optMinimaxRisk :=
  ⟨fun prior _ ↦ ⟨S.optBayesRisk_satisfiesDPI prior, S.optBayesRisk_satisfiesDSA prior⟩,
   ⟨S.optMinimaxRisk_satisfiesDPI, S.optMinimaxRisk_satisfiesDSQCVX⟩,
   fun _ _ _ _ _ _ _ hS ↦
     ⟨fun _ _ hprior ↦ S.optBayesRisk_isGInvariantMap hS hprior,
      S.optMinimaxRisk_isGInvariantMap hS⟩⟩

/-! ### 3. Counterexample: DPI and DS-QCVX do not imply CCV -/

private def binaryHTScenario : DecisionScenario Bool Bool Bool where
  model θ x := if x = θ then 1 else 0
  model_nonneg _ _ := by split_ifs <;> norm_num
  model_sum θ := by cases θ <;> simp
  model_measurable _ := Measurable.of_discrete
  loss θ a := if θ = a then 0 else 1
  loss_measurable := Measurable.of_discrete
  loss_bdd := ⟨1, fun _ _ ↦ by split_ifs <;> norm_num⟩

private noncomputable def uniformBoolPrior : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private instance instIsProbabilityMeasureUniformBoolPrior :
    IsProbabilityMeasure uniformBoolPrior := by
  refine ⟨?_⟩
  simp [uniformBoolPrior, ENNReal.inv_two_add_inv_two]

private lemma integral_uniformBoolPrior (f : Bool → ℝ) :
    ∫ θ, f θ ∂uniformBoolPrior = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hf : Integrable f uniformBoolPrior := Integrable.of_finite
  dsimp [uniformBoolPrior]
  rw [integral_add_measure (hf.mono_measure (Measure.le_add_right le_rfl))
    (hf.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, smul_eq_mul, one_div]

private lemma optBayesRisk_binaryHT_nonneg (Q : FiniteChannel Bool) :
    0 ≤ binaryHTScenario.optBayesRisk uniformBoolPrior Q := by
  have := DecisionRule.nonempty Q.Out Bool
  rw [DecisionScenario.optBayesRisk_apply]
  refine le_ciInf fun rule ↦ ?_
  rw [DecisionScenario.bayesRiskOfRule_apply]
  refine integral_nonneg fun θ ↦ ?_
  rw [DecisionScenario.risk_apply]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  refine mul_nonneg (mul_nonneg (binaryHTScenario.model_nonneg θ x) (Q.nonneg y x)) ?_
  exact integral_nonneg fun a ↦ by dsimp [binaryHTScenario]; split_ifs <;> norm_num

/-- There exists a channel functional $R^* : \mathcal{P}(\mathrm{Bool} \to *) \to \mathbb{R}$
satisfying the data-processing inequality (`SatisfiesDPI`) and direct-sum quasi-convexity
(`SatisfiesDSQCVX`) that fails concavity on fixed output alphabets (`SatisfiesCCV`). -/
theorem exists_dpi_dsqcvx_not_ccv :
    ∃ Rstar : FiniteChannel Bool → ℝ,
      SatisfiesDPI Rstar ∧ SatisfiesDSQCVX Rstar ∧ ¬ SatisfiesCCV Rstar := by
  let R₀ : FiniteChannel Bool → ℝ := binaryHTScenario.optBayesRisk uniformBoolPrior
  refine ⟨fun Q ↦ R₀ Q ^ 2,
    satisfiesDPI_sq optBayesRisk_binaryHT_nonneg
      (binaryHTScenario.optBayesRisk_satisfiesDPI uniformBoolPrior),
    satisfiesDSQCVX_sq optBayesRisk_binaryHT_nonneg
      (binaryHTScenario.optBayesRisk_satisfiesDSQCVX uniformBoolPrior), ?_⟩
  intro hccv
  let U : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hU : IsChannelMatrix U := by
    rw [isChannelMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [U], fun _ ↦ by simp [U]⟩
  have hR₀_U : R₀ (FiniteChannel.ofMatrix U hU) = 1 / 2 := by
    have hconst : ∀ rule : DecisionRule Bool Bool,
        binaryHTScenario.bayesRiskOfRule uniformBoolPrior U rule = 1 / 2 := fun rule ↦ by
      rw [DecisionScenario.bayesRiskOfRule_apply, integral_uniformBoolPrior]
      have hsum_loss : ∀ y : Bool,
          (∫ a, binaryHTScenario.loss true a ∂(rule y).1) +
            (∫ a, binaryHTScenario.loss false a ∂(rule y).1) = 1 := fun y ↦ by
        have := (rule y).2
        rw [← integral_add (binaryHTScenario.integrable_loss true (rule y).1)
          (binaryHTScenario.integrable_loss false (rule y).1)]
        have hpt : ∀ a : Bool, binaryHTScenario.loss true a + binaryHTScenario.loss false a = 1 :=
          fun a ↦ by cases a <;> norm_num [binaryHTScenario]
        simp_rw [hpt]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
      have htr : binaryHTScenario.risk true U rule =
          (1 / 2 : ℝ) * (∫ a, binaryHTScenario.loss true a ∂(rule true).1) +
            (1 / 2 : ℝ) * (∫ a, binaryHTScenario.loss true a ∂(rule false).1) := by
        simp only [DecisionScenario.risk_apply, Fintype.sum_bool, binaryHTScenario, U,
          Matrix.of_apply, reduceCtorEq, ↓reduceIte]
        ring
      have hfl : binaryHTScenario.risk false U rule =
          (1 / 2 : ℝ) * (∫ a, binaryHTScenario.loss false a ∂(rule true).1) +
            (1 / 2 : ℝ) * (∫ a, binaryHTScenario.loss false a ∂(rule false).1) := by
        simp only [DecisionScenario.risk_apply, Fintype.sum_bool, binaryHTScenario, U,
          Matrix.of_apply, reduceCtorEq, ↓reduceIte]
        ring
      rw [htr, hfl]
      linarith [hsum_loss true, hsum_loss false]
    have := DecisionRule.nonempty Bool Bool
    have hLHS : R₀ (FiniteChannel.ofMatrix U hU) =
        ⨅ rule : DecisionRule Bool Bool,
          binaryHTScenario.bayesRiskOfRule uniformBoolPrior U rule := by
      dsimp [R₀]; rw [DecisionScenario.optBayesRisk_apply]; rfl
    rw [hLHS]
    simp_rw [hconst]
    exact ciInf_const
  let p : Bool → ℝ := fun _ ↦ 1 / 2
  have hp_nn : ∀ j : Bool, 0 ≤ p j := fun _ ↦ by norm_num [p]
  have hp_sum : ∑ j : Bool, p j = 1 := by simp [p]
  let Q : Bool → Matrix Bool Bool ℝ := fun j ↦ if j then (1 : Matrix Bool Bool ℝ) else U
  have hQ : ∀ j : Bool, IsChannelMatrix (Q j) := fun j ↦ by
    cases j
    · exact hU
    · exact isChannelMatrix_one
  have hmid_le : R₀ (FiniteChannel.convexComb p hp_nn hp_sum Q hQ) ≤ 1 / 4 := by
    let Qmid : Matrix Bool Bool ℝ := Matrix.of fun y x ↦ ∑ j : Bool, p j * Q j y x
    have hLHS : R₀ (FiniteChannel.convexComb p hp_nn hp_sum Q hQ) =
        ⨅ rule : DecisionRule Bool Bool,
          binaryHTScenario.bayesRiskOfRule uniformBoolPrior Qmid rule := by
      dsimp [R₀]; rw [DecisionScenario.optBayesRisk_apply]; rfl
    rw [hLHS]
    refine (ciInf_le (binaryHTScenario.bddBelow_bayesRiskOfRule uniformBoolPrior Qmid)
      (DecisionRule.deterministic id)).trans ?_
    rw [DecisionScenario.bayesRiskOfRule_apply, integral_uniformBoolPrior]
    simp only [DecisionScenario.risk_apply, DecisionRule.deterministic_val, integral_dirac,
      Fintype.sum_bool, binaryHTScenario, Qmid, p, Q, U, Matrix.one_apply, Matrix.of_apply,
      reduceCtorEq, ↓reduceIte, id_eq]
    norm_num
  have hmid_sq : R₀ (FiniteChannel.convexComb p hp_nn hp_sum Q hQ) ^ 2 ≤ 1 / 16 := by
    have hnn := optBayesRisk_binaryHT_nonneg (FiniteChannel.convexComb p hp_nn hp_sum Q hQ)
    nlinarith
  have hineq := satisfiesCCV_iff.mp hccv p hp_nn hp_sum Q hQ
  have hF : FiniteChannel.ofMatrix (Q false) (hQ false) = FiniteChannel.ofMatrix U hU := rfl
  simp only [Fintype.sum_bool, p, hF, hR₀_U] at hineq
  have hT_nn : 0 ≤ R₀ (FiniteChannel.ofMatrix (Q true) (hQ true)) ^ 2 := sq_nonneg _
  linarith

/-! ### 4. Lipschitz continuity of optimal risks on fixed finite output alphabets -/

private lemma abs_ciSup_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {C : ℝ} (hfg : ∀ a, |f a - g a| ≤ C) :
    |(⨆ a, f a) - (⨆ a, g a)| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hfg a)).1, le_ciSup hg a]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hfg a)).2, le_ciSup hf a]

private lemma abs_ciInf_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    {C : ℝ} (hfg : ∀ a, |f a - g a| ≤ C) :
    |(⨅ a, f a) - (⨅ a, g a)| ≤ C := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_comm]
    refine le_ciInf fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hfg a)).1, ciInf_le hf a]
  · rw [sub_le_comm]
    refine le_ciInf fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hfg a)).2, ciInf_le hg a]

/-- Pointwise Lipschitz bound on `S.risk θ Q₁ rule - S.risk θ Q₂ rule` in the entrywise $\ell_1$
distance between matrices $Q_1, Q_2 \in \mathbb{R}^{Y \times X}$. -/
theorem DecisionScenario.abs_risk_sub_le {Θ : Type*} {X : Type u} {A Y : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace A] [Fintype Y]
    (S : DecisionScenario Θ X A) (θ : Θ) (Q₁ Q₂ : Matrix Y X ℝ) (rule : DecisionRule Y A) :
    |S.risk θ Q₁ rule - S.risk θ Q₂ rule| ≤
      S.lossBound * ∑ x : X, ∑ y : Y, |Q₁ y x - Q₂ y x| := by
  have hsub : S.risk θ Q₁ rule - S.risk θ Q₂ rule =
      ∑ x : X, ∑ y : Y, S.model θ x * (Q₁ y x - Q₂ y x) * ∫ a, S.loss θ a ∂(rule y).1 := by
    simp only [DecisionScenario.risk_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsub, Finset.mul_sum]
  calc |∑ x : X, ∑ y : Y, S.model θ x * (Q₁ y x - Q₂ y x) * ∫ a, S.loss θ a ∂(rule y).1|
      ≤ ∑ x : X, ∑ y : Y, |S.model θ x * (Q₁ y x - Q₂ y x) * ∫ a, S.loss θ a ∂(rule y).1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x : X, S.lossBound * ∑ y : Y, |Q₁ y x - Q₂ y x| := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have := (rule y).2
        have hint : |∫ a, S.loss θ a ∂(rule y).1| ≤ S.lossBound := by
          calc |∫ a, S.loss θ a ∂(rule y).1|
              = ‖∫ a, S.loss θ a ∂(rule y).1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ a, ‖S.loss θ a‖ ∂(rule y).1 := norm_integral_le_integral_norm _
            _ ≤ ∫ _, S.lossBound ∂(rule y).1 :=
                integral_mono (S.integrable_loss θ (rule y).1).norm
                  (integrable_const S.lossBound) fun a ↦ by
                    rw [Real.norm_eq_abs]; exact S.abs_loss_le_lossBound θ a
            _ = S.lossBound := by simp
        rw [abs_mul, abs_mul, abs_of_nonneg (S.model_nonneg θ x)]
        have hm : S.model θ x * |Q₁ y x - Q₂ y x| ≤ |Q₁ y x - Q₂ y x| := by
          simpa [one_mul] using
            mul_le_mul_of_nonneg_right (S.model_le_one θ x) (abs_nonneg (Q₁ y x - Q₂ y x))
        calc S.model θ x * |Q₁ y x - Q₂ y x| * |∫ a, S.loss θ a ∂(rule y).1|
            ≤ |Q₁ y x - Q₂ y x| * S.lossBound :=
              mul_le_mul hm hint (abs_nonneg _) (abs_nonneg _)
          _ = S.lossBound * |Q₁ y x - Q₂ y x| := mul_comm _ _

/-- Lipschitz bound on `S.optBayesRisk prior` across channel matrices sharing a fixed finite output
alphabet $Y$. -/
theorem DecisionScenario.abs_optBayesRisk_sub_le {Θ : Type*} {X Y : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [Fintype Y] [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (prior : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure prior]
    {Q₁ Q₂ : Matrix Y X ℝ} (hQ₁ : IsChannelMatrix Q₁) (hQ₂ : IsChannelMatrix Q₂) :
    |S.optBayesRisk prior (FiniteChannel.ofMatrix Q₁ hQ₁) -
        S.optBayesRisk prior (FiniteChannel.ofMatrix Q₂ hQ₂)| ≤
      S.lossBound * ∑ x : X, ∑ y : Y, |Q₁ y x - Q₂ y x| := by
  have := DecisionRule.nonempty Y A
  have h₁ : S.optBayesRisk prior (FiniteChannel.ofMatrix Q₁ hQ₁) =
      ⨅ rule : DecisionRule Y A, S.bayesRiskOfRule prior Q₁ rule := by
    rw [DecisionScenario.optBayesRisk_apply]; rfl
  have h₂ : S.optBayesRisk prior (FiniteChannel.ofMatrix Q₂ hQ₂) =
      ⨅ rule : DecisionRule Y A, S.bayesRiskOfRule prior Q₂ rule := by
    rw [DecisionScenario.optBayesRisk_apply]; rfl
  rw [h₁, h₂]
  refine abs_ciInf_sub_le (S.bddBelow_bayesRiskOfRule prior Q₁)
    (S.bddBelow_bayesRiskOfRule prior Q₂) fun rule ↦ ?_
  rw [DecisionScenario.bayesRiskOfRule_apply, DecisionScenario.bayesRiskOfRule_apply,
    ← integral_sub (S.integrable_risk prior Q₁ rule) (S.integrable_risk prior Q₂ rule)]
  let C : ℝ := S.lossBound * ∑ x : X, ∑ y : Y, |Q₁ y x - Q₂ y x|
  calc |∫ θ, S.risk θ Q₁ rule - S.risk θ Q₂ rule ∂prior|
      = ‖∫ θ, S.risk θ Q₁ rule - S.risk θ Q₂ rule ∂prior‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ, ‖S.risk θ Q₁ rule - S.risk θ Q₂ rule‖ ∂prior := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂prior :=
        integral_mono ((S.integrable_risk prior Q₁ rule).sub
          (S.integrable_risk prior Q₂ rule)).norm (integrable_const C) fun θ ↦ by
            rw [Real.norm_eq_abs]; exact S.abs_risk_sub_le θ Q₁ Q₂ rule
    _ = C := by simp

/-- Lipschitz bound on `S.optMinimaxRisk` across channel matrices sharing a fixed finite output
alphabet $Y$. -/
theorem DecisionScenario.abs_optMinimaxRisk_sub_le {Θ : Type*} {X Y : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [Fintype Y] [MeasurableSpace A] [Nonempty Θ] [Nonempty A]
    (S : DecisionScenario Θ X A)
    {Q₁ Q₂ : Matrix Y X ℝ} (hQ₁ : IsChannelMatrix Q₁) (hQ₂ : IsChannelMatrix Q₂) :
    |S.optMinimaxRisk (FiniteChannel.ofMatrix Q₁ hQ₁) -
        S.optMinimaxRisk (FiniteChannel.ofMatrix Q₂ hQ₂)| ≤
      S.lossBound * ∑ x : X, ∑ y : Y, |Q₁ y x - Q₂ y x| := by
  have := DecisionRule.nonempty Y A
  have h₁ : S.optMinimaxRisk (FiniteChannel.ofMatrix Q₁ hQ₁) =
      ⨅ rule : DecisionRule Y A, S.worstCaseRisk Q₁ rule := by
    rw [DecisionScenario.optMinimaxRisk_apply]; rfl
  have h₂ : S.optMinimaxRisk (FiniteChannel.ofMatrix Q₂ hQ₂) =
      ⨅ rule : DecisionRule Y A, S.worstCaseRisk Q₂ rule := by
    rw [DecisionScenario.optMinimaxRisk_apply]; rfl
  rw [h₁, h₂]
  refine abs_ciInf_sub_le (S.bddBelow_worstCaseRisk Q₁) (S.bddBelow_worstCaseRisk Q₂) fun rule ↦ ?_
  rw [DecisionScenario.worstCaseRisk_apply, DecisionScenario.worstCaseRisk_apply]
  exact abs_ciSup_sub_le (S.bddAbove_risk Q₁ rule) (S.bddAbove_risk Q₂ rule) fun θ ↦
    S.abs_risk_sub_le θ Q₁ Q₂ rule

/-! ### 5. Bridge to `ProbabilityTheory.bayesRisk` and `ProbabilityTheory.minimaxRisk` -/

/-- Markov kernel `Kernel Θ X` associated to the raw-data model $P_{X|\vartheta}$ of a
`DecisionScenario`. -/
noncomputable def DecisionScenario.toModelKernel {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [MeasurableSpace A]
    (S : DecisionScenario Θ X A) : ProbabilityTheory.Kernel Θ X where
  toFun θ := ∑ x : X, ENNReal.ofReal (S.model θ x) • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
    have hcoe : (fun θ ↦ (∑ x : X, ENNReal.ofReal (S.model θ x) • Measure.dirac x) B) =
        fun θ ↦ ∑ x : X, ENNReal.ofReal (S.model θ x) * Measure.dirac x B := by
      ext θ; simp
    rw [hcoe]
    exact Finset.measurable_sum Finset.univ fun x _ ↦
      (S.model_measurable x).ennreal_ofReal.mul_const _

/-- Pointwise evaluation of `S.toModelKernel θ` as a finite sum of weighted Dirac measures. -/
@[grind =] theorem DecisionScenario.toModelKernel_apply {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [MeasurableSpace A]
    (S : DecisionScenario Θ X A) (θ : Θ) :
    S.toModelKernel θ = ∑ x : X, ENNReal.ofReal (S.model θ x) • Measure.dirac x := by rfl

/-- `S.toModelKernel` is a Markov kernel. -/
instance DecisionScenario.isMarkovKernel_toModelKernel {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [MeasurableSpace A]
    (S : DecisionScenario Θ X A) : ProbabilityTheory.IsMarkovKernel S.toModelKernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  have hcoe : S.toModelKernel θ Set.univ =
      ∑ x : X, ENNReal.ofReal (S.model θ x) := by
    change (∑ x : X, ENNReal.ofReal (S.model θ x) • Measure.dirac x) Set.univ = _
    simp
  rw [hcoe, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ S.model_nonneg θ x, S.model_sum θ,
    ENNReal.ofReal_one]

/-- Singleton mass of `S.toModelKernel θ` at `{x}` equals `ENNReal.ofReal (S.model θ x)`. -/
@[simp, grind =] theorem DecisionScenario.toModelKernel_singleton
    {Θ : Type*} {X : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace A] (S : DecisionScenario Θ X A) (θ : Θ) (x : X) :
    S.toModelKernel θ {x} = ENNReal.ofReal (S.model θ x) := by
  classical
  change (∑ x' : X, ENNReal.ofReal (S.model θ x') • Measure.dirac x') {x} =
    ENNReal.ofReal (S.model θ x)
  simp [Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply]

private noncomputable def decisionRuleEquivMarkovKernel (Y A : Type*)
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [MeasurableSpace A] :
    DecisionRule Y A ≃ {κ : Kernel Y A // IsMarkovKernel κ} where
  toFun rule := ⟨{ toFun := fun y ↦ (rule y).1, measurable' := Measurable.of_discrete },
    ⟨fun y ↦ (rule y).2⟩⟩
  invFun κ := fun y ↦ ⟨κ.1 y, κ.2.isProbabilityMeasure y⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext <| Kernel.ext fun _ ↦ rfl

private lemma lintegral_comp_toKernel_toModelKernel
    {Θ : Type*} {X Y : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [MeasurableSpace A]
    (S : DecisionScenario Θ X A) (hloss : ∀ θ a, 0 ≤ S.loss θ a)
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q)
    (κ : Kernel Y A) [hκ : IsMarkovKernel κ] (θ : Θ) :
    ∫⁻ a, ENNReal.ofReal (S.loss θ a) ∂((κ ∘ₖ (hQ.toKernel ∘ₖ S.toModelKernel)) θ) =
      ENNReal.ofReal (S.risk θ Q fun y ↦ ⟨κ y, hκ.isProbabilityMeasure y⟩) := by
  have hPY : ∀ y : Y, (hQ.toKernel ∘ₖ S.toModelKernel) θ {y} =
      ENNReal.ofReal (∑ x : X, S.model θ x * Q y x) := fun y ↦ by
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype]
    simp_rw [hQ.toKernel_singleton, S.toModelKernel_singleton]
    have hmul : ∀ x : X, ENNReal.ofReal (Q y x) * ENNReal.ofReal (S.model θ x) =
        ENNReal.ofReal (S.model θ x * Q y x) := fun x ↦ by
      rw [mul_comm, ← ENNReal.ofReal_mul (S.model_nonneg θ x)]
    simp_rw [hmul]
    exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x)).symm
  rw [Kernel.lintegral_comp _ _ _ (S.measurable_loss_right θ).ennreal_ofReal, lintegral_fintype]
  simp_rw [hPY]
  have hterm : ∀ y : Y,
      (∫⁻ a, ENNReal.ofReal (S.loss θ a) ∂κ y) * ENNReal.ofReal (∑ x : X, S.model θ x * Q y x) =
        ENNReal.ofReal ((∑ x : X, S.model θ x * Q y x) * ∫ a, S.loss θ a ∂κ y) := fun y ↦ by
    have := hκ.isProbabilityMeasure y
    rw [← ofReal_integral_eq_lintegral_ofReal (S.integrable_loss θ (κ y))
      (Filter.Eventually.of_forall (hloss θ)), mul_comm,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x))
    (integral_nonneg (hloss θ)), S.risk_eq_sum_out]

private lemma ofReal_ciInf_eq_iInf_ofReal {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (⨅ a, f a) = ⨅ a, ENNReal.ofReal (f a) := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨a, rfl⟩; exact hf_nn a⟩
  refine le_antisymm ?_ ?_
  · exact le_iInf fun a ↦ ENNReal.ofReal_le_ofReal (ciInf_le hbdd a)
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    let z : ℝ≥0∞ := ⨅ a, ENNReal.ofReal (f a)
    have hz_top : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ a₀)
    have hle : z.toReal ≤ ⨅ a, f a := le_ciInf fun a ↦ by
      have ha : z ≤ ENNReal.ofReal (f a) := iInf_le _ a
      simpa [ENNReal.toReal_ofReal (hf_nn a)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
    calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz_top).symm
      _ ≤ ENNReal.ofReal (⨅ a, f a) := ENNReal.ofReal_le_ofReal hle

private lemma ofReal_ciSup_eq_iSup_ofReal {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) {B : ℝ} (hf_bdd : ∀ a, f a ≤ B) :
    ENNReal.ofReal (⨆ a, f a) = ⨆ a, ENNReal.ofReal (f a) := by
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨a, rfl⟩; exact hf_bdd a⟩
  refine le_antisymm ?_ ?_
  · let w : ℝ≥0∞ := ⨆ a, ENNReal.ofReal (f a)
    have hw_le : w ≤ ENNReal.ofReal B := iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (hf_bdd a)
    have hw_top : w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw_le
    have hle : ⨆ a, f a ≤ w.toReal := ciSup_le fun a ↦ by
      have ha : ENNReal.ofReal (f a) ≤ w := le_iSup (fun a' ↦ ENNReal.ofReal (f a')) a
      simpa [ENNReal.toReal_ofReal (hf_nn a)] using ENNReal.toReal_mono hw_top ha
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hw_top)
  · exact iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd a)

/-- When `S.loss` is nonnegative and the input and output alphabets carry discrete measurable
spaces, `ENNReal.ofReal (S.optBayesRisk prior (FiniteChannel.ofMatrix Q hQ))` equals Mathlib's
`ProbabilityTheory.bayesRisk` for the composed experiment `hQ.toKernel ∘ₖ S.toModelKernel`. -/
theorem DecisionScenario.ofReal_optBayesRisk_eq_bayesRisk
    {Θ : Type*} {X Y : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace A] [Nonempty A]
    (S : DecisionScenario Θ X A) (hloss : ∀ θ a, 0 ≤ S.loss θ a)
    (prior : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure prior]
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) :
    ENNReal.ofReal (S.optBayesRisk prior (FiniteChannel.ofMatrix Q hQ)) =
      ProbabilityTheory.bayesRisk (fun θ a ↦ ENNReal.ofReal (S.loss θ a))
        (hQ.toKernel ∘ₖ S.toModelKernel) prior := by
  have := DecisionRule.nonempty Y A
  have hrisk_nn : ∀ (θ : Θ) (rule : DecisionRule Y A), 0 ≤ S.risk θ Q rule := fun θ rule ↦ by
    rw [DecisionScenario.risk_apply]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x)) (integral_nonneg (hloss θ))
  have hbayes_nn : ∀ rule : DecisionRule Y A, 0 ≤ S.bayesRiskOfRule prior Q rule := fun rule ↦ by
    rw [DecisionScenario.bayesRiskOfRule_apply]
    exact integral_nonneg fun θ ↦ hrisk_nn θ rule
  have hLHS : S.optBayesRisk prior (FiniteChannel.ofMatrix Q hQ) =
      ⨅ rule : DecisionRule Y A, S.bayesRiskOfRule prior Q rule := by
    rw [DecisionScenario.optBayesRisk_apply]; rfl
  rw [hLHS, ofReal_ciInf_eq_iInf_ofReal hbayes_nn, ProbabilityTheory.bayesRisk, iInf_subtype']
  conv_rhs => rw [← (decisionRuleEquivMarkovKernel Y A).iInf_comp]
  refine iInf_congr fun rule ↦ ?_
  dsimp only [ProbabilityTheory.avgRisk]
  have : IsMarkovKernel ((decisionRuleEquivMarkovKernel Y A) rule).1 :=
    ((decisionRuleEquivMarkovKernel Y A) rule).2
  have hpt : ∀ θ : Θ,
      ∫⁻ a, ENNReal.ofReal (S.loss θ a)
        ∂((((decisionRuleEquivMarkovKernel Y A) rule).1 ∘ₖ (hQ.toKernel ∘ₖ S.toModelKernel)) θ) =
        ENNReal.ofReal (S.risk θ Q rule) :=
    lintegral_comp_toKernel_toModelKernel S hloss hQ ((decisionRuleEquivMarkovKernel Y A) rule).1
  simp_rw [hpt]
  rw [DecisionScenario.bayesRiskOfRule_apply,
    ofReal_integral_eq_lintegral_ofReal (S.integrable_risk prior Q rule)
      (Filter.Eventually.of_forall fun θ ↦ hrisk_nn θ rule)]

/-- When `S.loss` is nonnegative and the input and output alphabets carry discrete measurable
spaces, `ENNReal.ofReal (S.optMinimaxRisk (FiniteChannel.ofMatrix Q hQ))` equals Mathlib's
`ProbabilityTheory.minimaxRisk` for the composed experiment `hQ.toKernel ∘ₖ S.toModelKernel`. -/
theorem DecisionScenario.ofReal_optMinimaxRisk_eq_minimaxRisk
    {Θ : Type*} {X Y : Type u} {A : Type*}
    [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace A] [Nonempty Θ] [Nonempty A]
    (S : DecisionScenario Θ X A) (hloss : ∀ θ a, 0 ≤ S.loss θ a)
    {Q : Matrix Y X ℝ} (hQ : IsChannelMatrix Q) :
    ENNReal.ofReal (S.optMinimaxRisk (FiniteChannel.ofMatrix Q hQ)) =
      ProbabilityTheory.minimaxRisk (fun θ a ↦ ENNReal.ofReal (S.loss θ a))
        (hQ.toKernel ∘ₖ S.toModelKernel) := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have := DecisionRule.nonempty Y A
  have hrisk_nn : ∀ (θ : Θ) (rule : DecisionRule Y A), 0 ≤ S.risk θ Q rule := fun θ rule ↦ by
    rw [DecisionScenario.risk_apply]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (S.model_nonneg θ x) (hQ.nonneg y x)) (integral_nonneg (hloss θ))
  have hwc_nn : ∀ rule : DecisionRule Y A, 0 ≤ S.worstCaseRisk Q rule := fun rule ↦ by
    rw [DecisionScenario.worstCaseRisk_apply]
    exact (hrisk_nn θ₀ rule).trans (le_ciSup (S.bddAbove_risk Q rule) θ₀)
  have hLHS : S.optMinimaxRisk (FiniteChannel.ofMatrix Q hQ) =
      ⨅ rule : DecisionRule Y A, S.worstCaseRisk Q rule := by
    rw [DecisionScenario.optMinimaxRisk_apply]; rfl
  rw [hLHS, ofReal_ciInf_eq_iInf_ofReal hwc_nn, ProbabilityTheory.minimaxRisk, iInf_subtype']
  conv_rhs => rw [← (decisionRuleEquivMarkovKernel Y A).iInf_comp]
  refine iInf_congr fun rule ↦ ?_
  have : IsMarkovKernel ((decisionRuleEquivMarkovKernel Y A) rule).1 :=
    ((decisionRuleEquivMarkovKernel Y A) rule).2
  have hpt : ∀ θ : Θ,
      ∫⁻ a, ENNReal.ofReal (S.loss θ a)
        ∂((((decisionRuleEquivMarkovKernel Y A) rule).1 ∘ₖ (hQ.toKernel ∘ₖ S.toModelKernel)) θ) =
        ENNReal.ofReal (S.risk θ Q rule) :=
    lintegral_comp_toKernel_toModelKernel S hloss hQ ((decisionRuleEquivMarkovKernel Y A) rule).1
  simp_rw [hpt]
  rw [DecisionScenario.worstCaseRisk_apply,
    ofReal_ciSup_eq_iSup_ofReal (fun θ ↦ hrisk_nn θ rule)
      (fun θ ↦ (le_abs_self _).trans (S.abs_risk_le θ hQ rule))]

end Papers.arxiv_2605_02319

end
