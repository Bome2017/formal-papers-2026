module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_20739.CyclicRepetitionTrajectories

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Cyclic Repetition: Genuine `iIndepFun` Convergence

Instantiates the decoded PGC-CR estimator variance bound and convergence
theorems on the genuine `ProbabilityTheory.iIndepFun`
trajectories `pgcCrTraj` defined in `CyclicRepetitionTrajectories.lean` with uniform random
`(n - s)`-of-`n` non-straggler subsets `J t`, for `c = 1` and `c = 2`, without any
`[SecondCountableTopology E]` assumption.

## Main declarations

* `Papers.arxiv_2607_20739.cr_decoded_unbiased_aux`: exact unbiasedness inner-product identity
  comparing the decoded straggler estimator `pgcCrDecodedGradByHolder` with the full average over
  `range (n * c)`.
* `Papers.arxiv_2607_20739.cr_decoded_second_moment_of_cross`: second-moment variance bound
  for `pgcCrDecodedGradByHolder` over uniform straggler sets `J t` with effective factor
  `ξ_eff = (n / (n - s)) * ξ`.
* `Papers.arxiv_2607_20739.lemma_cr2_decoded_iIndepFun_c1`,
  `Papers.arxiv_2607_20739.lemma_cr2_decoded_iIndepFun_c2`: genuine `iIndepFun` Lemma 4
  (`pgcCrTraj`) second-moment bounds for `c = 1` and `c = 2`.
* `Papers.arxiv_2607_20739.theorem_cr_real_decoded_c1_general_lr`,
  `Papers.arxiv_2607_20739.theorem_cr_real_decoded_c1`,
  `Papers.arxiv_2607_20739.theorem_cr_real_decoded_c2_general_lr`,
  `Papers.arxiv_2607_20739.theorem_cr_real_decoded_c2`: geometric convergence bounds on genuine
  `iIndepFun` decoded `pgcCrTraj` trajectories (`c = 1` and `c = 2`).

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section V-B, Section V-C, and Appendix F: full stochastic trajectory convergence
  for decoded PGC-CR with `c = 1` and `c = 2` (`κ = 0` and `κ = 1`), combined with
  `cr_c2_loo_inner_bounds` and `theorem_cr_decoded_general_lr`.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

section PGCCRDecodedConvergence

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Ωs]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma memLp_finset_sum_cr {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_L2 : MemLp (f a) 2 P := hf a (mem_insert_self a s)
    have hs_L2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ sum_insert ha
    rw [hrew]
    exact ha_L2.add hs_L2

private lemma hκ_bd_c1 {n s : ℕ} (hn : 0 < n) (hs : s < n) {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    ((n * 1 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ + 2 * (0 : ℝ) * ξ ≤
      ((n * 1 : ℕ) : ℝ) * (((n * 1 : ℕ) : ℝ) + ξ) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hns_real : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.sub_pos_of_lt hs)
  have hdiv_le : (n : ℝ) / ((n - s : ℕ) : ℝ) ≤ (n : ℝ) :=
    div_le_self (by positivity) hns_real
  have hmul_le : (n : ℝ) / ((n - s : ℕ) : ℝ) * ξ ≤ (n : ℝ) * ξ :=
    mul_le_mul_of_nonneg_right hdiv_le hξ0
  have hn_sq : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  simp only [mul_one, mul_zero, zero_mul, add_zero]
  nlinarith

private lemma hκ_bd_c2 {n s : ℕ} (hn : 0 < n) (hs : s < n) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ((n * 2 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ + 2 * (1 : ℝ) * ξ ≤
      ((n * 2 : ℕ) : ℝ) * (((n * 2 : ℕ) : ℝ) + ξ) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hns_real : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.sub_pos_of_lt hs)
  have hdiv_le : (n : ℝ) / ((n - s : ℕ) : ℝ) ≤ (n : ℝ) :=
    div_le_self (by positivity) hns_real
  have hmul_le : (n : ℝ) / ((n - s : ℕ) : ℝ) * ξ ≤ (n : ℝ) * ξ :=
    mul_le_mul_of_nonneg_right hdiv_le hξ0
  push_cast
  nlinarith

omit [CompleteSpace E] in
/-- Unbiasedness inner-product identity for the decoded PGC-CR estimator `pgcCrDecodedGradByHolder`
over uniform random `(n - s)`-of-`n` non-straggler subsets `J t`, for any `c > 0` and `s < n`. -/
theorem cr_decoded_unbiased_aux [IsProbabilityMeasure P] {n s c : ℕ}
    (hs : s < n) (hc : 0 < c) {L ξ η : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (β₀ : E) (t : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let gHat : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s c t (J t ω)
        (fun step i r ↦ G i (β step ω) (Z step i r ω))
    let gBar : Ω → E := fun ω ↦
      ((n * c : ℕ) : ℝ)⁻¹ • ∑ m ∈ range (n * c),
        G (m / c) (β (pgcCrEvalStep c t (m / c) (m % c)) ω)
          (Z (pgcCrEvalStep c t (m / c) (m % c)) (m / c) (m % c) ω)
    Integrable (fun ω ↦ ⟪gradF (β t ω), gHat ω⟫) P ∧
      Integrable (fun ω ↦ ⟪gradF (β t ω), gBar ω⟫) P ∧
      ∫ ω, ⟪gradF (β t ω), gHat ω⟫ ∂P = ∫ ω, ⟪gradF (β t ω), gBar ω⟫ ∂P := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c t K (gEval ω)
  let gHat : Ω → E := fun ω ↦ fK (J t ω) ω
  let gBar : Ω → E := fun ω ↦
    ((n * c : ℕ) : ℝ)⁻¹ • ∑ m ∈ range (n * c),
      G (m / c) (β (pgcCrEvalStep c t (m / c) (m % c)) ω)
        (Z (pgcCrEvalStep c t (m / c) (m % c)) (m / c) (m % c) ω)
  let S := (range n).powersetCard (n - s)
  have hgrad_t_L2 : MemLp (fun ω ↦ gradF (β t ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth
      (pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
        η β₀ t)
  have hfK_L2 : ∀ K, MemLp (fK K) 2 P := fun K ↦
    pgcCrDecoded_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ t K
  have hY_int : ∀ K ∈ S, Integrable (fun ω ↦ ⟪gradF (β t ω), fK K ω⟫) P := fun K _ ↦
    integrable_inner_of_memLp hgrad_t_L2 (hfK_L2 K)
  have hY_indep : ∀ K ∈ S, IndepFun (J t) (fun ω ↦ ⟪gradF (β t ω), fK K ω⟫) P := by
    intro K _
    have hne : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
      have h0 : P Set.univ = 0 := by rw [hemp, measure_empty]
      simp at h0
    obtain ⟨ω₀⟩ := hne
    let S_blk : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := {idx | idx ≠ Sum.inr t}
    have hW_meas : ∀ idx, Measurable (pgcCrJointSource Z J idx) := by
      rintro (⟨step, i, r⟩ | u)
      · change Measurable (fun ω ↦ pgcCrJointSource Z J (Sum.inl (step, i, r)) ω)
        simp_rw [pgcCrJointSource_inl]
        exact measurable_inl.comp (hZ_meas step i r)
      · change Measurable (fun ω ↦ pgcCrJointSource Z J (Sum.inr u) ω)
        simp_rw [pgcCrJointSource_inr]
        exact measurable_inr.comp (hJ_meas u)
    have hβ_sm : ∀ step ≤ t,
        StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
          (β step) := by
      intro step hstep
      refine (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J step).mono ?_
      refine TauCeti.Probability.blockSigma_mono ?_
      rintro idx (⟨_, rfl, _⟩ | ⟨k, rfl, hk⟩) heq
      · cases heq
      · cases heq
        omega
    have hZ_meas_blk : ∀ step i r,
        Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
          (Z step i r) := by
      intro step i r
      let retZ : Ωs ⊕ Finset ℕ → Ωs := Sum.elim id (fun _ ↦ Z 0 0 0 ω₀)
      have hretZ : Measurable retZ := measurable_id.sumElim measurable_const
      have hmem : Sum.inl (step, i, r) ∈ S_blk := by simp [S_blk]
      have hcomp := hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := pgcCrJointSource Z J) (i := Sum.inl (step, i, r)) hmem)
      simpa [retZ, Function.comp_def, pgcCrJointSource_inl] using hcomp
    have hβt_sm :
        StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
          (β t) := hβ_sm t le_rfl
    have hfK_sm :
        StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
          (fK K) := by
      have hterm : ∀ j ∈ K, ∀ l ∈ range c,
          StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
            (fun ω ↦ G ((j + pgcSlot c t l) % n) (β (t - l) ω)
              (Z (t - l) ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω)) := by
        intro j _ l _
        exact (hG_sm _).comp_measurable
          ((hβ_sm (t - l) (Nat.sub_le t l)).measurable.prodMk (hZ_meas_blk _ _ _))
      have hsum_sm :
          StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
            (fun ω ↦ ∑ j ∈ K, ∑ l ∈ range c,
              G ((j + pgcSlot c t l) % n) (β (t - l) ω)
                (Z (t - l) ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω)) :=
        Finset.stronglyMeasurable_fun_sum K fun j hj ↦
          Finset.stronglyMeasurable_fun_sum (range c) fun l hl ↦ hterm j hj l hl
      have hrew : fK K = fun ω ↦ (1 / ((n : ℝ) * pgcCrMu n s c)) •
          ∑ j ∈ K, ∑ l ∈ range c,
            G ((j + pgcSlot c t l) % n) (β (t - l) ω)
              (Z (t - l) ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω) := by
        ext ω
        dsimp only [fK, gEval]
        rw [pgcCrDecodedGradByHolder_def]
        simp_rw [pgcCrWorkerGradByHolder_def]
      rw [hrew]
      exact hsum_sm.const_smul _
    have hinner_meas :
        Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_blk]
          (fun ω ↦ ⟪gradF (β t ω), fK K ω⟫) :=
      ((hsmooth.continuous_grad.comp_stronglyMeasurable hβt_sm).inner hfK_sm).measurable
    have hind_W := indepFun_blockSigma_singleton hJoint_indep hW_meas
      (show Sum.inr t ∉ S_blk by simp [S_blk]) hinner_meas
    have hretJ :
        Measurable (Sum.elim (fun _ : Ωs ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
      measurable_const.sumElim measurable_id
    simpa [Function.comp_def, pgcCrJointSource_inr] using
      (hind_W.comp measurable_id hretJ).symm
  have hpow := integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas t) (hJ_map t)
    hY_int hY_indep
  have hgBar_L2 : MemLp gBar 2 P := by
    refine (memLp_finset_sum_cr (range (n * c)) fun m _ ↦ ?_).const_smul _
    exact (pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ (pgcCrEvalStep c t (m / c) (m % c)) (m / c) (m % c)).1
  have hgBar_inner_int : Integrable (fun ω ↦ ⟪gradF (β t ω), gBar ω⟫) P :=
    integrable_inner_of_memLp hgrad_t_L2 hgBar_L2
  have havg_eq : ∀ ω, (S.card : ℝ)⁻¹ * ∑ K ∈ S, ⟪gradF (β t ω), fK K ω⟫ =
      ⟪gradF (β t ω), gBar ω⟫ := by
    intro ω
    rw [← inner_sum, ← real_inner_smul_right]
    have hunb := pgcCrByHolder_unbiased_over_stragglers hs hc (gEval ω) (t := t)
    dsimp only [S] at hunb ⊢
    rw [hunb]
    congr 1
    rw [pgcCrAvgGradByHolder_def]
    dsimp only [gBar]
    rw [← sum_range_mul_eq_sum_range n c hc (fun i r ↦ gEval ω (pgcCrEvalStep c t i r) i r)]
  refine ⟨hpow.1, hgBar_inner_int, ?_⟩
  rw [hpow.2, ← integral_sum_finset S hY_int, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall havg_eq)

/-- Second-moment variance bound for the decoded PGC-CR estimator over uniform random
`(n - s)`-of-`n` non-straggler subsets `J t`, conditional on non-positive gradient-noise cross
terms across evaluation steps up to `t`. -/
theorem cr_decoded_second_moment_of_cross [IsProbabilityMeasure P] {n s c : ℕ}
    (hn : 0 < n) (hs : s < n) (hc : 0 < c) {L ξ η : ℝ}
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (β₀ : E) (t : ℕ)
    (hcross_eval : ∀ u ≤ t, ∀ i ∈ range n, ∀ r ∈ range c,
      let β := pgcCrTraj n s c η β₀ G Z J
      let st := pgcCrEvalStep c t i r
      Integrable (fun ω ↦ ⟪gradF (β u ω), G i (β st ω) (Z st i r ω) - gradF (β st ω)⟫) P ∧
        ∫ ω, ⟪gradF (β u ω), G i (β st ω) (Z st i r ω) - gradF (β st ω)⟫ ∂P ≤ 0) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let gHat : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s c t (J t ω)
        (fun step i r ↦ G i (β step ω) (Z step i r ω))
    Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P ∧
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
        ((((n * c : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * c : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range c,
            ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c t K (gEval ω)
  let wBar : Ω → E := fun ω ↦ pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) (gEval ω)
  let w : ℕ → Ω → E := fun j ω ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t (gEval ω) j
  let α : ℝ := stragglerAlpha n s
  let S := (range n).powersetCard (n - s)
  have hfK_L2 : ∀ K, MemLp (fK K) 2 P := fun K ↦
    pgcCrDecoded_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ t K
  have hY_int : ∀ K ∈ S, Integrable (fun ω ↦ ‖fK K ω‖ ^ 2) P := fun K _ ↦
    (hfK_L2 K).integrable_norm_pow (by norm_num)
  have hY_indep : ∀ K ∈ S, IndepFun (J t) (fun ω ↦ ‖fK K ω‖ ^ 2) P := by
    intro K _
    have hind := pgcCrDecoded_indepFun_J (n := n) (s := s) (c := c) (η := η) (β₀ := β₀)
      hG_sm hZ_meas hJ_meas hJoint_indep t K
    exact (hind.comp measurable_id measurable_snd).comp measurable_id
      ((continuous_pow 2).comp continuous_norm).measurable
  have hpow := integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas t) (hJ_map t)
    hY_int hY_indep
  have heval_L2 : ∀ step i r,
      MemLp (fun ω ↦ G i (β step ω) (Z step i r ω)) 2 P ∧
        MemLp (fun ω ↦ gradF (β step ω)) 2 P :=
    pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀
  have hm_eval_sq : ∀ step, Integrable (fun ω ↦ ‖gradF (β step ω)‖ ^ 2) P := fun step ↦
    (heval_L2 step 0 0).2.integrable_norm_pow (by norm_num)
  have hwBar_sq : Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P := by
    have hwBar_L2 : MemLp wBar 2 P := by
      have hrew : wBar = fun ω ↦ ((n * c : ℕ) : ℝ)⁻¹ •
          ∑ p ∈ range n ×ˢ range c, gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2 := by
        ext ω
        dsimp only [wBar]
        rw [pgcCrAvgGradByHolder_def, ← sum_product']
      rw [hrew]
      exact (memLp_finset_sum_cr (range n ×ˢ range c) fun p _ ↦
        (heval_L2 (pgcCrEvalStep c t p.1 p.2) p.1 p.2).1).const_smul _
    exact hwBar_L2.integrable_norm_pow (by norm_num)
  have hw_L2 : ∀ j, MemLp (w j) 2 P := by
    intro j
    have hrew : w j = fun ω ↦ (c : ℝ)⁻¹ • ∑ l ∈ range c,
        G ((j + pgcSlot c t l) % n) (β (t - l) ω)
          (Z (t - l) ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω) := by
      ext ω
      dsimp only [w]
      rw [pgcCrWorkerGradByHolder_def]
    rw [hrew]
    exact (memLp_finset_sum_cr (range c) fun l _ ↦ (heval_L2 (t - l) _ _).1).const_smul _
  have hw_sq : ∀ j, Integrable (fun ω ↦ ‖w j ω‖ ^ 2) P := fun j ↦
    (hw_L2 j).integrable_norm_pow (by norm_num)
  have hbar_bound :
      ∫ ω, ‖wBar ω‖ ^ 2 ∂P ≤
        ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range c,
            ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P := by
    let gB : ℕ × ℕ → Ω → E := fun p ω ↦ gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2
    let mB : ℕ × ℕ → Ω → E := fun p ω ↦ gradF (β (pgcCrEvalStep c t p.1 p.2) ω)
    have hδB_L2 : ∀ p, MemLp (fun ω ↦ gB p ω - mB p ω) 2 P := fun p ↦
      (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
        hJoint_indep η β₀ t p.1 p.2).2.1
    have hδB_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖gB p ω - mB p ω‖ ^ 2) P :=
      fun p _ ↦ (hδB_L2 p).integrable_norm_pow (by norm_num)
    have hsum_mB_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range c, mB p ω‖ ^ 2) P :=
      (memLp_finset_sum_cr (range n ×ˢ range c) fun p _ ↦
        (heval_L2 _ 0 0).2).integrable_norm_pow (by norm_num)
    have hcross_δB :
        Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
          ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
          ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫) ∂P ≤ 0 := by
      have hpair : ∀ p ∈ range n ×ˢ range c, ∀ q ∈ (range n ×ˢ range c).erase p,
          Integrable (fun ω ↦ ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫) P ∧
          ∫ ω, ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫ ∂P = 0 := by
        intro p _ q hq
        have hpq : p ≠ q := (mem_erase.1 hq).1.symm
        exact pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
          hJ_meas hJ_map hJoint_indep η β₀ t hpq
      refine ⟨integrable_sum_finset _ fun p hp ↦
        integrable_sum_finset _ fun q hq ↦ (hpair p hp q hq).1, ?_⟩
      rw [integral_sum_finset _ fun p hp ↦
        integrable_sum_finset _ fun q hq ↦ (hpair p hp q hq).1]
      refine le_of_eq (sum_eq_zero fun p hp ↦ ?_)
      rw [integral_sum_finset _ fun q hq ↦ (hpair p hp q hq).1]
      exact sum_eq_zero fun q hq ↦ (hpair p hp q hq).2
    have hcross_mB :
        Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c,
          ⟪∑ q ∈ range n ×ˢ range c, mB q ω, gB p ω - mB p ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c,
          ⟪∑ q ∈ range n ×ˢ range c, mB q ω, gB p ω - mB p ω⟫) ∂P ≤ 0 := by
      have hpair : ∀ q ∈ range n ×ˢ range c, ∀ p ∈ range n ×ˢ range c,
          Integrable (fun ω ↦ ⟪mB q ω, gB p ω - mB p ω⟫) P ∧
          ∫ ω, ⟪mB q ω, gB p ω - mB p ω⟫ ∂P ≤ 0 := by
        intro q _ p hp
        rcases mem_product.1 hp with ⟨hi, hr⟩
        exact hcross_eval (pgcCrEvalStep c t q.1 q.2) (pgcCrEvalStep_le c t q.1 q.2) p.1 hi p.2 hr
      have hterm : ∀ p ∈ range n ×ˢ range c,
          Integrable (fun ω ↦ ⟪∑ q ∈ range n ×ˢ range c, mB q ω, gB p ω - mB p ω⟫) P := by
        intro p hp
        refine (integrable_sum_finset _ fun q hq ↦ (hpair q hq p hp).1).congr
          (Filter.Eventually.of_forall fun ω ↦ by simp [sum_inner])
      refine ⟨integrable_sum_finset _ hterm, ?_⟩
      rw [integral_sum_finset _ hterm]
      refine sum_nonpos fun p hp ↦ ?_
      have hrew : (fun ω ↦ ⟪∑ q ∈ range n ×ˢ range c, mB q ω, gB p ω - mB p ω⟫) =
          fun ω ↦ ∑ q ∈ range n ×ˢ range c, ⟪mB q ω, gB p ω - mB p ω⟫ :=
        funext fun ω ↦ by simp [sum_inner]
      rw [hrew, integral_sum_finset _ fun q hq ↦ (hpair q hq p hp).1]
      exact sum_nonpos fun q hq ↦ (hpair q hq p hp).2
    have hvarB : ∀ p ∈ range n ×ˢ range c,
        ∫ ω, ‖gB p ω - mB p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖mB p ω‖ ^ 2 ∂P := fun p _ ↦
      (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
        hJoint_indep η β₀ t p.1 p.2).2.2
    have hlem := lemma_cr2_estimator_of_nonpos (n := n) (c := c) (g := gB) (m := mB)
      (fun p _ ↦ hm_eval_sq _) hδB_sq hsum_mB_sq hcross_δB hcross_mB hvarB
    have hrew_wBar : ∀ ω, ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, gB (i, j) ω =
        wBar ω := by
      intro ω
      dsimp only [wBar, gB]
      rw [pgcCrAvgGradByHolder_def]
    dsimp only [mB] at hlem
    simp_rw [hrew_wBar] at hlem
    exact hlem
  have hw_bound : ∀ j ∈ range n,
      ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
        (((c : ℝ) + ξ) / (c : ℝ) ^ 2) *
          ∑ l ∈ range c, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P := by
    intro j _
    let iW : ℕ → ℕ := fun l ↦ (j + pgcSlot c t l) % n
    let rW : ℕ → ℕ := fun l ↦ pgcSlot c t l
    let gW : ℕ → Ω → E := fun l ω ↦ gEval ω (t - l) (iW l) (rW l)
    let mW : ℕ → Ω → E := fun l ω ↦ gradF (β (t - l) ω)
    have hδW_L2 : ∀ l ∈ range c, MemLp (fun ω ↦ gW l ω - mW l ω) 2 P := by
      intro l hl
      have hst := pgcCrEvalStep_pgcSlot hc t n j (mem_range.1 hl)
      have h := pgcCrEval_memLp_and_var (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp hG_var
        hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t (iW l) (rW l)
      dsimp only at h
      simpa only [hst, β, gW, mW, gEval, iW, rW] using h.2.1
    have hδW_sq : ∀ l ∈ range c, Integrable (fun ω ↦ ‖gW l ω - mW l ω‖ ^ 2) P := fun l hl ↦
      (hδW_L2 l hl).integrable_norm_pow (by norm_num)
    have hsum_mW_sq : Integrable (fun ω ↦ ‖∑ l ∈ range c, mW l ω‖ ^ 2) P :=
      (memLp_finset_sum_cr (range c) fun l _ ↦ (heval_L2 _ 0 0).2).integrable_norm_pow
        (by norm_num)
    have hcross_δW :
        Integrable (fun ω ↦ ∑ l₁ ∈ range c, ∑ l₂ ∈ (range c).erase l₁,
          ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫) P ∧
        ∫ ω, (∑ l₁ ∈ range c, ∑ l₂ ∈ (range c).erase l₁,
          ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫) ∂P ≤ 0 := by
      have hpair : ∀ l₁ ∈ range c, ∀ l₂ ∈ (range c).erase l₁,
          Integrable (fun ω ↦ ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫) P ∧
          ∫ ω, ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫ ∂P = 0 := by
        intro l₁ hl₁ l₂ hl₂
        have hl1_lt : l₁ < c := mem_range.1 hl₁
        have hl2_lt : l₂ < c := mem_range.1 (mem_of_mem_erase hl₂)
        have hne_l : l₁ ≠ l₂ := (mem_erase.1 hl₂).1.symm
        have hne_pair : (iW l₁, rW l₁) ≠ (iW l₂, rW l₂) := fun heq ↦
          hne_l (pgcSlot_inj hc t hl1_lt hl2_lt (Prod.mk.inj heq).2)
        have hst1 := pgcCrEvalStep_pgcSlot hc t n j hl1_lt
        have hst2 := pgcCrEvalStep_pgcSlot hc t n j hl2_lt
        have h := pgcCr_cross_delta_eq_zero (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp
          hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t hne_pair
        dsimp only at h
        simpa only [hst1, hst2, β, gW, mW, gEval, iW, rW] using h
      refine ⟨integrable_sum_finset _ fun l₁ hl₁ ↦
        integrable_sum_finset _ fun l₂ hl₂ ↦ (hpair l₁ hl₁ l₂ hl₂).1, ?_⟩
      rw [integral_sum_finset _ fun l₁ hl₁ ↦
        integrable_sum_finset _ fun l₂ hl₂ ↦ (hpair l₁ hl₁ l₂ hl₂).1]
      refine le_of_eq (sum_eq_zero fun l₁ hl₁ ↦ ?_)
      rw [integral_sum_finset _ fun l₂ hl₂ ↦ (hpair l₁ hl₁ l₂ hl₂).1]
      exact sum_eq_zero fun l₂ hl₂ ↦ (hpair l₁ hl₁ l₂ hl₂).2
    have hcross_mW :
        Integrable (fun ω ↦ ∑ l ∈ range c, ⟪∑ k ∈ range c, mW k ω, gW l ω - mW l ω⟫) P ∧
        ∫ ω, (∑ l ∈ range c, ⟪∑ k ∈ range c, mW k ω, gW l ω - mW l ω⟫) ∂P ≤ 0 := by
      have hpair : ∀ k ∈ range c, ∀ l ∈ range c,
          Integrable (fun ω ↦ ⟪mW k ω, gW l ω - mW l ω⟫) P ∧
          ∫ ω, ⟪mW k ω, gW l ω - mW l ω⟫ ∂P ≤ 0 := by
        intro k _ l hl
        have hl_lt : l < c := mem_range.1 hl
        have hiW : iW l ∈ range n := mem_range.2 (Nat.mod_lt _ hn)
        have hrW : rW l ∈ range c := mem_range.2 (pgcSlot_lt hc t l)
        have hst := pgcCrEvalStep_pgcSlot hc t n j hl_lt
        have h := hcross_eval (t - k) (Nat.sub_le t k) (iW l) hiW (rW l) hrW
        dsimp only at h
        simpa only [hst, β, gW, mW, gEval, iW, rW] using h
      have hterm : ∀ l ∈ range c,
          Integrable (fun ω ↦ ⟪∑ k ∈ range c, mW k ω, gW l ω - mW l ω⟫) P := by
        intro l hl
        refine (integrable_sum_finset _ fun k hk ↦ (hpair k hk l hl).1).congr
          (Filter.Eventually.of_forall fun ω ↦ by simp [sum_inner])
      refine ⟨integrable_sum_finset _ hterm, ?_⟩
      rw [integral_sum_finset _ hterm]
      refine sum_nonpos fun l hl ↦ ?_
      have hrew : (fun ω ↦ ⟪∑ k ∈ range c, mW k ω, gW l ω - mW l ω⟫) =
          fun ω ↦ ∑ k ∈ range c, ⟪mW k ω, gW l ω - mW l ω⟫ :=
        funext fun ω ↦ by simp [sum_inner]
      rw [hrew, integral_sum_finset _ fun k hk ↦ (hpair k hk l hl).1]
      exact sum_nonpos fun k hk ↦ (hpair k hk l hl).2
    have hvarW : ∀ l ∈ range c,
        ∫ ω, ‖gW l ω - mW l ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖mW l ω‖ ^ 2 ∂P := by
      intro l hl
      have hst := pgcCrEvalStep_pgcSlot hc t n j (mem_range.1 hl)
      have h := (pgcCrEval_memLp_and_var (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp
        hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t (iW l) (rW l)).2.2
      dsimp only at h
      simpa only [hst, β, gW, mW, gEval, iW, rW] using h
    have hlem := lemma_fr2_estimator_of_nonpos (n := c) (g := gW) (m := mW)
      (fun l _ ↦ hm_eval_sq _) hδW_sq hsum_mW_sq hcross_δW hcross_mW hvarW
    have hrew_wj : ∀ ω, (c : ℝ)⁻¹ • ∑ i ∈ range c, gW i ω = w j ω := by
      intro ω
      dsimp only [w, gW]
      rw [pgcCrWorkerGradByHolder_def]
    dsimp only [mW] at hlem
    simp_rw [hrew_wj] at hlem
    exact hlem
  have hsum_work :
      ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
        (((c : ℝ) + ξ) / (c : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range c,
            ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P := by
    have h1 :
        ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
          ∑ _j ∈ range n, (((c : ℝ) + ξ) / (c : ℝ) ^ 2) *
            ∑ l ∈ range c, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P :=
      sum_le_sum hw_bound
    have h2 := pgcCrByHolder_full_worker_sum_eq (E := ℝ) (n := n) (c := c) (t := t) hn hc
      (fun step _ _ ↦ ∫ ω, ‖gradF (β step ω)‖ ^ 2 ∂P)
    simp only [pgcCrWorkerGradByHolder_def] at h2
    rw [← mul_sum] at h1
    rwa [h2] at h1
  have hcomb_int :
      (S.card : ℝ)⁻¹ * ∑ K ∈ S, ∫ ω, ‖fK K ω‖ ^ 2 ∂P =
        (1 - α) * ∫ ω, ‖wBar ω‖ ^ 2 ∂P +
          α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P) := by
    have hpt :
        ∀ ω, (S.card : ℝ)⁻¹ * ∑ K ∈ S, ‖fK K ω‖ ^ 2 =
          (1 - α) * ‖wBar ω‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j ω‖ ^ 2) := fun ω ↦
      pgcCrDecodedGradByHolder_second_moment hs hc (gEval ω)
    have hsum_w_int : Integrable (fun ω ↦ ∑ j ∈ range n, ‖w j ω‖ ^ 2) P :=
      integrable_sum_finset (range n) fun j _ ↦ hw_sq j
    rw [← integral_sum_finset S hY_int, ← integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (hwBar_sq.const_mul _) ((hsum_w_int.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sum_finset (range n) fun j _ ↦ hw_sq j]
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 (stragglerAlpha_le_one hs)
  have hα0 : 0 ≤ α := stragglerAlpha_nonneg n s
  have hcomb_le :
      ∫ ω, ‖fK (J t ω) ω‖ ^ 2 ∂P ≤
        ((1 - α) * ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) +
            α * (n : ℝ)⁻¹ * (((c : ℝ) + ξ) / (c : ℝ) ^ 2)) *
          ∑ i ∈ range n, ∑ r ∈ range c,
            ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P := by
    rw [hpow.2, hcomb_int]
    have h_a := mul_le_mul_of_nonneg_left hbar_bound h1α
    have h_b := mul_le_mul_of_nonneg_left hsum_work
      (mul_nonneg hα0 (inv_nonneg.2 (Nat.cast_nonneg n)))
    linarith
  have hcoeff :
      (1 - α) * ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) +
          α * (n : ℝ)⁻¹ * (((c : ℝ) + ξ) / (c : ℝ) ^ 2) =
        (((n * c : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
          ((n * c : ℕ) : ℝ) ^ 2 := by
    have hα_mul : 1 + α * ((n : ℝ) - 1) = (n : ℝ) / ((n - s : ℕ) : ℝ) :=
      one_add_stragglerAlpha_mul hs
    rw [← hα_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    push_cast
    field_simp
    ring
  refine ⟨hpow.1, ?_⟩
  rwa [hcoeff] at hcomb_le

private lemma nonempty_of_prob_crConv [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
  have h0 : P Set.univ = 0 := by rw [hemp, measure_empty]
  simp at h0

private lemma pgcCrJointSource_meas_crConv
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t)) :
    ∀ idx, Measurable (pgcCrJointSource Z J idx) := by
  rintro (⟨step, i, r⟩ | u)
  · change Measurable (fun ω ↦ pgcCrJointSource Z J (Sum.inl (step, i, r)) ω)
    simp_rw [pgcCrJointSource_inl]
    exact measurable_inl.comp (hZ_meas step i r)
  · change Measurable (fun ω ↦ pgcCrJointSource Z J (Sum.inr u) ω)
    simp_rw [pgcCrJointSource_inr]
    exact measurable_inr.comp (hJ_meas u)

private lemma indepFun_Z_crConv [IsProbabilityMeasure P]
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {S_set : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {step i r : ℕ} (hnot : Sum.inl (step, i, r) ∉ S_set)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S_set] X) :
    IndepFun X (Z step i r) P := by
  obtain ⟨ω₀⟩ := nonempty_of_prob_crConv (P := P)
  have hind := indepFun_blockSigma_singleton hJoint_indep
    (pgcCrJointSource_meas_crConv hZ_meas hJ_meas) hnot hX
  have hretZ : Measurable (Sum.elim (id : Ωs → Ωs) (fun _ : Finset ℕ ↦ Z step i r ω₀)) :=
    measurable_id.sumElim measurable_const
  simpa [Function.comp_def, pgcCrJointSource_inl] using hind.comp measurable_id hretZ

/-- **Lemma 4** for genuine `iIndepFun` decoded `c = 1` trajectories
`pgcCrTraj n s 1 η β₀ G Z J`, assuming only continuity of `gradF` and square-integrability
of `gradF (β t)` without `HasLipschitzGrad`. -/
theorem lemma_cr2_decoded_iIndepFun_c1 [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {ξ η : ℝ}
    {gradF : E → E} (hgrad_cont : Continuous gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (β₀ : E) (t : ℕ)
    (hgrad_L2 : MemLp (fun ω ↦ gradF (pgcCrTraj n s 1 η β₀ G Z J t ω)) 2 P) :
    let β := pgcCrTraj n s 1 η β₀ G Z J
    let gHat : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s 1 t (J t ω)
        (fun step i r ↦ G i (β step ω) (Z step i r ω))
    Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P ∧
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
        ((((n * 1 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 1 : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 1,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 1 t i r) ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcCrTraj n s 1 η β₀ G Z J
  let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s 1 t K (gEval ω)
  let wBar : Ω → E := fun ω ↦ pgcCrAvgGradByHolder n 1 (pgcCrEvalStep 1 t) (gEval ω)
  let w : ℕ → Ω → E := fun j ω ↦ ((1 : ℕ) : ℝ)⁻¹ • pgcCrWorkerGradByHolder n 1 t (gEval ω) j
  let α : ℝ := stragglerAlpha n s
  let S := (range n).powersetCard (n - s)
  obtain ⟨ω₀⟩ := nonempty_of_prob_crConv (P := P)
  let W := pgcCrJointSource Z J
  let P_t : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
    {idx | (∃ p : ℕ × ℕ × ℕ, idx = Sum.inl p ∧ p.1 < t) ∨
      (∃ k : ℕ, idx = Sum.inr k ∧ k < t)}
  have hW_meas : ∀ idx, Measurable (W idx) := pgcCrJointSource_meas_crConv hZ_meas hJ_meas
  have hβt_sm_fac : StronglyMeasurable[TauCeti.Probability.blockSigma W P_t] (β t) :=
    pgcCrTraj_stronglyMeasurable_factor n s 1 η β₀ hG_sm Z J t
  have hβt_sm : StronglyMeasurable (β t) :=
    hβt_sm_fac.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hnot_Pt : ∀ i r, Sum.inl (t, i, r) ∉ P_t := by
    rintro i r (⟨p, heq, hp⟩ | ⟨_, heq, _⟩)
    · cases heq; exact Nat.lt_irrefl t hp
    · cases heq
  have heval_t : ∀ i r,
      MemLp (fun ω ↦ G i (β t ω) (Z t i r ω)) 2 P ∧
        MemLp (fun ω ↦ G i (β t ω) (Z t i r ω) - gradF (β t ω)) 2 P ∧
        ∫ ω, ‖G i (β t ω) (Z t i r ω) - gradF (β t ω)‖ ^ 2 ∂P ≤
          ξ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P := by
    intro i r
    have hind : IndepFun (β t) (Z t i r) P :=
      indepFun_Z_crConv hZ_meas hJ_meas hJoint_indep (hnot_Pt i r) hβt_sm_fac.measurable
    exact memLp_and_var_oracle_noise (hG_sm i) hgrad_cont (hG_memLp i) (hG_var i)
      hβt_sm hgrad_L2 (hZ_meas t i r) (hZ_map t i r) hind
  let δ : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β t ω) (Z t i r ω) - gradF (β t ω)
  have hcross_δ_t : ∀ {i₁ r₁ i₂ r₂ : ℕ}, (i₁, r₁) ≠ (i₂, r₂) →
      Integrable (fun ω ↦ ⟪δ i₁ r₁ ω, δ i₂ r₂ ω⟫) P ∧
        ∫ ω, ⟪δ i₁ r₁ ω, δ i₂ r₂ ω⟫ ∂P = 0 := by
    intro i₁ r₁ i₂ r₂ hne
    have hδ1_L2 : MemLp (δ i₁ r₁) 2 P := (heval_t i₁ r₁).2.1
    have hδ2_L2 : MemLp (δ i₂ r₂) 2 P := (heval_t i₂ r₂).2.1
    refine ⟨integrable_inner_of_memLp hδ1_L2 hδ2_L2, ?_⟩
    let S_pair : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := P_t ∪ {Sum.inl (t, i₁, r₁)}
    have hnot : Sum.inl (t, i₂, r₂) ∉ S_pair := by
      rintro (h1 | h2)
      · exact hnot_Pt i₂ r₂ h1
      · simp only [Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq] at h2
        exact hne (Prod.ext h2.2.1.symm h2.2.2.symm)
    have hβt_S : StronglyMeasurable[TauCeti.Probability.blockSigma W S_pair] (β t) :=
      hβt_sm_fac.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    have hZ1_S : Measurable[TauCeti.Probability.blockSigma W S_pair] (Z t i₁ r₁) := by
      let retZ : Ωs ⊕ Finset ℕ → Ωs := Sum.elim id (fun _ ↦ Z 0 0 0 ω₀)
      have hretZ : Measurable retZ := measurable_id.sumElim measurable_const
      have hmem : Sum.inl (t, i₁, r₁) ∈ S_pair :=
        Set.mem_union_right _ (Set.mem_singleton _)
      have hcomp := hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := W) (i := Sum.inl (t, i₁, r₁)) hmem)
      simpa [retZ, Function.comp_def, W, pgcCrJointSource_inl] using hcomp
    have hδ1_S : StronglyMeasurable[TauCeti.Probability.blockSigma W S_pair] (δ i₁ r₁) :=
      ((hG_sm i₁).comp_measurable (hβt_S.measurable.prodMk hZ1_S)).sub
        (hgrad_cont.comp_stronglyMeasurable hβt_S)
    have hδ1_sm : StronglyMeasurable (δ i₁ r₁) :=
      hδ1_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
    have hind : IndepFun (fun ω ↦ (δ i₁ r₁ ω, β t ω)) (Z t i₂ r₂) P :=
      indepFun_Z_crConv hZ_meas hJ_meas hJoint_indep hnot
        (hδ1_S.measurable.prodMk hβt_S.measurable)
    exact integral_inner_oracle_noise_zero (hG_sm i₂) hgrad_cont (hG_memLp i₂) (hG_mean i₂)
      hδ1_sm hβt_sm hδ1_L2 hδ2_L2 (hZ_meas t i₂ r₂) (hZ_map t i₂ r₂) hind
  have hcross_m_t : ∀ i r,
      Integrable (fun ω ↦ ⟪gradF (β t ω), δ i r ω⟫) P ∧
        ∫ ω, ⟪gradF (β t ω), δ i r ω⟫ ∂P = 0 := by
    intro i r
    have hδ_L2 : MemLp (δ i r) 2 P := (heval_t i r).2.1
    refine ⟨integrable_inner_of_memLp hgrad_L2 hδ_L2, ?_⟩
    have hgu_sm_P :
        StronglyMeasurable[TauCeti.Probability.blockSigma W P_t] (fun ω ↦ gradF (β t ω)) :=
      hgrad_cont.comp_stronglyMeasurable hβt_sm_fac
    have hgu_sm : StronglyMeasurable (fun ω ↦ gradF (β t ω)) :=
      hgrad_cont.comp_stronglyMeasurable hβt_sm
    have hind : IndepFun (fun ω ↦ (gradF (β t ω), β t ω)) (Z t i r) P :=
      indepFun_Z_crConv hZ_meas hJ_meas hJoint_indep (hnot_Pt i r)
        (hgu_sm_P.measurable.prodMk hβt_sm_fac.measurable)
    exact integral_inner_oracle_noise_zero (hG_sm i) hgrad_cont (hG_memLp i) (hG_mean i)
      hgu_sm hβt_sm hgrad_L2 hδ_L2 (hZ_meas t i r) (hZ_map t i r) hind
  have hslot_one : ∀ l, pgcSlot 1 t l = 0 := fun l ↦ by
    have := pgcSlot_lt one_pos t l
    omega
  have hfK_L2 : ∀ K, MemLp (fK K) 2 P := by
    intro K
    have hrew : fK K = fun ω ↦ (1 / ((n : ℝ) * pgcCrMu n s 1)) •
        ∑ j ∈ K, gEval ω t (j % n) 0 := by
      ext ω
      dsimp only [fK, gEval]
      rw [pgcCrDecodedGradByHolder_def]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pgcCrWorkerGradByHolder_def, sum_range_one]
      simp only [tsub_zero, hslot_one, add_zero]
    rw [hrew]
    exact (memLp_finset_sum_cr K fun j _ ↦ (heval_t (j % n) 0).1).const_smul _
  have hY_int : ∀ K ∈ S, Integrable (fun ω ↦ ‖fK K ω‖ ^ 2) P := fun K _ ↦
    (hfK_L2 K).integrable_norm_pow (by norm_num)
  have hY_indep : ∀ K ∈ S, IndepFun (J t) (fun ω ↦ ‖fK K ω‖ ^ 2) P := by
    intro K _
    have hind := pgcCrDecoded_indepFun_J (n := n) (s := s) (c := 1) (η := η) (β₀ := β₀)
      hG_sm hZ_meas hJ_meas hJoint_indep t K
    exact (hind.comp measurable_id measurable_snd).comp measurable_id
      ((continuous_pow 2).comp continuous_norm).measurable
  have hpow := integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas t) (hJ_map t)
    hY_int hY_indep
  have hwBar_sq : Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P := by
    have hwBar_L2 : MemLp wBar 2 P := by
      have hrew : wBar = fun ω ↦ ((n * 1 : ℕ) : ℝ)⁻¹ •
          ∑ p ∈ range n ×ˢ range 1, gEval ω t p.1 p.2 := by
        ext ω
        dsimp only [wBar, gEval]
        rw [pgcCrAvgGradByHolder_def, ← sum_product']
        simp_rw [pgcCrEvalStep_one_eq]
      rw [hrew]
      exact (memLp_finset_sum_cr (range n ×ˢ range 1) fun p _ ↦
        (heval_t p.1 p.2).1).const_smul _
    exact hwBar_L2.integrable_norm_pow (by norm_num)
  have hw_L2 : ∀ j, MemLp (w j) 2 P := by
    intro j
    have hrew : w j = fun ω ↦ ((1 : ℕ) : ℝ)⁻¹ • ∑ _l ∈ range 1, gEval ω t (j % n) 0 := by
      ext ω
      dsimp only [w, gEval]
      rw [pgcCrWorkerGradByHolder_def]
      simp only [sum_range_one, tsub_zero, hslot_one, add_zero]
    rw [hrew]
    exact (memLp_finset_sum_cr (range 1) fun _ _ ↦ (heval_t (j % n) 0).1).const_smul _
  have hw_sq : ∀ j, Integrable (fun ω ↦ ‖w j ω‖ ^ 2) P := fun j ↦
    (hw_L2 j).integrable_norm_pow (by norm_num)
  have hbar_bound :
      ∫ ω, ‖wBar ω‖ ^ 2 ∂P ≤
        ((((n * 1 : ℕ) : ℝ) + ξ) / ((n * 1 : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 1,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 1 t i r) ω)‖ ^ 2 ∂P := by
    let gB : ℕ × ℕ → Ω → E := fun p ω ↦ gEval ω (pgcCrEvalStep 1 t p.1 p.2) p.1 p.2
    let mB : ℕ × ℕ → Ω → E := fun p ω ↦ gradF (β (pgcCrEvalStep 1 t p.1 p.2) ω)
    have hmB_L2 : ∀ p, MemLp (mB p) 2 P := fun p ↦ by
      simpa only [mB, pgcCrEvalStep_one_eq] using hgrad_L2
    have hmB_sq : ∀ p ∈ range n ×ˢ range 1, Integrable (fun ω ↦ ‖mB p ω‖ ^ 2) P := fun p _ ↦
      (hmB_L2 p).integrable_norm_pow (by norm_num)
    have hδB_sq : ∀ p ∈ range n ×ˢ range 1, Integrable (fun ω ↦ ‖gB p ω - mB p ω‖ ^ 2) P := by
      intro p _
      have h := (heval_t p.1 p.2).2.1.integrable_norm_pow (by norm_num)
      simpa only [gB, mB, gEval, pgcCrEvalStep_one_eq] using h
    have hsum_mB_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range 1, mB p ω‖ ^ 2) P :=
      (memLp_finset_sum_cr (range n ×ˢ range 1) fun p _ ↦ hmB_L2 p).integrable_norm_pow
        (by norm_num)
    have hcross_δB : ∀ p ∈ range n ×ˢ range 1, ∀ q ∈ (range n ×ˢ range 1).erase p,
        Integrable (fun ω ↦ ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫) P ∧
        ∫ ω, ⟪gB p ω - mB p ω, gB q ω - mB q ω⟫ ∂P = 0 := by
      intro p _ q hq
      have hpq : p ≠ q := (mem_erase.1 hq).1.symm
      have h := hcross_δ_t hpq
      simpa only [gB, mB, gEval, δ, pgcCrEvalStep_one_eq] using h
    have hcross_mB : ∀ p ∈ range n ×ˢ range 1,
        Integrable (fun ω ↦ ⟪∑ r ∈ range n ×ˢ range 1, mB r ω, gB p ω - mB p ω⟫) P ∧
        ∫ ω, ⟪∑ r ∈ range n ×ˢ range 1, mB r ω, gB p ω - mB p ω⟫ ∂P = 0 := by
      intro p _
      have h := hcross_m_t p.1 p.2
      have hterm : ∀ q ∈ range n ×ˢ range 1,
          Integrable (fun ω ↦ ⟪mB q ω, gB p ω - mB p ω⟫) P ∧
          ∫ ω, ⟪mB q ω, gB p ω - mB p ω⟫ ∂P = 0 := fun q _ ↦ by
        simpa only [gB, mB, gEval, δ, pgcCrEvalStep_one_eq] using h
      have hrew : (fun ω ↦ ⟪∑ r ∈ range n ×ˢ range 1, mB r ω, gB p ω - mB p ω⟫) =
          fun ω ↦ ∑ r ∈ range n ×ˢ range 1, ⟪mB r ω, gB p ω - mB p ω⟫ :=
        funext fun ω ↦ sum_inner _ _ _
      refine ⟨(integrable_sum_finset _ fun q hq ↦ (hterm q hq).1).congr
        (Filter.Eventually.of_forall fun ω ↦ congrFun hrew.symm ω), ?_⟩
      rw [hrew, integral_sum_finset _ fun q hq ↦ (hterm q hq).1]
      exact sum_eq_zero fun q hq ↦ (hterm q hq).2
    have hvarB : ∀ p ∈ range n ×ˢ range 1,
        ∫ ω, ‖gB p ω - mB p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖mB p ω‖ ^ 2 ∂P := fun p _ ↦ by
      simpa only [gB, mB, gEval, pgcCrEvalStep_one_eq] using (heval_t p.1 p.2).2.2
    have hlem := lemma_cr2_estimator (n := n) (c := 1) (g := gB) (m := mB)
      hmB_sq hδB_sq hsum_mB_sq hcross_δB hcross_mB hvarB
    have hrew_wBar : ∀ ω, ((n * 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range 1, gB (i, j) ω =
        wBar ω := fun ω ↦ by
      dsimp only [wBar, gB]
      rw [pgcCrAvgGradByHolder_def]
    dsimp only [mB] at hlem
    simp_rw [hrew_wBar] at hlem
    exact hlem
  have hw_bound : ∀ j ∈ range n,
      ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
        (((1 : ℝ) + ξ) / (1 : ℝ) ^ 2) *
          ∑ l ∈ range 1, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P := by
    intro j _
    let iW : ℕ → ℕ := fun l ↦ (j + pgcSlot 1 t l) % n
    let rW : ℕ → ℕ := fun l ↦ pgcSlot 1 t l
    let gW : ℕ → Ω → E := fun l ω ↦ gEval ω (t - l) (iW l) (rW l)
    let mW : ℕ → Ω → E := fun l ω ↦ gradF (β (t - l) ω)
    have hmW_L2 : ∀ l ∈ range 1, MemLp (mW l) 2 P := fun l hl ↦ by
      have hl0 : l = 0 := by have := mem_range.1 hl; omega
      simpa only [mW, hl0, tsub_zero] using hgrad_L2
    have hmW_sq : ∀ l ∈ range 1, Integrable (fun ω ↦ ‖mW l ω‖ ^ 2) P := fun l hl ↦
      (hmW_L2 l hl).integrable_norm_pow (by norm_num)
    have hδW_sq : ∀ l ∈ range 1, Integrable (fun ω ↦ ‖gW l ω - mW l ω‖ ^ 2) P := fun l hl ↦ by
      have hl0 : l = 0 := by have := mem_range.1 hl; omega
      simpa only [gW, mW, gEval, hl0, tsub_zero] using
        (heval_t (iW 0) (rW 0)).2.1.integrable_norm_pow (by norm_num)
    have hsum_mW_sq : Integrable (fun ω ↦ ‖∑ l ∈ range 1, mW l ω‖ ^ 2) P :=
      (memLp_finset_sum_cr (range 1) hmW_L2).integrable_norm_pow (by norm_num)
    have hcross_δW : ∀ l₁ ∈ range 1, ∀ l₂ ∈ (range 1).erase l₁,
        Integrable (fun ω ↦ ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫) P ∧
        ∫ ω, ⟪gW l₁ ω - mW l₁ ω, gW l₂ ω - mW l₂ ω⟫ ∂P = 0 := by
      intro l₁ hl₁ l₂ hl₂
      have hl1 : l₁ < 1 := mem_range.1 hl₁
      have hl2 : l₂ < 1 := mem_range.1 (mem_of_mem_erase hl₂)
      have hne : l₁ ≠ l₂ := (mem_erase.1 hl₂).1.symm
      omega
    have hcross_mW : ∀ l ∈ range 1,
        Integrable (fun ω ↦ ⟪∑ k ∈ range 1, mW k ω, gW l ω - mW l ω⟫) P ∧
        ∫ ω, ⟪∑ k ∈ range 1, mW k ω, gW l ω - mW l ω⟫ ∂P = 0 := by
      intro l hl
      have hl0 : l = 0 := by have := mem_range.1 hl; omega
      have h := hcross_m_t (iW 0) (rW 0)
      simpa only [sum_range_one, gW, mW, gEval, δ, hl0, tsub_zero] using h
    have hvarW : ∀ l ∈ range 1,
        ∫ ω, ‖gW l ω - mW l ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖mW l ω‖ ^ 2 ∂P := fun l hl ↦ by
      have hl0 : l = 0 := by have := mem_range.1 hl; omega
      simpa only [gW, mW, gEval, hl0, tsub_zero] using (heval_t (iW 0) (rW 0)).2.2
    have hlem := lemma_fr2_estimator (n := 1) (g := gW) (m := mW)
      hmW_sq hδW_sq hsum_mW_sq hcross_δW hcross_mW hvarW
    have hrew_wj : ∀ ω, ((1 : ℕ) : ℝ)⁻¹ • ∑ l ∈ range 1, gW l ω = w j ω := fun ω ↦ by
      dsimp only [w, gW]
      rw [pgcCrWorkerGradByHolder_def]
    dsimp only [mW] at hlem
    simp_rw [hrew_wj, Nat.cast_one] at hlem
    exact hlem
  have hsum_work :
      ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
        (((1 : ℝ) + ξ) / (1 : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 1,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 1 t i r) ω)‖ ^ 2 ∂P := by
    have h1 :
        ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤
          ∑ _j ∈ range n, (((1 : ℝ) + ξ) / (1 : ℝ) ^ 2) *
            ∑ l ∈ range 1, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P :=
      sum_le_sum hw_bound
    have h2 := pgcCrByHolder_full_worker_sum_eq (E := ℝ) (n := n) (c := 1) (t := t) hn one_pos
      (fun step _ _ ↦ ∫ ω, ‖gradF (β step ω)‖ ^ 2 ∂P)
    simp only [pgcCrWorkerGradByHolder_def] at h2
    rw [← mul_sum] at h1
    rwa [h2] at h1
  have hcomb_int :
      (S.card : ℝ)⁻¹ * ∑ K ∈ S, ∫ ω, ‖fK K ω‖ ^ 2 ∂P =
        (1 - α) * ∫ ω, ‖wBar ω‖ ^ 2 ∂P +
          α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P) := by
    have hpt :
        ∀ ω, (S.card : ℝ)⁻¹ * ∑ K ∈ S, ‖fK K ω‖ ^ 2 =
          (1 - α) * ‖wBar ω‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j ω‖ ^ 2) := fun ω ↦
      pgcCrDecodedGradByHolder_second_moment (t := t) hs one_pos (gEval ω)
    have hsum_w_int : Integrable (fun ω ↦ ∑ j ∈ range n, ‖w j ω‖ ^ 2) P :=
      integrable_sum_finset (range n) fun j _ ↦ hw_sq j
    rw [← integral_sum_finset S hY_int, ← integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (hwBar_sq.const_mul _) ((hsum_w_int.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sum_finset (range n) fun j _ ↦ hw_sq j]
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 (stragglerAlpha_le_one hs)
  have hα0 : 0 ≤ α := stragglerAlpha_nonneg n s
  have hcomb_le :
      ∫ ω, ‖fK (J t ω) ω‖ ^ 2 ∂P ≤
        ((1 - α) * ((((n * 1 : ℕ) : ℝ) + ξ) / ((n * 1 : ℕ) : ℝ) ^ 2) +
            α * (n : ℝ)⁻¹ * (((1 : ℝ) + ξ) / (1 : ℝ) ^ 2)) *
          ∑ i ∈ range n, ∑ r ∈ range 1,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 1 t i r) ω)‖ ^ 2 ∂P := by
    rw [hpow.2, hcomb_int]
    have h_a := mul_le_mul_of_nonneg_left hbar_bound h1α
    have h_b := mul_le_mul_of_nonneg_left hsum_work
      (mul_nonneg hα0 (inv_nonneg.2 (Nat.cast_nonneg n)))
    linarith
  have hcoeff :
      (1 - α) * ((((n * 1 : ℕ) : ℝ) + ξ) / ((n * 1 : ℕ) : ℝ) ^ 2) +
          α * (n : ℝ)⁻¹ * (((1 : ℝ) + ξ) / (1 : ℝ) ^ 2) =
        (((n * 1 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
          ((n * 1 : ℕ) : ℝ) ^ 2 := by
    have hα_mul : 1 + α * ((n : ℝ) - 1) = (n : ℝ) / ((n - s : ℕ) : ℝ) :=
      one_add_stragglerAlpha_mul hs
    rw [← hα_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast
    field_simp
    ring
  refine ⟨hpow.1, ?_⟩
  rwa [hcoeff] at hcomb_le

/-- **Lemma 4** for genuine `iIndepFun` decoded `c = 2` trajectories
`pgcCrTraj n s 2 η β₀ G Z J` using leave-one-out convex monotonicity for reused step-`u`
gradients. For `c = 2`, Appendix E's variance identity (, `preprint.tex:420`)
fails even for strongly convex smooth `F`, and literal Lemma 4 (,
`preprint.tex:248-250`) fails without convexity/`0 ≤ η` (disproved by
`lemma_cr2_app_e_counterexample` and documented in `Papers/arxiv_2607_20739/README.md`
`## Formalization Notes`); thus `(hlam, hη, hconv, hsmooth)` repair `c = 2` alongside the
`(n / (n - s)) * ξ` finite-population straggler factor. -/
theorem lemma_cr2_decoded_iIndepFun_c2 [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {lam L ξ η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    {F : E → ℝ} {gradF : E → E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (β₀ : E) (t : ℕ) :
    let β := pgcCrTraj n s 2 η β₀ G Z J
    let gHat : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s 2 t (J t ω)
        (fun step i r ↦ G i (β step ω) (Z step i r ω))
    Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P ∧
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
        ((((n * 2 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 2 : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 2,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 2 t i r) ω)‖ ^ 2 ∂P := by
  refine cr_decoded_second_moment_of_cross hn hs (by norm_num) hsmooth hG_sm hG_memLp hG_mean
    hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ t ?_
  intro u hu i hi r hr
  rcases le_or_gt u (pgcCrEvalStep 2 t i r) with hle | hgt
  · have h := cr_eval_grad_inner_zero (n := n) (s := s) (c := 2) hsmooth hG_sm hG_memLp hG_mean
      hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t u i r hle
    exact ⟨h.1, le_of_eq h.2⟩
  · rcases pgcCrEvalStep_two_cases t i r with hteq | ⟨v, ht_eq, hv⟩
    · omega
    · subst ht_eq
      have hu_eq : u = v + 1 := by omega
      subst hu_eq
      have h := cr_c2_loo_inner_bounds hn hs hlam hη hconv hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ v hi hr hv
      dsimp only at h
      simpa only [hv] using ⟨h.1, h.2.2⟩

/-- **Theorem 2 for genuine `iIndepFun` decoded `c = 1` trajectories
(general learning rate):** under `lam`-strong convexity, `L`-smoothness, `s < n`, `0 ≤ ξ`,
`0 ≤ γ < 1`, and `0 ≤ η ≤ 1 / (L * (n + ξ))`, `pgcCrTraj n s 1 η β₀ G Z J` converges at rate
`(1 - η * lam * (1 - γ)) ^ t`. -/
theorem theorem_cr_real_decoded_c1_general_lr [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (L * (((n * 1 : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * 1),
      let β := pgcCrTraj n s 1 η β₀ G Z J
      let st := pgcCrEvalStep 1 t (k / 1) (k % 1)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s 1 η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcCrTraj n s 1 η β₀ G Z J
  let s_idx : ℕ → ℕ → ℕ := fun u k ↦ pgcCrEvalStep 1 u (k / 1) (k % 1)
  let g_idx : ℕ → ℕ → Ω → E := fun step k ω ↦ G (k / 1) (β step ω) (Z step (k / 1) (k % 1) ω)
  let gHat : ℕ → Ω → E := fun u ω ↦
    pgcCrDecodedGradByHolder n s 1 u (J u ω) (fun step i r ↦ G i (β step ω) (Z step i r ω))
  have hβ_L2 : ∀ u, MemLp (β u) 2 P := fun u ↦
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ u
  have hm_L2 : ∀ u, MemLp (fun ω ↦ gradF (β u ω)) 2 P := fun u ↦
    memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 u)
  have hF_int : ∀ u, Integrable (fun ω ↦ F (β u ω)) P := fun u ↦
    ((integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 u)).add
      (integrable_const (F βStar))).congr (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ u, Integrable (fun ω ↦ ‖gradF (β u ω)‖ ^ 2) P := fun u ↦
    (hm_L2 u).integrable_norm_pow (by norm_num)
  have hg_sq : ∀ u, ∀ k ∈ range (n * 1), Integrable (fun ω ↦ ‖g_idx (s_idx u k) k ω‖ ^ 2) P :=
    fun u k _ ↦ (pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ (s_idx u k) (k / 1) (k % 1)).1.integrable_norm_pow (by norm_num)
  have hdiff_s_sq : ∀ u, ∀ k ∈ range (n * 1),
      Integrable (fun ω ↦ ‖gradF (β u ω) - gradF (β (s_idx u k) ω)‖ ^ 2) P := fun u k _ ↦
    ((hm_L2 u).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hlem2 : ∀ u,
      Integrable (fun ω ↦ ‖gHat u ω‖ ^ 2) P ∧
      ∫ ω, ‖gHat u ω‖ ^ 2 ∂P ≤
        ((((n * 1 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 1 : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 1,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 1 u i r) ω)‖ ^ 2 ∂P :=
    fun u ↦ lemma_cr2_decoded_iIndepFun_c1 hn hs hsmooth.continuous_grad hG_sm hG_memLp hG_mean
      hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ u (hm_L2 u)
  have hhat_sq : ∀ u, Integrable (fun ω ↦ ‖gHat u ω‖ ^ 2) P := fun u ↦ (hlem2 u).1
  have hhat_var : ∀ u,
      ∫ ω, ‖gHat u ω‖ ^ 2 ∂P ≤
        ((((n * 1 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 1 : ℕ) : ℝ) ^ 2) *
          ∑ k ∈ range (n * 1), ∫ ω, ‖gradF (β (s_idx u k) ω)‖ ^ 2 ∂P := by
    intro u
    have hsum := sum_range_mul_eq_sum_range n 1 one_pos
      (fun i r ↦ ∫ ω, ‖gradF (β (pgcCrEvalStep 1 u i r) ω)‖ ^ 2 ∂P)
    exact (hlem2 u).2.trans_eq (congrArg _ hsum.symm)
  have hgHat_unbiased : ∀ u,
      Integrable (fun ω ↦ ⟪gradF (β u ω), gHat u ω⟫) P ∧
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          ((n * 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * 1), g_idx (s_idx u k) k ω⟫) P ∧
        ∫ ω, ⟪gradF (β u ω), gHat u ω⟫ ∂P =
          ∫ ω, ⟪gradF (β u ω),
            ((n * 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * 1), g_idx (s_idx u k) k ω⟫ ∂P :=
    fun u ↦ cr_decoded_unbiased_aux hs one_pos hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep β₀ u
  have hcross_t : ∀ u,
      (∀ k ∈ range (n * 1),
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫) P) ∧
        -(((0 : ℝ) * L * η / ((n * 1 : ℕ) : ℝ)) *
            ∑ k ∈ range (n * 1), ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range (n * 1), ∫ ω, ⟪gradF (β u ω),
            g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫ ∂P := by
    intro u
    have hpair : ∀ k ∈ range (n * 1),
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫) P ∧
        ∫ ω, ⟪gradF (β u ω),
          g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫ ∂P = 0 := by
      intro k _
      have hle : u ≤ pgcCrEvalStep 1 u (k / 1) (k % 1) := by
        rw [pgcCrEvalStep_one_eq]
      exact cr_eval_grad_inner_zero (n := n) (s := s) (c := 1) hsmooth hG_sm hG_memLp hG_mean
        hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ u u (k / 1) (k % 1) hle
    refine ⟨fun k hk ↦ (hpair k hk).1, ?_⟩
    rw [sum_eq_zero fun k hk ↦ (hpair k hk).2]
    simp only [zero_mul, zero_div, neg_zero, le_refl]
  have hvar : ∀ u, ∀ k ∈ range (n * 1),
      ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s_idx u k) ω)‖ ^ 2 ∂P := fun u k _ ↦
    (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ u (k / 1) (k % 1)).2.2
  exact theorem_cr_decoded_general_lr (Nat.mul_pos hn one_pos) hlam hL hξ0 hγ0 hγ1 hη0
    le_rfl hη_le (hκ_bd_c1 hn hs hξ0) (βStar := βStar) hconv hsmooth
    (pgcCrTraj_zero n s 1 η β₀ G Z J) (pgcCrTraj_succ n s 1 η β₀ G Z J)
    hF_int hgrad_sq hg_sq hdiff_s_sq hhat_sq hgHat_unbiased hhat_var hcross_t hvar
    hstale t

/-- **Theorem 2 for genuine `iIndepFun` decoded `c = 1` trajectories
(threshold learning rate `η = 1 / (L * (n + ξ))`, `0 ≤ ξ`).** -/
theorem theorem_cr_real_decoded_c1 [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη_eq : η = 1 / (L * (((n * 1 : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * 1),
      let β := pgcCrTraj n s 1 η β₀ G Z J
      let st := pgcCrEvalStep 1 t (k / 1) (k % 1)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s 1 η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / (L * (((n * 1 : ℕ) : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_cr_real_decoded_c1_general_lr hn hs hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
    hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / (L * (((n * 1 : ℕ) : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

/-- **Theorem 2 for genuine `iIndepFun` decoded `c = 2` trajectories
(general learning rate):** under `lam`-strong convexity, `L`-smoothness, `0 < n`, `s < n`,
`0 ≤ ξ < 1`, `0 ≤ γ < 1`, and `0 ≤ η ≤ 1 / (L * (n * 2 + ξ))`, `pgcCrTraj n s 2 η β₀ G Z J`
satisfies `(∫ ω, F (β t ω) ∂P) - F βStar ≤ (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)`
with zero unverified cross-expectation hypotheses. -/
theorem theorem_cr_real_decoded_c2_general_lr [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (L * (((n * 2 : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * 2),
      let β := pgcCrTraj n s 2 η β₀ G Z J
      let st := pgcCrEvalStep 2 t (k / 2) (k % 2)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s 2 η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcCrTraj n s 2 η β₀ G Z J
  let s_idx : ℕ → ℕ → ℕ := fun u k ↦ pgcCrEvalStep 2 u (k / 2) (k % 2)
  let g_idx : ℕ → ℕ → Ω → E := fun step k ω ↦ G (k / 2) (β step ω) (Z step (k / 2) (k % 2) ω)
  let gHat : ℕ → Ω → E := fun u ω ↦
    pgcCrDecodedGradByHolder n s 2 u (J u ω) (fun step i r ↦ G i (β step ω) (Z step i r ω))
  have hβ_L2 : ∀ u, MemLp (β u) 2 P := fun u ↦
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ u
  have hm_L2 : ∀ u, MemLp (fun ω ↦ gradF (β u ω)) 2 P := fun u ↦
    memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 u)
  have hF_int : ∀ u, Integrable (fun ω ↦ F (β u ω)) P := fun u ↦
    ((integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 u)).add
      (integrable_const (F βStar))).congr (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ u, Integrable (fun ω ↦ ‖gradF (β u ω)‖ ^ 2) P := fun u ↦
    (hm_L2 u).integrable_norm_pow (by norm_num)
  have hg_sq : ∀ u, ∀ k ∈ range (n * 2), Integrable (fun ω ↦ ‖g_idx (s_idx u k) k ω‖ ^ 2) P :=
    fun u k _ ↦ (pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ (s_idx u k) (k / 2) (k % 2)).1.integrable_norm_pow (by norm_num)
  have hdiff_s_sq : ∀ u, ∀ k ∈ range (n * 2),
      Integrable (fun ω ↦ ‖gradF (β u ω) - gradF (β (s_idx u k) ω)‖ ^ 2) P := fun u k _ ↦
    ((hm_L2 u).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hlem2 : ∀ u,
      Integrable (fun ω ↦ ‖gHat u ω‖ ^ 2) P ∧
      ∫ ω, ‖gHat u ω‖ ^ 2 ∂P ≤
        ((((n * 2 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 2 : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ range n, ∑ r ∈ range 2,
            ∫ ω, ‖gradF (β (pgcCrEvalStep 2 u i r) ω)‖ ^ 2 ∂P :=
    fun u ↦ lemma_cr2_decoded_iIndepFun_c2 hn hs hlam.le hη0 hconv hsmooth hG_sm hG_memLp
      hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ u
  have hhat_sq : ∀ u, Integrable (fun ω ↦ ‖gHat u ω‖ ^ 2) P := fun u ↦ (hlem2 u).1
  have hhat_var : ∀ u,
      ∫ ω, ‖gHat u ω‖ ^ 2 ∂P ≤
        ((((n * 2 : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ) /
            ((n * 2 : ℕ) : ℝ) ^ 2) *
          ∑ k ∈ range (n * 2), ∫ ω, ‖gradF (β (s_idx u k) ω)‖ ^ 2 ∂P := by
    intro u
    have hsum := sum_range_mul_eq_sum_range n 2 (by norm_num)
      (fun i r ↦ ∫ ω, ‖gradF (β (pgcCrEvalStep 2 u i r) ω)‖ ^ 2 ∂P)
    exact (hlem2 u).2.trans_eq (congrArg _ hsum.symm)
  have hgHat_unbiased : ∀ u,
      Integrable (fun ω ↦ ⟪gradF (β u ω), gHat u ω⟫) P ∧
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          ((n * 2 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * 2), g_idx (s_idx u k) k ω⟫) P ∧
        ∫ ω, ⟪gradF (β u ω), gHat u ω⟫ ∂P =
          ∫ ω, ⟪gradF (β u ω),
            ((n * 2 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * 2), g_idx (s_idx u k) k ω⟫ ∂P :=
    fun u ↦ cr_decoded_unbiased_aux hs (by norm_num) hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep β₀ u
  have hcross_t : ∀ u,
      (∀ k ∈ range (n * 2),
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫) P) ∧
        -(((1 : ℝ) * L * η / ((n * 2 : ℕ) : ℝ)) *
            ∑ k ∈ range (n * 2), ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range (n * 2), ∫ ω, ⟪gradF (β u ω),
            g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫ ∂P := by
    intro u
    have hpair : ∀ k ∈ range (n * 2),
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫) P ∧
        -((1 * L * η / ((n * 2 : ℕ) : ℝ)) *
            ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P) ≤
          ∫ ω, ⟪gradF (β u ω),
            g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫ ∂P := by
      intro k hk
      have hk_lt : k < n * 2 := mem_range.1 hk
      have hi_mem : k / 2 ∈ range n :=
        mem_range.2 (Nat.div_lt_of_lt_mul (Nat.mul_comm n 2 ▸ hk_lt))
      have hr_mem : k % 2 ∈ range 2 := mem_range.2 (Nat.mod_lt k (by norm_num))
      rcases pgcCrEvalStep_two_cases u (k / 2) (k % 2) with hcur | ⟨v, hu_eq, hv⟩
      · have hle : u ≤ pgcCrEvalStep 2 u (k / 2) (k % 2) := le_of_eq hcur.symm
        have h := cr_eval_grad_inner_zero (n := n) (s := s) (c := 2) hsmooth hG_sm hG_memLp
          hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ u u (k / 2) (k % 2) hle
        refine ⟨h.1, ?_⟩
        rw [h.2]
        have hsq : 0 ≤ ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hcoeff : 0 ≤ 1 * L * η / ((n * 2 : ℕ) : ℝ) := by positivity
        linarith [mul_nonneg hcoeff hsq]
      · subst hu_eq
        have h := cr_c2_loo_inner_bounds hn hs hlam.le hη0 hconv hsmooth hG_sm hG_memLp hG_mean
          hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ v hi_mem hr_mem hv
        dsimp only at h
        have hcoeff : L * (η / (2 * (n : ℝ))) = 1 * L * η / ((n * 2 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hcoeff] at h
        simpa only [s_idx, hv, g_idx, β] using ⟨h.1, h.2.1⟩
    refine ⟨fun k hk ↦ (hpair k hk).1, ?_⟩
    rw [mul_sum]
    calc -∑ k ∈ range (n * 2), (1 * L * η / ((n * 2 : ℕ) : ℝ)) *
            ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P
        = ∑ k ∈ range (n * 2), -((1 * L * η / ((n * 2 : ℕ) : ℝ)) *
            ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P) := by
          rw [sum_neg_distrib]
      _ ≤ ∑ k ∈ range (n * 2), ∫ ω, ⟪gradF (β u ω),
            g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)⟫ ∂P :=
          sum_le_sum fun k hk ↦ (hpair k hk).2
  have hvar : ∀ u, ∀ k ∈ range (n * 2),
      ∫ ω, ‖g_idx (s_idx u k) k ω - gradF (β (s_idx u k) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s_idx u k) ω)‖ ^ 2 ∂P := fun u k _ ↦
    (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ u (k / 2) (k % 2)).2.2
  exact theorem_cr_decoded_general_lr (Nat.mul_pos hn (by norm_num)) hlam hL hξ0 hγ0 hγ1 hη0
    zero_le_one hη_le (hκ_bd_c2 hn hs hξ0 hξ1) (βStar := βStar) hconv hsmooth
    (pgcCrTraj_zero n s 2 η β₀ G Z J) (pgcCrTraj_succ n s 2 η β₀ G Z J)
    hF_int hgrad_sq hg_sq hdiff_s_sq hhat_sq hgHat_unbiased hhat_var hcross_t hvar
    hstale t

/-- **Theorem 2 (, Appendix F )** for genuine `iIndepFun`
decoded `c = 2` trajectories `pgcCrTraj n s 2 η β₀ G Z J` at threshold learning rate
`η = 1 / (L * (n * 2 + ξ))`. -/
theorem theorem_cr_real_decoded_c2 [IsProbabilityMeasure P] {n s : ℕ}
    (hn : 0 < n) (hs : s < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη_eq : η = 1 / (L * (((n * 2 : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * 2),
      let β := pgcCrTraj n s 2 η β₀ G Z J
      let st := pgcCrEvalStep 2 t (k / 2) (k % 2)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s 2 η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / (L * (((n * 2 : ℕ) : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_cr_real_decoded_c2_general_lr hn hs hlam hL hξ0 hξ1 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
    hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / (L * (((n * 2 : ℕ) : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

end PGCCRDecodedConvergence

end Papers.arxiv_2607_20739
