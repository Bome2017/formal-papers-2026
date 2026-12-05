module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.Convergence
public import Papers.arxiv_2608_13201.Misspecification
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Misspecified Consistency, Local Stability Transfer, and Joint Witness (Section 8)

Set-valued and unique-minimizer convergence in probability (`obs:T5(1)`), local Lipschitz
stability transfer on regular convex domains, and a concrete `K = 3, F = 2` joint
intended-domain witness for `arXiv:2608.13201v1` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace MatrixOrder

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {L F K : ℕ} {a b : Fin K → ℝ} {ε : ℝ} {Φ : Fin F → Mat K}

private theorem contDiff_vecSinkhorn_line (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ₂ w : ParamSpace F) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ vecEquiv K (sinkhornPlan (paramCost Φ (θ₂ + t • w)) a b ε)) := by
  let _ : NormedAddCommGroup (Mat K) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Mat K) := Matrix.normedSpace
  have heq1 : (fun t : ℝ ↦
      vecEquiv K (sinkhornPlan (paramCost Φ (θ₂ + t • w)) a b ε)) =
      ⇑(LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap) ∘
        (fun C : Mat K ↦ sinkhornPlan C a b ε) ∘ ⇑(paramCostCLM Φ) ∘
        (fun t : ℝ ↦ θ₂ + t • w) := by
    ext t p; simp [paramCostCLM_apply]
  rw [heq1]
  exact (LinearMap.toContinuousLinearMap (vecEquiv K).toLinearMap).contDiff.comp
    ((contDiff_sinkhornPlan_cost hab hε).comp ((paramCostCLM Φ).contDiff.comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))))

open scoped Matrix.Norms.L2Operator

private theorem pair_left_pos (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i

private theorem pair_left_le_one (hab : IsPositiveMarginalPair a b) (i : Fin K) : a i ≤ 1 := by
  rw [← (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).2]
  exact Finset.single_le_sum (fun j _ ↦ (pair_left_pos hab j).le) (Finset.mem_univ i)

private theorem pair_left_vecMin_pos (hab : IsPositiveMarginalPair a b) : 0 < vecMin a := by
  have := hab.neZero_K
  simp [vecMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, pair_left_pos hab]

private theorem cleanedGram_lambdaMin_pos [NeZero F] [NeZero K]
    (hfull : IsFullRankOffGauge Φ) : 0 < (cleanedGram Φ).lambdaMin := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  have hpd := (cleanedGram_posDef_iff (Φ := Φ)).mpr hfull
  obtain ⟨i, hi⟩ := hpd.isHermitian.exists_eigenvalues_eq_lambdaMin
  exact hi ▸ hpd.eigenvalues_pos i

private theorem paramCondOp_pos (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (i j : Fin K) :
    0 < paramCondOp Φ a b θ ε i j := by
  rw [paramCondOp_apply]
  exact div_pos (sinkhornPlan_pos (paramCost Φ θ) hab hε i j) (pair_left_pos hab i)

private theorem paramCondOp_isPositiveTransition (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    IsPositiveTransitionMatrix (paramCondOp Φ a b θ ε) := by
  rw [isPositiveTransitionMatrix_iff]
  refine ⟨paramCondOp_pos Φ hab hε θ, fun i ↦ ?_⟩
  simp_rw [paramCondOp_def]
  exact condOp_rowSum_eq_one (pair_left_pos hab)
    (sinkhornPlan_hasMarginals (paramCost Φ θ) hab ε) i

private theorem klDivRowSum_eq_relEntropy {QStar Q' : Mat K}
    (hQs : ∀ i j, 0 < QStar i j) (hQ' : ∀ i j, 0 < Q' i j) :
    klDivRowSum QStar Q' = relEntropy QStar Q' := by
  simp only [klDivRowSum_def, relEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hQs i j).ne' (hQ' i j).ne', mul_sub]

private theorem crossEntropy_sub_entropy_eq_relEntropy (QStar Q' : Mat K) :
    crossEntropy QStar Q' - (-∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j)) =
      relEntropy QStar Q' := by
  simp only [crossEntropy_def, relEntropy_def, Finset.sum_sub_distrib]; ring

private theorem relEntropy_nonneg_of_posTransition {QStar Q' : Mat K}
    (hQs : IsPositiveTransitionMatrix QStar) (hQ' : IsPositiveTransitionMatrix Q') :
    0 ≤ relEntropy QStar Q' := by
  have hQs' := (isPositiveTransitionMatrix_iff _).mp hQs
  have hQ'' := (isPositiveTransitionMatrix_iff _).mp hQ'
  have hmass : ∑ i : Fin K, ∑ j : Fin K, QStar i j = ∑ i : Fin K, ∑ j : Fin K, Q' i j := by
    simp_rw [hQs'.2, hQ''.2]
  exact relEntropy_nonneg (fun i j ↦ (hQs'.1 i j).le) hQ''.1 hmass

private theorem opNorm_le_frobNorm (A : Mat K) : ‖A‖ ≤ frobNorm A := by
  change ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A‖ ≤ frobNorm A
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x)) ?_
  have hsq1 : ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ *
      ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ =
      ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ ^ 2 := by ring
  have hsq2 : frobNorm A * ‖x‖ * (frobNorm A * ‖x‖) = (frobNorm A * ‖x‖) ^ 2 := by ring
  rw [hsq1, hsq2, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin K, ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x i‖ ^ 2
      = ∑ i : Fin K, (∑ j : Fin K, A i j * x.ofLp j) ^ 2 := by
        simp [mulVec, dotProduct]
    _ ≤ ∑ i : Fin K, (∑ j : Fin K, A i j ^ 2) * (∑ j : Fin K, x.ofLp j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x.ofLp
    _ = (∑ i : Fin K, ∑ j : Fin K, A i j ^ 2) * (∑ j : Fin K, ‖x j‖ ^ 2) := by
        simp [← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    _ = frobNorm A ^ 2 * ‖x‖ ^ 2 := by
        rw [sq_frobNorm, frobNormSq_eq_sum, EuclideanSpace.norm_sq_eq]
    _ = (frobNorm A * ‖x‖) ^ 2 := by ring

private theorem continuous_vecParamCondOp (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Continuous (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) := by
  have hpi : Continuous (fun θ : ParamSpace F ↦ fun p : Fin K × Fin K ↦
      paramCondOp Φ a b θ ε p.1 p.2) :=
    continuous_pi fun p ↦ (contDiff_paramCondOp_entry Φ hab hε p.1 p.2).continuous
  have heq : (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) =
      ⇑(EuclideanSpace.equiv (Fin K × Fin K) ℝ).symm ∘
        fun θ : ParamSpace F ↦ fun p : Fin K × Fin K ↦ paramCondOp Φ a b θ ε p.1 p.2 := by
    ext θ p
    rw [vecEquiv_apply]
    simp [EuclideanSpace.equiv]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin K × Fin K) ℝ).symm.continuous.comp hpi

section ObservationT5

private theorem exists_infDist_gap_on_compact {f : ParamSpace F → ℝ}
    (hf : Continuous f) {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    let argminSet := {θ ∈ Θ | ∀ θ' ∈ Θ, f θ ≤ f θ'}
    ∃ δ > 0, ∀ θ ∈ Θ, ∀ θ₀ ∈ argminSet, η ≤ Metric.infDist θ argminSet → f θ₀ + δ ≤ f θ := by
  intro argminSet
  obtain ⟨θStar, hθStar, hmin⟩ := hΘ.exists_isMinOn hΘ_ne hf.continuousOn
  have hStar_mem : θStar ∈ argminSet := ⟨hθStar, fun θ' hθ' ↦ hmin hθ'⟩
  let K_η := {θ ∈ Θ | η ≤ Metric.infDist θ argminSet}
  have hK_closed : IsClosed (K_η ∩ Θ) := by
    have heq : K_η ∩ Θ = Θ ∩ (fun θ : ParamSpace F ↦ Metric.infDist θ argminSet) ⁻¹' Ici η := by
      ext θ; simp only [K_η, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici]; tauto
    rw [heq]
    exact hΘ.isClosed.inter
      (isClosed_Ici.preimage (Metric.continuous_infDist_pt argminSet))
  have hK_compact : IsCompact K_η := by
    have heq : K_η = K_η ∩ Θ := by ext θ; simp only [K_η, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact hΘ.of_isClosed_subset hK_closed Set.inter_subset_right
  by_cases hK_ne : K_η.Nonempty
  · obtain ⟨θ₁, hθ₁, hmin₁⟩ := hK_compact.exists_isMinOn hK_ne hf.continuousOn
    have hθ₁_not : θ₁ ∉ argminSet := fun hmem ↦ by
      have h0 : Metric.infDist θ₁ argminSet = 0 := Metric.infDist_zero_of_mem hmem
      linarith [hθ₁.2]
    have hlt : f θStar < f θ₁ := by
      refine lt_of_le_of_ne (hStar_mem.2 θ₁ hθ₁.1) fun heq ↦ hθ₁_not ⟨hθ₁.1, fun θ' hθ' ↦ ?_⟩
      rw [← heq]; exact hStar_mem.2 θ' hθ'
    refine ⟨f θ₁ - f θStar, sub_pos.mpr hlt, fun θ hθ θ₀ hθ₀ hdist ↦ ?_⟩
    have hle1 : f θ₁ ≤ f θ := hmin₁ ⟨hθ, hdist⟩
    have heq0 : f θ₀ = f θStar := le_antisymm (hθ₀.2 θStar hθStar) (hStar_mem.2 θ₀ hθ₀.1)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, one_pos, fun θ hθ _ _ hdist ↦ ?_⟩
    have hmem : θ ∈ K_η := ⟨hθ, hdist⟩
    rw [hK_ne] at hmem
    exact hmem.elim

/-- **Observation 8.1(1) Set-valued convergence in probability (`obs:T5(1)`,
`sections/t5_misspecification.tex:87–90`)**:
for any approximate empirical risk minimizer sequence `θHat n ω ∈ Θ` with
`L_n(θHat n ω) ≤ inf_{θ ∈ Θ} L_n(θ) + rem n ω` (`rem →_p 0`),
`dist(θHat_n, argmin_{θ ∈ Θ} L_{Q*}(θ)) →_p 0`. -/
theorem tendstoInMeasure_infDist_argminSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {QHat : ℕ → Ω → Mat K} {QStar : Mat K}
    (hQHat_tendsto : TendstoInMeasure P QHat atTop (fun _ ↦ QStar))
    {θHat : ℕ → Ω → ParamSpace F} (hθHat_mem : ∀ n ω, θHat n ω ∈ Θ)
    {rem : ℕ → Ω → ℝ}
    (hERM : ∀ n ω, crossEntropy (QHat n ω) (paramCondOp Φ a b (θHat n ω) ε) ≤
      sInf ((fun θ : ParamSpace F ↦
        crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε)) '' Θ) + rem n ω)
    (hrem : TendstoInMeasure P rem atTop 0) :
    let argminSet := {θ ∈ Θ | ∀ θ' ∈ Θ,
      crossEntropy QStar (paramCondOp Φ a b θ ε) ≤
        crossEntropy QStar (paramCondOp Φ a b θ' ε)}
    TendstoInMeasure P (fun n ω ↦ Metric.infDist (θHat n ω) argminSet) atTop 0 := by
  intro argminSet
  let L_pop : ParamSpace F → ℝ := fun θ ↦ crossEntropy QStar (paramCondOp Φ a b θ ε)
  let L_emp : ℕ → Ω → ParamSpace F → ℝ := fun n ω θ ↦
    crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε)
  let U : ℕ → Ω → ℝ := fun n ω ↦
    sSup ((fun θ : ParamSpace F ↦ |L_emp n ω θ - L_pop θ|) '' Θ)
  have hulln := tendstoInMeasure_ulln_crossEntropy Φ hab hε hΘ hQHat_tendsto
  have hL_cont : Continuous L_pop := continuous_crossEntropy_paramCondOp Φ hab hε QStar
  obtain ⟨θ₀, hθ₀, hmin₀⟩ := hΘ.exists_isMinOn hΘ_ne hL_cont.continuousOn
  have hθ₀_arg : θ₀ ∈ argminSet := ⟨hθ₀, fun θ' hθ' ↦ hmin₀ hθ'⟩
  rw [tendstoInMeasure_iff_norm] at hulln hrem ⊢
  intro η hη
  obtain ⟨δ, hδ, hgap⟩ := exists_infDist_gap_on_compact hL_cont hΘ hΘ_ne hη
  have hsub : ∀ n : ℕ,
      {ω | η ≤ ‖Metric.infDist (θHat n ω) argminSet - (0 : Ω → ℝ) ω‖} ⊆
        {ω | δ / 4 ≤ ‖U n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | δ / 2 ≤ ‖rem n ω - (0 : Ω → ℝ) ω‖} := by
    intro n ω hω
    rw [mem_ofPred_eq, Pi.zero_apply, sub_zero,
      Real.norm_of_nonneg Metric.infDist_nonneg] at hω
    have hgap_ω : L_pop θ₀ + δ ≤ L_pop (θHat n ω) :=
      hgap (θHat n ω) (hθHat_mem n ω) θ₀ hθ₀_arg hω
    have hcont_diff : Continuous (fun θ : ParamSpace F ↦ |L_emp n ω θ - L_pop θ|) :=
      ((continuous_crossEntropy_paramCondOp Φ hab hε (QHat n ω)).sub hL_cont).abs
    have hbdd_U : BddAbove ((fun θ : ParamSpace F ↦ |L_emp n ω θ - L_pop θ|) '' Θ) :=
      (hΘ.image hcont_diff).bddAbove
    have hU1 : |L_emp n ω (θHat n ω) - L_pop (θHat n ω)| ≤ U n ω :=
      le_csSup hbdd_U (mem_image_of_mem _ (hθHat_mem n ω))
    have hU2 : |L_emp n ω θ₀ - L_pop θ₀| ≤ U n ω :=
      le_csSup hbdd_U (mem_image_of_mem _ hθ₀)
    have hbdd_emp : BddBelow ((fun θ : ParamSpace F ↦ L_emp n ω θ) '' Θ) :=
      (hΘ.image (continuous_crossEntropy_paramCondOp Φ hab hε (QHat n ω))).bddBelow
    have hinf_le : sInf ((fun θ : ParamSpace F ↦ L_emp n ω θ) '' Θ) ≤ L_emp n ω θ₀ :=
      csInf_le hbdd_emp (mem_image_of_mem _ hθ₀)
    have herm_ω : L_emp n ω (θHat n ω) ≤ L_emp n ω θ₀ + rem n ω := by
      linarith [hERM n ω, hinf_le]
    have hcomb : δ ≤ 2 * U n ω + rem n ω := by linarith [(abs_le.mp hU1).1, (abs_le.mp hU2).2]
    by_cases hU_case : δ / 4 ≤ U n ω
    · left
      rw [mem_ofPred_eq, Pi.zero_apply, sub_zero]
      exact hU_case.trans (le_abs_self _)
    · right
      rw [mem_ofPred_eq, Pi.zero_apply, sub_zero]
      push Not at hU_case
      exact (show δ / 2 ≤ rem n ω by linarith).trans (le_abs_self _)
  have hsum_tendsto : Tendsto
      (fun n : ℕ ↦ P {ω | δ / 4 ≤ ‖U n ω - (0 : Ω → ℝ) ω‖} +
        P {ω | δ / 2 ≤ ‖rem n ω - (0 : Ω → ℝ) ω‖})
      atTop (𝓝 (0 + 0)) :=
    (hulln (δ / 4) (by positivity)).add (hrem (δ / 2) (by positivity))
  rw [add_zero] at hsum_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun _ ↦ zero_le) fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _)

/-- **Observation 8.1(1) Unique-minimizer convergence in probability (`obs:T5(1)`,
`sections/t5_misspecification.tex:14–18, 84–86`)**:
when `argminSet = {θ†}`, both `θHat_n →_p θ†` and `Q_{θHat_n} →_p Q_{θ†}`. -/
theorem tendstoInMeasure_unique_minimizer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ)
    {QHat : ℕ → Ω → Mat K} {QStar : Mat K}
    (hQHat_tendsto : TendstoInMeasure P QHat atTop (fun _ ↦ QStar))
    {θHat : ℕ → Ω → ParamSpace F} (hθHat_mem : ∀ n ω, θHat n ω ∈ Θ)
    {rem : ℕ → Ω → ℝ}
    (hERM : ∀ n ω, crossEntropy (QHat n ω) (paramCondOp Φ a b (θHat n ω) ε) ≤
      sInf ((fun θ : ParamSpace F ↦
        crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε)) '' Θ) + rem n ω)
    (hrem : TendstoInMeasure P rem atTop 0) {θDag : ParamSpace F}
    (huniq : {θ ∈ Θ | ∀ θ' ∈ Θ,
      crossEntropy QStar (paramCondOp Φ a b θ ε) ≤
        crossEntropy QStar (paramCondOp Φ a b θ' ε)} = {θDag}) :
    TendstoInMeasure P θHat atTop (fun _ ↦ θDag) ∧
      TendstoInMeasure P (fun n ω ↦ paramCondOp Φ a b (θHat n ω) ε) atTop
        (fun _ ↦ paramCondOp Φ a b θDag ε) := by
  have hθDag_mem : θDag ∈ Θ := by
    have hmem : θDag ∈ ({θDag} : Set (ParamSpace F)) := mem_singleton θDag
    rw [← huniq] at hmem
    exact hmem.1
  have hinf := tendstoInMeasure_infDist_argminSet Φ hab hε hΘ ⟨θDag, hθDag_mem⟩
    hQHat_tendsto hθHat_mem hERM hrem
  rw [huniq] at hinf
  have hθ_tendsto : TendstoInMeasure P θHat atTop (fun _ ↦ θDag) := by
    rw [tendstoInMeasure_iff_dist]
    rw [tendstoInMeasure_iff_norm] at hinf
    intro η hη
    convert hinf η hη using 3 with n ω
    simp [Metric.infDist_singleton, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  refine ⟨hθ_tendsto, ?_⟩
  rw [tendstoInMeasure_iff_dist] at hθ_tendsto
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  have huc : UniformContinuousOn (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) Θ :=
    hΘ.uniformContinuousOn_of_continuous (continuous_vecParamCondOp Φ hab hε).continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hθ_tendsto δ hδ)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hvec := hδ_uc (θHat n ω) (hθHat_mem n ω) θDag hθDag_mem hlt
  rw [dist_eq_norm, ← map_sub, ← frobNorm_def] at hvec
  exact absurd ((opNorm_le_frobNorm _).trans_lt hvec) (not_lt.mpr hω)

/-- Feature-moment map `M(θ) = Φᵀ vec(π_θ)` (`sections/t3_wellposedness.tex:12`). -/
noncomputable def featureMoment (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) : ParamSpace F :=
  (featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε))

theorem featureMoment_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) :
    featureMoment Φ a b ε θ =
      (featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by rfl

@[simp, grind =] theorem featureMoment_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (θ : ParamSpace F) :
    featureMoment Φ a b ε θ =
      (featureCLM Φ).adjoint (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by rfl

private theorem vecEquiv_sinkhornPlan_eq_invRowScale (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (θ : ParamSpace F) (ε : ℝ) :
    vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε) =
      invRowScaleCLM a (vecEquiv K (paramCondOp Φ a b θ ε)) := by
  ext ⟨i, j⟩
  simp [invRowScaleCLM_apply, paramCondOp_apply, mul_div_cancel₀ _ (pair_left_pos hab i).ne']

private theorem lambdaMin_cleanedGram_mul_norm_sq_le [NeZero F] (Φ : Fin F → Mat K)
    (w : ParamSpace F) :
    (cleanedGram Φ).lambdaMin * ‖w‖ ^ 2 ≤ frobNorm (tangentProj (paramCost Φ w)) ^ 2 := by
  have hlo_q := inner_nonneg_of_posSemidef (Matrix.le_iff.mp
    (((cleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le _).mp le_rfl)) w
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_cleanedGram_toEuclideanLin,
    sub_nonneg, ← sq_frobNorm] at hlo_q
  exact hlo_q

/-- **Local Lipschitz stability transfer (`obs:T5(1)`, `sections/t5_misspecification.tex:90–95`)**:
on any convex regular domain `Θ_reg` where `planMin(π_θ) ≥ π_min > 0` and `IsFullRankOffGauge Φ`,
for all `θ₁, θ₂ ∈ Θ_reg`,
`‖θ₁ - θ₂‖ ≤ L_Θ * frobNorm (paramCondOp Φ a b θ₁ ε - paramCondOp Φ a b θ₂ ε)`. -/
theorem local_lipschitz_stability_transfer [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hfull : IsFullRankOffGauge Φ)
    {Θ_reg : Set (ParamSpace F)} (hconv : Convex ℝ Θ_reg) {π_min : ℝ} (hπ_pos : 0 < π_min)
    (hπ_min : ∀ θ ∈ Θ_reg, π_min ≤ planMin (sinkhornPlan (paramCost Φ θ) a b ε))
    {θ₁ θ₂ : ParamSpace F} (hθ₁ : θ₁ ∈ Θ_reg) (hθ₂ : θ₂ ∈ Θ_reg) :
    let L_Θ := (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
      (π_min * (cleanedGram Φ).lambdaMin)
    ‖θ₁ - θ₂‖ ≤ L_Θ * frobNorm (paramCondOp Φ a b θ₁ ε - paramCondOp Φ a b θ₂ ε) := by
  intro L_Θ
  have : NeZero K := hab.neZero_K
  have hgram_pos : 0 < (cleanedGram Φ).lambdaMin := cleanedGram_lambdaMin_pos hfull
  let γ : ℝ := (π_min / ε) * (cleanedGram Φ).lambdaMin
  have hγ_pos : 0 < γ := mul_pos (div_pos hπ_pos hε) hgram_pos
  set w := θ₁ - θ₂
  let ψ : ℝ → ℝ := fun t ↦ ⟪featureMoment Φ a b ε (θ₂ + t • w), w⟫_ℝ
  have hψ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ
      ⟪featureCLM Φ w, planSensitivityCLM a b (paramCost Φ (θ₂ + t • w)) ε (featureCLM Φ w)⟫_ℝ
      t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ θ₂ + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add θ₂
    have hM_deriv : HasFDerivAt (featureMoment Φ a b ε)
        ((featureCLM Φ).adjoint.comp
          ((planSensitivityCLM a b (paramCost Φ (θ₂ + t • w)) ε).comp (featureCLM Φ)))
        (θ₂ + t • w) :=
      (featureCLM Φ).adjoint.hasFDerivAt.comp (θ₂ + t • w)
        (hasFDerivAt_vecSinkhorn_param Φ hab hε (θ₂ + t • w))
    have hcomp := ((innerSL ℝ w).hasFDerivAt.comp (θ₂ + t • w) hM_deriv).comp_hasDerivAt t hline
    have hfn : ((innerSL ℝ w : ParamSpace F → ℝ) ∘ featureMoment Φ a b ε) ∘
        (fun s : ℝ ↦ θ₂ + s • w) = ψ := by
      ext s; simp only [ψ, Function.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact ContinuousLinearMap.adjoint_inner_right (featureCLM Φ) w _
  have hint : IntervalIntegrable (fun t : ℝ ↦
      ⟪featureCLM Φ w, planSensitivityCLM a b (paramCost Φ (θ₂ + t • w)) ε (featureCLM Φ w)⟫_ℝ)
      volume 0 1 := by
    have hvec_sp : Continuous (fun θ : ParamSpace F ↦
        vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) := by
      have heq_v : (fun θ : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε)) =
          ⇑(invRowScaleCLM a) ∘ (fun θ ↦ vecEquiv K (paramCondOp Φ a b θ ε)) := by
        ext θ p; exact vecEquiv_sinkhornPlan_eq_invRowScale Φ hab θ ε ▸ rfl
      rw [heq_v]
      exact (invRowScaleCLM a).continuous.comp (continuous_vecParamCondOp Φ hab hε)
    have hsens_cont : Continuous (fun t : ℝ ↦
        planSensitivityCLM a b (paramCost Φ (θ₂ + t • w)) ε (featureCLM Φ w)) := by
      have hderiv_eq : (fun t : ℝ ↦
          planSensitivityCLM a b (paramCost Φ (θ₂ + t • w)) ε (featureCLM Φ w)) =
          deriv ((fun θ' : ParamSpace F ↦ vecEquiv K (sinkhornPlan (paramCost Φ θ') a b ε)) ∘
            (fun s : ℝ ↦ θ₂ + s • w)) := by
        ext t p
        have hline : HasDerivAt (fun s : ℝ ↦ θ₂ + s • w) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).const_add θ₂
        have hd := (hasFDerivAt_vecSinkhorn_param Φ hab hε (θ₂ + t • w)).comp_hasDerivAt t hline
        rw [hd.deriv]
        rfl
      rw [hderiv_eq]
      exact ((contDiff_vecSinkhorn_line Φ hab hε θ₂ w).of_le
        (WithTop.coe_le_coe.mpr le_top)).continuous_deriv le_rfl
    exact (Continuous.inner continuous_const hsens_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ hint
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := γ * ‖w‖ ^ 2)) hint
    fun t ht ↦ by
      have hmem : θ₂ + t • w ∈ Θ_reg := by
        rw [show θ₂ + t • w = (1 - t) • θ₂ + t • θ₁ by module]
        exact hconv hθ₂ hθ₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hsand := (inner_planSensitivityCLM_sandwich hab hε (featureCLM Φ w)
        (C := paramCost Φ (θ₂ + t • w))).1
      have htp : ‖vecTangentProjCLM K (featureCLM Φ w)‖ =
          frobNorm (tangentProj (paramCost Φ w)) := by
        have h : featureCLM Φ w = -vecEquiv K (paramCost Φ w) := by rw [vecEquiv_paramCost, neg_neg]
        rw [h, map_neg, norm_neg, vecTangentProjCLM_vecEquiv, frobNorm_def]
      rw [htp] at hsand
      calc γ * ‖w‖ ^ 2
          = (π_min / ε) * ((cleanedGram Φ).lambdaMin * ‖w‖ ^ 2) := by ring
        _ ≤ (planMin (sinkhornPlan (paramCost Φ (θ₂ + t • w)) a b ε) / ε) *
              frobNorm (tangentProj (paramCost Φ w)) ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right (hπ_min _ hmem) hε.le)
              (lambdaMin_cleanedGram_mul_norm_sq_le Φ w)
              (mul_nonneg hgram_pos.le (sq_nonneg _))
              (div_nonneg (planMin_sinkhornPlan_pos _ hab hε).le hε.le)
        _ ≤ _ := hsand
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  have hsub_eq : ψ 1 - ψ 0 = ⟪featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂, w⟫_ℝ := by
    simp [ψ, w, inner_sub_left]
  have hmvt : γ * ‖w‖ ^ 2 ≤ ⟪featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂, w⟫_ℝ := by
    linarith
  have hcs := hmvt.trans (real_inner_le_norm (featureMoment Φ a b ε θ₁ -
    featureMoment Φ a b ε θ₂) w)
  have hM_diff : ‖featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂‖ ≤
      ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ *
        frobNorm (paramCondOp Φ a b θ₁ ε - paramCondOp Φ a b θ₂ ε) := by
    have heq : featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂ =
        ((featureCLM Φ).adjoint.comp (invRowScaleCLM a))
          (vecEquiv K (paramCondOp Φ a b θ₁ ε - paramCondOp Φ a b θ₂ ε)) := by
      simp only [featureMoment_apply, vecEquiv_sinkhornPlan_eq_invRowScale Φ hab,
        ContinuousLinearMap.comp_apply, map_sub]
    rw [heq]
    have hle := ((featureCLM Φ).adjoint.comp (invRowScaleCLM a)).le_opNorm
      (vecEquiv K (paramCondOp Φ a b θ₁ ε - paramCondOp Φ a b θ₂ ε))
    rwa [← frobNorm_def] at hle
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hε.le (norm_nonneg _))
      (mul_pos hπ_pos hgram_pos).le) (frobNorm_nonneg _)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hγw : γ * ‖w‖ ≤ ‖featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂‖ := by nlinarith
  have hdiv : ‖w‖ ≤ ‖featureMoment Φ a b ε θ₁ - featureMoment Φ a b ε θ₂‖ / γ :=
    (le_div_iff₀' hγ_pos).mpr hγw
  refine hdiv.trans ((div_le_div_of_nonneg_right hM_diff hγ_pos.le).trans_eq ?_)
  dsimp [L_Θ, γ]
  field_simp

/-- Estimator-level local Lipschitz stability transfer `‖θHat_n - θ†‖ ≤ L_Θ ‖Q_{θHat_n} - Q†‖_F`
(`sections/t5_misspecification.tex:94`). -/
theorem estimator_lipschitz_stability_transfer [NeZero F] (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hfull : IsFullRankOffGauge Φ)
    {Θ_reg : Set (ParamSpace F)} (hconv : Convex ℝ Θ_reg) {π_min : ℝ} (hπ_pos : 0 < π_min)
    (hπ_min : ∀ θ ∈ Θ_reg, π_min ≤ planMin (sinkhornPlan (paramCost Φ θ) a b ε))
    {θHat θDag : ParamSpace F} (hθHat : θHat ∈ Θ_reg) (hθDag : θDag ∈ Θ_reg) :
    let QDag := paramCondOp Φ a b θDag ε
    let L_Θ := (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
      (π_min * (cleanedGram Φ).lambdaMin)
    ‖θHat - θDag‖ ≤ L_Θ * frobNorm (paramCondOp Φ a b θHat ε - QDag) :=
  local_lipschitz_stability_transfer Φ hab hε hfull hconv hπ_pos hπ_min hθHat hθDag

end ObservationT5

/-! ### 5. Concrete `K = 3, F = 2` Joint Intended-Domain Witness -/

section JointWitness

private noncomputable def witnessMarg : Fin 3 → ℝ := fun _ ↦ 1 / 3

private noncomputable def witnessFeat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else
      if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
  | 1 => Matrix.of fun i j : Fin 3 ↦
      if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then -1 else
      if i = 2 ∧ j = 1 then -1 else if i = 2 ∧ j = 2 then 1 else 0

private noncomputable def witnessQStar : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (_ : Fin 3) (j : Fin 3) ↦ if j = 0 then 1 / 2 else 1 / 4

private theorem witnessMarg_isPositivePair :
    IsPositiveMarginalPair witnessMarg witnessMarg := by
  have hm : IsPositiveMarginal witnessMarg := by
    rw [isPositiveMarginal_iff]
    refine ⟨fun _ ↦ by norm_num [witnessMarg], ?_⟩
    simp [witnessMarg]
  exact isPositiveMarginalPair_iff.mpr ⟨hm, hm⟩

private theorem witnessFeat_mem_tangent (k : Fin 2) :
    witnessFeat k ∈ tangentSubspace 3 := by
  rw [mem_tangentSubspace_iff, hasMarginals_def]
  fin_cases k <;> refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [witnessFeat, Fin.sum_univ_three]
  · fin_cases j <;> simp [witnessFeat, Fin.sum_univ_three]
  · fin_cases i <;> simp [witnessFeat, Fin.sum_univ_three]
  · fin_cases j <;> simp [witnessFeat, Fin.sum_univ_three]

private theorem witnessFeat_isFullRankOffGauge : IsFullRankOffGauge witnessFeat := by
  rw [isFullRankOffGauge_iff, Submodule.eq_bot_iff]
  intro v hv
  have hgauge : paramCost witnessFeat v ∈ gaugeSubspace 3 := mem_gaugeKernel_iff.mp hv
  have htan : paramCost witnessFeat v ∈ tangentSubspace 3 := by
    rw [paramCost_eq_neg_sum, Fin.sum_univ_two]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (witnessFeat_mem_tangent 0))
      (Submodule.smul_mem _ _ (witnessFeat_mem_tangent 1)))
  have h0 : paramCost witnessFeat v = 0 :=
    (tangentProj_eq_self_of_mem htan).symm.trans (tangentProj_eq_zero_iff.mpr hgauge)
  have hv0 : v 0 = 0 := by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [paramCost_apply, Fin.sum_univ_two, witnessFeat] at h00
    linarith
  have hv1 : v 1 = 0 := by
    have h22 := congr_fun (congr_fun h0 2) 2
    simp [paramCost_apply, Fin.sum_univ_two, witnessFeat] at h22
    linarith
  ext k
  fin_cases k
  · exact hv0
  · exact hv1

private theorem witnessQStar_isPosTrans : IsPositiveTransitionMatrix witnessQStar := by
  rw [isPositiveTransitionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> simp [witnessQStar]
  · simp [witnessQStar, Fin.sum_univ_three]; norm_num

private theorem witnessQStar_not_mem_model (Θ : Set (ParamSpace 2)) :
    witnessQStar ∉ otModelSet witnessFeat witnessMarg witnessMarg 1 Θ := by
  intro hmem
  rw [mem_otModelSet_iff] at hmem
  obtain ⟨θ, _, hQ⟩ := hmem
  have hmarg := (hasMarginals_def _ _ _).mp
    (sinkhornPlan_hasMarginals (paramCost witnessFeat θ) witnessMarg_isPositivePair 1)
  have hcol0 := hmarg.2 0
  have hentry : ∀ i : Fin 3,
      sinkhornPlan (paramCost witnessFeat θ) witnessMarg witnessMarg 1 i 0 =
        (1 / 3 : ℝ) * witnessQStar i 0 := fun i ↦ by
    have h0 := congr_fun (congr_fun hQ i) 0
    rw [paramCondOp_apply] at h0
    have ha : witnessMarg i = 1 / 3 := rfl
    rw [ha] at h0
    linarith
  simp_rw [hentry] at hcol0
  simp [witnessQStar, witnessMarg] at hcol0

/-- **Concrete `K = 3, F = 2` joint intended-domain witness (`exists_joint_paper_witness`)**:
jointly instantiates `IsPositiveMarginalPair`, `IsFullRankOffGauge`, strictly positive conditional
Jacobian smallest singular value `minSingularValue (condJacobianCLM ...) > 0`, local strong
convexity and PL/smoothness of `popCrossEntropyObj` around `θStar`, and non-vacuous strict
misspecified projection residual bounds `0 < minKLResidual ... ≤ klDivRowSum ...` and
`0 < projResidual ... ≤ crossEntropy ...`. -/
theorem exists_joint_paper_witness :
    ∃ (a b : Fin 3 → ℝ) (Φ : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
      (θStar : ParamSpace 2) (Θ : Set (ParamSpace 2)) (QStar : Matrix (Fin 3) (Fin 3) ℝ),
      IsPositiveMarginalPair a b ∧
      IsFullRankOffGauge Φ ∧
      0 < ε ∧
      0 < minSingularValue (condJacobianCLM Φ a b θStar ε) ∧
      (∃ (r μ₀ L_ℓ : ℝ), 0 < r ∧ 0 < μ₀ ∧ μ₀ < L_ℓ ∧
        StrongConvexOn (Metric.ball θStar r) μ₀
          (popCrossEntropyObj Φ (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) θStar ε
            (fun _ ↦ 1) (fun _ _ ↦ 1)) ∧
        Optimization.IsPolyakLojasiewiczOn μ₀
          (popCrossEntropyObj Φ (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) θStar ε
            (fun _ ↦ 1) (fun _ _ ↦ 1) θStar)
          (Metric.ball θStar r)
          (popCrossEntropyObj Φ (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) θStar ε
            (fun _ ↦ 1) (fun _ _ ↦ 1))
          (gradient (popCrossEntropyObj Φ (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) θStar ε
            (fun _ ↦ 1) (fun _ _ ↦ 1)))) ∧
      IsCompact Θ ∧ Convex ℝ Θ ∧ θStar ∈ Θ ∧
      IsPositiveTransitionMatrix QStar ∧
      0 < minKLResidual Φ a b ε Θ QStar ∧
      0 < projResidual Φ a b ε Θ QStar -
        (-∑ i : Fin 3, ∑ j : Fin 3, QStar i j * Real.log (QStar i j)) ∧
      projResidual Φ a b ε Θ QStar ≤ crossEntropy QStar (paramCondOp Φ a b θStar ε) := by
  let θStar : ParamSpace 2 := 0
  let Θ : Set (ParamSpace 2) := Metric.closedBall θStar 1
  have hab := witnessMarg_isPositivePair
  have hfull := witnessFeat_isFullRankOffGauge
  have hgram_pos : 0 < (cleanedGram witnessFeat).lambdaMin :=
    cleanedGram_lambdaMin_pos hfull
  have hsv_pos :
      0 < minSingularValue (condJacobianCLM witnessFeat witnessMarg witnessMarg θStar 1) := by
    have hlo := minSingularValue_condJacobianCLM_ge witnessFeat hab zero_lt_one θStar
    have hpi := planMin_sinkhornPlan_pos (paramCost witnessFeat θStar) hab zero_lt_one
    have hamax : 0 < vecMax witnessMarg := lt_of_lt_of_le (pair_left_vecMin_pos hab)
      ((vecMin_le witnessMarg 0).trans (le_vecMax witnessMarg 0))
    have hpos : 0 < (planMin (sinkhornPlan (paramCost witnessFeat θStar) witnessMarg witnessMarg 1)
        / (vecMax witnessMarg * 1)) * Real.sqrt (cleanedGram witnessFeat).lambdaMin :=
      mul_pos (div_pos hpi (mul_pos hamax zero_lt_one)) (Real.sqrt_pos.mpr hgram_pos)
    exact hpos.trans_le hlo
  have hcurv := hessQuad_popCrossEntropyObj_lower_bound witnessFeat
    (fun _ : Fin 1 ↦ hab) θStar zero_lt_one (w := fun _ : Fin 1 ↦ 1)
    (fun _ ↦ zero_le_one) (by simp) hfull
  set μ := (multiPlanMin (fun _ : Fin 1 ↦
      sinkhornPlan (paramCost witnessFeat θStar) witnessMarg witnessMarg 1) ^ 2 / 1 ^ 2) *
    (cleanedGram witnessFeat).lambdaMin
  have hμ_pos : 0 < μ := hcurv.1
  obtain ⟨r, L_ℓ, hr_pos, hμ₀_L, hstrong, hpl, _⟩ :=
    thm_T4_monotone_gd_convergence witnessFeat
      (fun _ : Fin 1 ↦ hab) θStar zero_lt_one (w := fun _ : Fin 1 ↦ 1)
      (fun _ ↦ zero_le_one) (by simp) hfull (μ₀ := μ / 2)
      (half_pos hμ_pos) (half_lt_self hμ_pos)
  have hΘ_comp : IsCompact Θ := isCompact_closedBall θStar 1
  have hΘ_conv : Convex ℝ Θ := convex_closedBall θStar 1
  have hθStar_mem : θStar ∈ Θ := Metric.mem_closedBall_self zero_le_one
  have hQs := witnessQStar_isPosTrans
  have hQs' := (isPositiveTransitionMatrix_iff _).mp hQs
  obtain ⟨Q_proj, hQ_proj_mem, hQ_proj_eq, _⟩ :=
    exists_isMinOn_projResidual witnessFeat hab zero_lt_one hΘ_comp ⟨θStar, hθStar_mem⟩ witnessQStar
  obtain ⟨Q_kl, hQ_kl_mem, hQ_kl_eq, _⟩ :=
    exists_isMinOn_minKLResidual witnessFeat hab zero_lt_one hΘ_comp ⟨θStar,
      hθStar_mem⟩ witnessQStar
  have hrel_pos : ∀ Q' ∈ otModelSet witnessFeat witnessMarg witnessMarg 1 Θ,
      0 < relEntropy witnessQStar Q' := fun Q' hQ' ↦ by
    obtain ⟨θ', _, rfl⟩ := (mem_otModelSet_iff _ _ _ _ _ _).mp hQ'
    have hQp := paramCondOp_isPositiveTransition witnessFeat hab zero_lt_one θ'
    have hQp' := (isPositiveTransitionMatrix_iff _).mp hQp
    have hnn := relEntropy_nonneg_of_posTransition hQs hQp
    have hne : witnessQStar ≠ paramCondOp witnessFeat witnessMarg witnessMarg θ' 1 :=
      fun heq ↦ witnessQStar_not_mem_model Θ (heq ▸ hQ')
    have hmass : ∑ i : Fin 3, ∑ j : Fin 3, witnessQStar i j =
        ∑ i : Fin 3, ∑ j : Fin 3, paramCondOp witnessFeat witnessMarg witnessMarg θ' 1 i j := by
      simp_rw [hQs'.2, hQp'.2]
    exact lt_of_le_of_ne hnn fun h0 ↦ hne ((relEntropy_eq_zero_iff
      (fun i j ↦ (hQs'.1 i j).le) hQp'.1 hmass).mp h0.symm)
  refine ⟨witnessMarg, witnessMarg, witnessFeat, 1, θStar, Θ, witnessQStar, hab, hfull,
    zero_lt_one, hsv_pos, ⟨r, μ / 2, L_ℓ, hr_pos, half_pos hμ_pos, hμ₀_L, hstrong, hpl⟩,
    hΘ_comp, hΘ_conv, hθStar_mem, hQs, ?_, ?_, ?_⟩
  · obtain ⟨θ_k, _, hEq⟩ := (mem_otModelSet_iff _ _ _ _ _ _).mp hQ_kl_mem
    have hQp := (isPositiveTransitionMatrix_iff _).mp
      (paramCondOp_isPositiveTransition witnessFeat hab zero_lt_one θ_k)
    rw [← hQ_kl_eq, hEq, klDivRowSum_eq_relEntropy hQs'.1 hQp.1]
    exact hrel_pos _ (hEq ▸ hQ_kl_mem)
  · rw [← hQ_proj_eq, crossEntropy_sub_entropy_eq_relEntropy]
    exact hrel_pos Q_proj hQ_proj_mem
  · exact (obs_T5_residual_bounds witnessFeat hab zero_lt_one ⟨θStar, hθStar_mem⟩ hQs).2.2.2
      _ ((mem_otModelSet_iff _ _ _ _ _ _).mpr ⟨θStar, hθStar_mem, rfl⟩) |>.1

end JointWitness

end Papers.arxiv_2608_13201
