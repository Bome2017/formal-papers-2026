module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.ClusteringBridge

/-!
# DBSPEC Asymptotic Consistency Engine

Measurability of sample spectral embeddings and asymptotic DBSPEC clustering consistency for
Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent
geometry* (`arXiv:2608.11321v1`), Section 5.2 and Appendix A.3:

* `BlockEigenData.measurable_sampleEmbedding_eval`,
  `BlockEigenData.measurableSet_continuity_event`,
  `BlockEigenData.measurableSet_discontinuity_event`: measurability of sample spectral embedding
  coordinates and pairwise continuity/discontinuity events.
* `BlockEigenData.lem_goodCore`, `BlockEigenData.lem_denseConnected`,
  `BlockEigenData.lem_notDense`: `a.a.s.` core-point, intra-cluster density-connectivity, and
  inter-cluster separation properties (`lem: GoodCore`, `lem: DenseConnected`, `lem: NotDense`).
* `BlockEigenData.algGuarantee_admissibleRange`: full admissible-range DBSPEC recovery engine
  for any `BlockEigenData` satisfying inter-cluster embedding separation.

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

section AsymptoticEngine

lemma BlockEigenData.measurable_sampleEmbedding_eval {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω) (n : ℕ) (v : Fin n)
    (j : Fin (M.spectralCount B)) :
    Measurable fun ω : Ω n ↦ D.sampleEmbedding hB h0 n (S.Z n ω) v j := by
  let p := (D.eigPairIdx hB h0 j).1
  let coord : Fin n → Ω n → ℝ := fun r ω ↦ D.contEigenfun p (S.Z n ω r)
  have hcoord_meas : ∀ r, Measurable (coord r) := fun r ↦
    (D.measurable_contEigenfun p).comp ((measurable_pi_apply r).comp (S.measurable_Z n))
  let vec : Ω n → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun r : Fin n ↦ coord r ω
  let gnorm : Ω n → ℝ := fun ω ↦ ‖vec ω‖
  have hgnorm_eq : gnorm = fun ω ↦ Real.sqrt (∑ r : Fin n, coord r ω ^ 2) := by
    ext ω
    dsimp only [gnorm, vec]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hgnorm_meas : Measurable gnorm := by
    rw [hgnorm_eq]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦ (hcoord_meas r).pow_const 2).sqrt
  have hval_eq : (fun ω : Ω n ↦ D.sampleEmbedding hB h0 n (S.Z n ω) v j) =
      fun ω ↦ if gnorm ω = 0 then (0 : ℝ) else (gnorm ω)⁻¹ * coord v ω := by
    ext ω
    simp only [BlockEigenData.sampleEmbedding_apply, BlockEigenData.sampleEigenMat_apply,
      BlockEigenData.sampleEigenCol_apply]
    change (unitNormCol (vec ω)) v = _
    by_cases h0' : gnorm ω = 0
    · have hv0 : vec ω = 0 := norm_eq_zero.mp h0'
      rw [hv0, unitNormCol_zero, PiLp.zero_apply, ite_eq_left_iff.mpr fun h ↦ (h h0').elim]
    · have hvne : vec ω ≠ 0 := norm_ne_zero_iff.mp h0'
      rw [unitNormCol_of_ne_zero hvne, PiLp.smul_apply, smul_eq_mul,
        ite_eq_right_iff.mpr fun h ↦ (h0' h).elim]
  rw [hval_eq]
  exact Measurable.ite (hgnorm_meas (measurableSet_singleton 0)) measurable_const
    (hgnorm_meas.inv.mul (hcoord_meas v))

private lemma measurable_sampleEmbedding_norm_sub {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (n : ℕ) (v w : Fin n) :
    Measurable fun ω : Ω n ↦
      ‖D.sampleEmbedding hB h0 n (S.Z n ω) v - D.sampleEmbedding hB h0 n (S.Z n ω) w‖ := by
  have heq : (fun ω : Ω n ↦
      ‖D.sampleEmbedding hB h0 n (S.Z n ω) v - D.sampleEmbedding hB h0 n (S.Z n ω) w‖) =
      fun ω ↦ Real.sqrt (∑ j : Fin (M.spectralCount B),
        (D.sampleEmbedding hB h0 n (S.Z n ω) v j -
          D.sampleEmbedding hB h0 n (S.Z n ω) w j) ^ 2) := by
    ext ω
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    ((D.measurable_sampleEmbedding_eval hB h0 S n v j).sub
      (D.measurable_sampleEmbedding_eval hB h0 S n w j)).pow_const 2).sqrt

lemma BlockEigenData.measurableSet_continuity_event {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω) (δ ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < ε / √(n : ℝ)} := by
  have heq : {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < ε / √(n : ℝ)} =
      ⋂ p : Fin n × Fin n,
        ({ω : Ω n | dist (S.X_rv n p.1 ω) (S.X_rv n p.2 ω) < δ}ᶜ ∪
         {ω : Ω n | S.label n p.1 ω = S.label n p.2 ω}ᶜ ∪
         {ω : Ω n | ‖D.sampleEmbedding hB h0 n (S.Z n ω) p.1 -
           D.sampleEmbedding hB h0 n (S.Z n ω) p.2‖ < ε / √(n : ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Prod.forall]
    refine ⟨fun h v w ↦ ?_, fun h v w hd hl ↦ ?_⟩
    · by_cases hd : dist (S.X_rv n v ω) (S.X_rv n w ω) < δ
      · by_cases hl : S.label n v ω = S.label n w ω
        · exact Or.inr (h v w hd hl)
        · exact Or.inl (Or.inr hl)
      · exact Or.inl (Or.inl hd)
    · rcases h v w with (hd' | hl') | hbd
      · exact (hd' hd).elim
      · exact (hl' hl).elim
      · exact hbd
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hdist_m : MeasurableSet {ω : Ω n | dist (S.X_rv n p.1 ω) (S.X_rv n p.2 ω) < δ} :=
    ((S.h_meas_X n p.1).dist (S.h_meas_X n p.2)) measurableSet_Iio
  have hlab_m : MeasurableSet {ω : Ω n | S.label n p.1 ω = S.label n p.2 ω} :=
    measurableSet_eq_fun (S.h_meas_label n p.1) (S.h_meas_label n p.2)
  have hnorm_m : MeasurableSet {ω : Ω n | ‖D.sampleEmbedding hB h0 n (S.Z n ω) p.1 -
      D.sampleEmbedding hB h0 n (S.Z n ω) p.2‖ < ε / √(n : ℝ)} :=
    (measurable_sampleEmbedding_norm_sub D hB h0 S n p.1 p.2) measurableSet_Iio
  exact (hdist_m.compl.union hlab_m.compl).union hnorm_m

lemma BlockEigenData.measurableSet_discontinuity_event {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω) (ε₀ : ℝ) (n : ℕ) :
    MeasurableSet {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w‖} := by
  have heq : {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w‖} =
      ⋂ p : Fin n × Fin n,
        ({ω : Ω n | S.label n p.1 ω = S.label n p.2 ω} ∪
         {ω : Ω n | ε₀ / √(n : ℝ) < ‖D.sampleEmbedding hB h0 n (S.Z n ω) p.1 -
           D.sampleEmbedding hB h0 n (S.Z n ω) p.2‖}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Prod.forall]
    refine ⟨fun h v w ↦ ?_, fun h v w hne ↦ ?_⟩
    · by_cases hl : S.label n v ω = S.label n w ω
      · exact Or.inl hl
      · exact Or.inr (h v w hl)
    · rcases h v w with hl | hbd
      · exact (hne hl).elim
      · exact hbd
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hlab_m : MeasurableSet {ω : Ω n | S.label n p.1 ω = S.label n p.2 ω} :=
    measurableSet_eq_fun (S.h_meas_label n p.1) (S.h_meas_label n p.2)
  have hnorm_m : MeasurableSet {ω : Ω n | ε₀ / √(n : ℝ) <
      ‖D.sampleEmbedding hB h0 n (S.Z n ω) p.1 -
        D.sampleEmbedding hB h0 n (S.Z n ω) p.2‖} :=
    (measurable_sampleEmbedding_norm_sub D hB h0 S n p.1 p.2) measurableSet_Ioi
  exact hlab_m.union hnorm_m

private lemma aas_good_core_bounds {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    {c₁ C₂ δ_cont η_cap γ : ℝ} (hη_cap : 0 < η_cap) (hγ_pos : 0 < γ)
    (h_cont : Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ_cont → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < (c₁ / 2) / √(n : ℝ)})
    {r : ℕ} (hr : 1 ≤ r) (U : Fin r → Set M.X)
    (hU_open : ∀ j, IsOpen (U j)) (hU_ne : ∀ j, (U j).Nonempty)
    (hC₂_lt : ∀ j s, C₂ < M.μ.real (U j) * M.q s) :
    ∃ η_bad : ℝ, 0 < η_bad ∧ η_bad < η_cap ∧
      Aas S.prob fun n ↦ {ω : Ω n |
        1 ≤ n ∧
        (∃ hA : (S.A n ω).IsSymm,
          eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B ∧
          ∀ V_hat : Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)),
            IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
              (M.spectralCount B) V_hat →
              ∃ O ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ,
                frobeniusNorm (hatPsiMat V_hat * O - D.sampleEigenMat hB h0 n (S.Z n ω)) ≤
                  γ * √η_bad) ∧
        (∀ v w : Fin n, dist (S.X_rv n v ω) (S.X_rv n w ω) < δ_cont →
          S.label n v ω = S.label n w ω →
            ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
              D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < (c₁ / 2) / √(n : ℝ)) ∧
        (∀ s : Fin k, |((Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card : ℝ) -
          M.q s * (n : ℝ)| ≤ η_bad * (n : ℝ)) ∧
        (∀ j s, C₂ * (n : ℝ) + η_bad * (n : ℝ) ≤
          ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
            (fun v ↦ S.label n v ω) (U j) s).card : ℝ)) ∧
        (∀ j j' s, (U j ∩ U j').Nonempty →
          0 < ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
            (fun v ↦ S.label n v ω) (U j ∩ U j') s).card : ℝ) - η_bad * (n : ℝ))} := by
  classical
  have : M.μ.IsOpenPosMeasure := M.hμ_openPos
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  let gapU : Fin r × Fin k → ℝ := fun p ↦ M.μ.real (U p.1) * M.q p.2 - C₂
  have hgapU_pos : ∀ p : Fin r × Fin k, 0 < gapU p := fun p ↦ by
    dsimp only [gapU]; linarith [hC₂_lt p.1 p.2]
  have h_nonempty_rk : (Finset.univ : Finset (Fin r × Fin k)).Nonempty :=
    ⟨(⟨0, hr⟩, ⟨0, lt_of_lt_of_le (by norm_num) M.hk⟩), Finset.mem_univ _⟩
  let P_uu : Finset (Fin r × Fin r × Fin k) :=
    Finset.univ.filter fun p : Fin r × Fin r × Fin k ↦ (U p.1 ∩ U p.2.1).Nonempty
  have hP_uu_ne : P_uu.Nonempty := by
    have hk_pos : 0 < k := lt_of_lt_of_le (by norm_num) M.hk
    refine ⟨(⟨0, hr⟩, ⟨0, hr⟩, ⟨0, hk_pos⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Set.inter_self]; exact hU_ne ⟨0, hr⟩
  have hUU_pos : ∀ p ∈ P_uu, 0 < M.μ.real (U p.1 ∩ U p.2.1) * M.q p.2.2 := fun p hp ↦ by
    have hne : (U p.1 ∩ U p.2.1).Nonempty := (Finset.mem_filter.mp hp).2
    have hopen : IsOpen (U p.1 ∩ U p.2.1) := (hU_open p.1).inter (hU_open p.2.1)
    have hμ_pos : 0 < M.μ.real (U p.1 ∩ U p.2.1) :=
      ENNReal.toReal_pos (hopen.measure_pos M.μ hne).ne' (measure_ne_top M.μ _)
    exact mul_pos hμ_pos (M.hq_pos p.2.2)
  let m₁ : ℝ := (Finset.univ : Finset (Fin r × Fin k)).inf' h_nonempty_rk gapU
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff h_nonempty_rk).mpr fun p _ ↦ hgapU_pos p
  let m₂ : ℝ := P_uu.inf' hP_uu_ne fun p ↦ M.μ.real (U p.1 ∩ U p.2.1) * M.q p.2.2
  have hm₂_pos : 0 < m₂ := (Finset.lt_inf'_iff hP_uu_ne).mpr hUU_pos
  let η_bad : ℝ := min (η_cap / 2) (min (m₁ / 4) (m₂ / 4))
  have hη_bad_pos : 0 < η_bad :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let η_frob : ℝ := γ * √η_bad
  have haas_eig := D.eigenvectorsMatch_aas hB h0 hfront h_sparsity S (by positivity : 0 < η_frob)
  have haas_n1 : Aas S.prob fun n ↦ {ω : Ω n | 1 ≤ n} := by
    rw [aas_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := S.instProb n
    simp [hn]
  have hmeas_n1 : ∀ n, MeasurableSet {ω : Ω n | 1 ≤ n} := fun n ↦ by
    by_cases hn : 1 ≤ n <;> simp [hn]
  have haas_lab : Aas S.prob fun n ↦ ⋂ s ∈ (Finset.univ : Finset (Fin k)), {ω : Ω n |
      |((Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card : ℝ) -
        M.q s * (n : ℝ)| ≤ η_bad * (n : ℝ)} :=
    aas_finset_iInter S.instProb (Finset.univ : Finset (Fin k)) _
      (fun s _ n ↦ by
        have hfilt : ∀ ω : Ω n, (Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s) =
            clusterRegionSet (fun v ↦ S.X_rv n v ω) (fun v ↦ S.label n v ω) Set.univ s :=
          fun ω ↦ by ext v; simp
        have heq : {ω : Ω n | |((Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s).card : ℝ) -
              M.q s * (n : ℝ)| ≤ η_bad * (n : ℝ)} =
            {ω : Ω n | |((clusterRegionSet (fun v ↦ S.X_rv n v ω)
              (fun v ↦ S.label n v ω) Set.univ s).card : ℝ) -
              M.q s * (n : ℝ)| ≤ η_bad * (n : ℝ)} := by
          ext ω; simp [hfilt ω]
        rw [heq]
        exact (continuous_abs.measurable.comp
          ((measurable_card_clusterRegionSet S MeasurableSet.univ s n).sub measurable_const))
          measurableSet_Iic)
      (fun s _ ↦ aas_card_filter_label_abs_le S s hη_bad_pos)
  have haas_U : Aas S.prob fun n ↦ ⋂ p ∈ (Finset.univ : Finset (Fin r × Fin k)), {ω : Ω n |
      (M.μ.real (U p.1) * M.q p.2 - η_bad) * (n : ℝ) ≤
        ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
          (fun v ↦ S.label n v ω) (U p.1) p.2).card : ℝ)} :=
    aas_finset_iInter S.instProb (Finset.univ : Finset (Fin r × Fin k)) _
      (fun p _ n ↦ (measurable_card_clusterRegionSet S (hU_open p.1).measurableSet p.2 n)
        measurableSet_Ici)
      (fun p _ ↦ aas_card_clusterRegionSet_ge S (hU_open p.1).measurableSet p.2 hη_bad_pos)
  have haas_UU : Aas S.prob fun n ↦ ⋂ p ∈ P_uu, {ω : Ω n |
      (M.μ.real (U p.1 ∩ U p.2.1) * M.q p.2.2 - η_bad) * (n : ℝ) ≤
        ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
          (fun v ↦ S.label n v ω) (U p.1 ∩ U p.2.1) p.2.2).card : ℝ)} :=
    aas_finset_iInter S.instProb P_uu _
      (fun p _ n ↦ (measurable_card_clusterRegionSet S
        ((hU_open p.1).inter (hU_open p.2.1)).measurableSet p.2.2 n) measurableSet_Ici)
      (fun p _ ↦ aas_card_clusterRegionSet_ge S
        ((hU_open p.1).inter (hU_open p.2.1)).measurableSet p.2.2 hη_bad_pos)
  have h1 := @Aas.inter _ _ S.prob S.instProb _ _ haas_eig haas_n1 hmeas_n1
  have h2 := @Aas.inter _ _ S.prob S.instProb _ _ h1 h_cont
    (fun n ↦ D.measurableSet_continuity_event hB h0 S δ_cont (c₁ / 2) n)
  have h3 := @Aas.inter _ _ S.prob S.instProb _ _ h2 haas_lab fun n ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.univ : Finset (Fin k))) fun s _ ↦ by
      have hfilt : ∀ ω : Ω n, (Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s) =
          clusterRegionSet (fun v ↦ S.X_rv n v ω) (fun v ↦ S.label n v ω) Set.univ s :=
        fun ω ↦ by ext v; simp
      simp_rw [hfilt]
      exact (continuous_abs.measurable.comp
        ((measurable_card_clusterRegionSet S MeasurableSet.univ s n).sub measurable_const))
        measurableSet_Iic
  have h4 := @Aas.inter _ _ S.prob S.instProb _ _ h3 haas_U fun n ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.univ : Finset (Fin r × Fin k)))
      fun p _ ↦ (measurable_card_clusterRegionSet S (hU_open p.1).measurableSet p.2 n)
        measurableSet_Ici
  have h5 := @Aas.inter _ _ S.prob S.instProb _ _ h4 haas_UU fun n ↦
    MeasurableSet.biInter (Finset.countable_toSet P_uu) fun p _ ↦
      (measurable_card_clusterRegionSet S ((hU_open p.1).inter (hU_open p.2.1)).measurableSet
        p.2.2 n) measurableSet_Ici
  refine ⟨η_bad, hη_bad_pos, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_cap)
  refine @Aas.mono _ _ S.prob S.instProb _ _ h5 (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨⟨⟨⟨⟨⟨hA, hcnt, hV_eig⟩, hn1⟩, hcont_ω⟩, hlab_ω⟩, hU_ω⟩, hUU_ω⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  refine ⟨hn1, ⟨hA, hcnt, fun V_hat hV ↦ ?_⟩, hcont_ω, ?_, ?_, ?_⟩
  · obtain ⟨O, hO, hfrob⟩ := hV_eig V_hat hV
    exact ⟨O, hO, hfrob.le⟩
  · exact fun s ↦ Set.mem_iInter₂.mp hlab_ω s (Finset.mem_univ s)
  · intro j s
    have hmem := Set.mem_iInter₂.mp hU_ω (j, s) (Finset.mem_univ (j, s))
    simp only [Set.mem_ofPred_eq] at hmem
    have hm1_le : m₁ ≤ M.μ.real (U j) * M.q s - C₂ := Finset.inf'_le gapU (Finset.mem_univ (j, s))
    have hη_m1 : η_bad ≤ m₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hcoef : C₂ + η_bad ≤ M.μ.real (U j) * M.q s - η_bad := by linarith
    calc C₂ * (n : ℝ) + η_bad * (n : ℝ) = (C₂ + η_bad) * (n : ℝ) := by ring
      _ ≤ (M.μ.real (U j) * M.q s - η_bad) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoef hn_pos.le
      _ ≤ _ := hmem
  · intro j j' s hne
    have hp : (j, j', s) ∈ P_uu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hmem := Set.mem_iInter₂.mp hUU_ω (j, j', s) hp
    simp only [Set.mem_ofPred_eq] at hmem
    have hm2_le : m₂ ≤ M.μ.real (U j ∩ U j') * M.q s :=
      Finset.inf'_le (fun p : Fin r × Fin r × Fin k ↦ M.μ.real (U p.1 ∩ U p.2.1) * M.q p.2.2) hp
    have hη_m2 : η_bad ≤ m₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hpos_coef : 0 < M.μ.real (U j ∩ U j') * M.q s - 2 * η_bad := by linarith
    have hlt_mul : 0 < (M.μ.real (U j ∩ U j') * M.q s - 2 * η_bad) * (n : ℝ) :=
      mul_pos hpos_coef hn_pos
    linarith

/-- Asymptotically almost sure core-point property for `goodIndices`
(`main.tex`, Lemma `lem: GoodCore`). -/
theorem BlockEigenData.lem_goodCore {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) (V_hat n ω))
    (O : ∀ n, Ω n → Matrix (Fin (M.spectralCount B)) (Fin (M.spectralCount B)) ℝ)
    (hO : ∀ n ω, O n ω ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ ∧
      frobeniusNorm (hatPsiMat (V_hat n ω) * O n ω - D.sampleEigenMat hB h0 n (S.Z n ω)) =
        procrustesDist (hatPsiMat (V_hat n ω)) (D.sampleEigenMat hB h0 n (S.Z n ω)))
    {c₁ C₂ γ δ_cont : ℝ} (hγ_pos : 0 < γ) (hγ_c₁ : γ ≤ c₁ / 4)
    (h_cont : Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ_cont → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < (c₁ / 2) / √(n : ℝ)})
    {r : ℕ} (hr : 1 ≤ r) (U : Fin r → Set M.X) (hU_open : ∀ j, IsOpen (U j))
    (hU_ne : ∀ j, (U j).Nonempty) (hU_cov : (⋃ j, U j) = Set.univ)
    (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hC₂_lt : ∀ j s, C₂ < M.μ.real (U j) * M.q s)
    (ε_n minPts_n : ℕ → ℝ) (hε_lo : ∀ n : ℕ, c₁ / √(n : ℝ) ≤ ε_n n)
    (hminPts_hi : ∀ n : ℕ, minPts_n n ≤ C₂ * (n : ℝ)) :
    Aas S.prob fun n ↦ {ω : Ω n | ∀ w ∈ goodIndices (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ,
      IsCorePoint (V_hat n ω) (ε_n n) (minPts_n n) w} := by
  obtain ⟨η_bad, hη_pos, _, haas⟩ := aas_good_core_bounds D hB h0 hfront h_sparsity S
    one_pos hγ_pos h_cont hr U hU_open hU_ne hC₂_lt
  refine @Aas.mono _ _ S.prob S.instProb _ _ haas (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨hn1, ⟨hA, hcnt, hV_eig⟩, hcont_ω, _, hU_ω, _⟩
  obtain ⟨O', hO', hfrob'⟩ := hV_eig (V_hat n ω) (hV_hat n ω hA hcnt)
  have hIgood_bad : ((Finset.univ \ goodIndices (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ).card : ℝ) ≤ η_bad * (n : ℝ) := by
    refine card_compl_goodIndices_le_of_frobeniusNorm_le hn1 (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) hγ_pos hη_pos.le ?_
    rw [hatPsiMat_sampleEmbedding_eq, (hO n ω).2]
    exact (procrustesDist_le hO').trans hfrob'
  exact lem_goodCore_at M hn1 (hO n ω).1 hγ_c₁ (hε_lo n) (hminPts_hi n) hcont_ω U hU_cov
    hU_diam hIgood_bad hU_ω

/-- Asymptotically almost sure intra-cluster density connectivity for `goodIndices`
(`main.tex`, Lemma `lem: DenseConnected`). -/
theorem BlockEigenData.lem_denseConnected {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) (V_hat n ω))
    (O : ∀ n, Ω n → Matrix (Fin (M.spectralCount B)) (Fin (M.spectralCount B)) ℝ)
    (hO : ∀ n ω, O n ω ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ ∧
      frobeniusNorm (hatPsiMat (V_hat n ω) * O n ω - D.sampleEigenMat hB h0 n (S.Z n ω)) =
        procrustesDist (hatPsiMat (V_hat n ω)) (D.sampleEigenMat hB h0 n (S.Z n ω)))
    {c₁ C₂ γ δ_cont : ℝ} (hc₁_pos : 0 < c₁) (hγ_pos : 0 < γ) (hγ_c₁ : γ ≤ c₁ / 4)
    (h_cont : Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ_cont → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < (c₁ / 2) / √(n : ℝ)})
    {r : ℕ} (hr : 1 ≤ r) (U : Fin r → Set M.X) (hU_open : ∀ j, IsOpen (U j))
    (hU_ne : ∀ j, (U j).Nonempty) (hU_cov : (⋃ j, U j) = Set.univ)
    (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hC₂_lt : ∀ j s, C₂ < M.μ.real (U j) * M.q s)
    (ε_n minPts_n : ℕ → ℝ) (hε_lo : ∀ n : ℕ, c₁ / √(n : ℝ) ≤ ε_n n)
    (hminPts_hi : ∀ n : ℕ, minPts_n n ≤ C₂ * (n : ℝ)) (s : Fin k) :
    Aas S.prob fun n ↦ {ω : Ω n | ∀ w₁ ∈ goodIndices (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ,
      ∀ w₂ ∈ goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ,
      S.label n w₁ ω = s → S.label n w₂ ω = s →
      DensityConnected (V_hat n ω) (ε_n n) (minPts_n n) w₁ w₂} := by
  classical
  obtain ⟨η_bad, hη_pos, _, haas⟩ := aas_good_core_bounds D hB h0 hfront h_sparsity S
    one_pos hγ_pos h_cont hr U hU_open hU_ne hC₂_lt
  refine @Aas.mono _ _ S.prob S.instProb _ _ haas (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨hn1, ⟨hA, hcnt, hV_eig⟩, hcont_ω, _, hU_ω, hUU_ω⟩
  obtain ⟨O', hO', hfrob'⟩ := hV_eig (V_hat n ω) (hV_hat n ω hA hcnt)
  let I_good := goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ
  have hIgood_bad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * (n : ℝ) := by
    refine card_compl_goodIndices_le_of_frobeniusNorm_le hn1 (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) hγ_pos hη_pos.le ?_
    rw [hatPsiMat_sampleEmbedding_eq, (hO n ω).2]
    exact (procrustesDist_le hO').trans hfrob'
  have hcore := lem_goodCore_at M hn1 (hO n ω).1 hγ_c₁ (hε_lo n) (hminPts_hi n) hcont_ω U hU_cov
    hU_diam hIgood_bad hU_ω
  have hUU_ne : ∀ (j j' : Fin r) (t : Fin k), (U j ∩ U j').Nonempty →
      ∃ v ∈ I_good, S.X_rv n v ω ∈ U j ∩ U j' ∧ S.label n v ω = t := fun j j' t hne ↦ by
    let A := clusterRegionSet (fun v ↦ S.X_rv n v ω) (fun v ↦ S.label n v ω) (U j ∩ U j') t
    have hsub : A ⊆ (I_good ∩ A) ∪ (Finset.univ \ I_good) := fun v hv ↦ by
      by_cases hv' : v ∈ I_good <;> simp [hv, hv']
    have hcard : (A.card : ℝ) - ((Finset.univ \ I_good).card : ℝ) ≤ ((I_good ∩ A).card : ℝ) := by
      have h1 : (A.card : ℝ) ≤ ((I_good ∩ A).card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have hpos : 0 < ((I_good ∩ A).card : ℝ) :=
      lt_of_lt_of_le (hUU_ω j j' t hne) ((sub_le_sub_left hIgood_bad _).trans hcard)
    rcases Finset.card_pos.mp (Nat.cast_pos.mp (by exact_mod_cast hpos)) with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_good, hvA⟩
    exact ⟨v, hv_good, mem_clusterRegionSet.mp hvA⟩
  exact fun w₁ hw₁ w₂ hw₂ hs₁ hs₂ ↦ lem_denseConnected_at M hn1 (hO n ω).1 hc₁_pos hγ_c₁
    (hε_lo n) hcont_ω U hU_open hU_ne hU_cov hU_diam hcore hUU_ne hw₁ hs₁ hw₂ hs₂

/-- Asymptotically almost sure inter-cluster density separation for `goodIndices`
(`main.tex`, Lemma `lem: NotDense`). -/
theorem BlockEigenData.lem_notDense {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) (V_hat n ω))
    (O : ∀ n, Ω n → Matrix (Fin (M.spectralCount B)) (Fin (M.spectralCount B)) ℝ)
    (hO : ∀ n ω, O n ω ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ ∧
      frobeniusNorm (hatPsiMat (V_hat n ω) * O n ω - D.sampleEigenMat hB h0 n (S.Z n ω)) =
        procrustesDist (hatPsiMat (V_hat n ω)) (D.sampleEigenMat hB h0 n (S.Z n ω)))
    {ε₀ c₁ C₁ c₂ C₂ γ δ_cont : ℝ} (hc₁_pos : 0 < c₁)
    (hC₁_lt : C₁ < ε₀ / 3) (hc₂_pos : 0 < c₂)
    (hγ_pos : 0 < γ) (hγ_c₁ : γ ≤ c₁ / 4) (hγ_eps0 : γ ≤ ε₀ / 3) (hγ_gap : γ ≤ ε₀ / 3 - C₁)
    (h_cont : Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      dist (S.X_rv n v ω) (S.X_rv n w ω) < δ_cont → S.label n v ω = S.label n w ω →
        ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < (c₁ / 2) / √(n : ℝ)})
    (h_discont : Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w‖})
    {r : ℕ} (hr : 1 ≤ r) (U : Fin r → Set M.X) (hU_open : ∀ j, IsOpen (U j))
    (hU_ne : ∀ j, (U j).Nonempty) (hU_cov : (⋃ j, U j) = Set.univ)
    (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hC₂_lt : ∀ j s, C₂ < M.μ.real (U j) * M.q s)
    (ε_n minPts_n : ℕ → ℝ) (hε_lo : ∀ n : ℕ, c₁ / √(n : ℝ) ≤ ε_n n)
    (hε_hi : ∀ n : ℕ, ε_n n ≤ C₁ / √(n : ℝ))
    (hminPts_lo : ∀ n : ℕ, c₂ * (n : ℝ) ≤ minPts_n n)
    (hminPts_hi : ∀ n : ℕ, minPts_n n ≤ C₂ * (n : ℝ)) :
    Aas S.prob fun n ↦ {ω : Ω n | ∀ s t : Fin k, s ≠ t →
      ∀ w₁ ∈ goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ,
      ∀ w₂ ∈ goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ,
      S.label n w₁ ω = s → S.label n w₂ ω = t →
      ¬ DensityConnected (V_hat n ω) (ε_n n) (minPts_n n) w₁ w₂} := by
  obtain ⟨η_bad, hη_pos, hη_c₂, haas_core⟩ := aas_good_core_bounds D hB h0 hfront h_sparsity S
    hc₂_pos hγ_pos h_cont hr U hU_open hU_ne hC₂_lt
  have haas := @Aas.inter _ _ S.prob S.instProb _ _ haas_core h_discont
    (fun n ↦ D.measurableSet_discontinuity_event hB h0 S ε₀ n)
  refine @Aas.mono _ _ S.prob S.instProb _ _ haas (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨⟨hn1, ⟨hA, hcnt, hV_eig⟩, hcont_ω, _, hU_ω, _⟩, hdisc_ω⟩
  obtain ⟨O', hO', hfrob'⟩ := hV_eig (V_hat n ω) (hV_hat n ω hA hcnt)
  have hIgood_bad : ((Finset.univ \ goodIndices (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ).card : ℝ) ≤ η_bad * (n : ℝ) := by
    refine card_compl_goodIndices_le_of_frobeniusNorm_le hn1 (V_hat n ω)
      (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) hγ_pos hη_pos.le ?_
    rw [hatPsiMat_sampleEmbedding_eq, (hO n ω).2]
    exact (procrustesDist_le hO').trans hfrob'
  have hcore := lem_goodCore_at M hn1 (hO n ω).1 hγ_c₁ (hε_lo n) (hminPts_hi n) hcont_ω U hU_cov
    hU_diam hIgood_bad hU_ω
  exact fun s t hst w₁ hw₁ w₂ hw₂ hs₁ hs₂ ↦ lem_notDense_at hn1 (hO n ω).1 hc₁_pos hC₁_lt
    (hε_lo n) (hε_hi n) (hminPts_lo n) hγ_eps0 hγ_gap hη_c₂ hIgood_bad hdisc_ω hst hw₁ hs₁ hw₂
    hs₂ (hcore w₁ hw₁) (hcore w₂ hw₂)

/-- Full admissible-range DBSPEC consistency engine for any `BlockEigenData` with inter-cluster
separation. -/
theorem BlockEigenData.algGuarantee_admissibleRange {d k : ℕ} {M : MultiClusterModel d k}
    (D : BlockEigenData M) {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (h_discont : ∃ ε₀ : ℝ, 0 < ε₀ ∧ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w‖}) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c₁ ∈ Set.Ioo (0 : ℝ) C₁,
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ c₂ ∈ Set.Ioo (0 : ℝ) C₂,
        ∀ (ε_n minPts_n : ℕ → ℝ),
          (∀ n : ℕ, ε_n n ∈ Set.Icc (c₁ / √(n : ℝ)) (C₁ / √(n : ℝ))) →
          (∀ n : ℕ, minPts_n n ∈ Set.Icc (c₂ * (n : ℝ)) (C₂ * (n : ℝ))) →
          ∀ δ : ℝ, 0 < δ →
            Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
              (∃ P : DBSCANPartition (Fin n),
                IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
                  (ε_n n) (minPts_n n) P) ∧
              ∀ P : DBSCANPartition (Fin n),
                IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
                  (ε_n n) (minPts_n n) P →
                ∃ C : Fin k → Finset (Fin n),
                  Function.Injective C ∧
                  (∀ i, C i ∈ P.clusters) ∧
                  (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
                  (∀ i, |((C i).card : ℝ) - M.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
                  (∀ i, (((C i).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                    δ * (n : ℝ))} := by
  classical
  have : M.μ.IsOpenPosMeasure := M.hμ_openPos
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  obtain ⟨ε₀, hε₀_pos, h_discont_aas⟩ := h_discont
  let C₁ : ℝ := ε₀ / 4
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_lt : C₁ < ε₀ / 3 := by dsimp only [C₁]; linarith
  refine ⟨C₁, hC₁_pos, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨δ_cont, hδ_cont, h_cont_aas⟩ := D.lem_continuity hB h0 S (c₁ / 2) (half_pos hc₁.1)
  obtain ⟨r, U, hr, hU_open, hU_ne, hU_cov, hU_diam⟩ :=
    M.toLatentSpaceModel.exists_open_cover_diam_lt hδ_cont
  have h_nonempty_rk : (Finset.univ : Finset (Fin r × Fin k)).Nonempty :=
    ⟨(⟨0, hr⟩, ⟨0, lt_of_lt_of_le (by norm_num) M.hk⟩), Finset.mem_univ _⟩
  let m_U : ℝ := (Finset.univ : Finset (Fin r × Fin k)).inf' h_nonempty_rk
    fun p ↦ M.μ.real (U p.1) * M.q p.2
  have hm_U_pos : 0 < m_U := (Finset.lt_inf'_iff h_nonempty_rk).mpr fun p _ ↦ by
    have hμ_pos : 0 < M.μ.real (U p.1) :=
      ENNReal.toReal_pos ((hU_open p.1).measure_pos M.μ (hU_ne p.1)).ne' (measure_ne_top M.μ _)
    exact mul_pos hμ_pos (M.hq_pos p.2)
  let C₂ : ℝ := m_U / 2
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₂_lt : ∀ j s, C₂ < M.μ.real (U j) * M.q s := fun j s ↦ by
    have hle : m_U ≤ M.μ.real (U j) * M.q s :=
      Finset.inf'_le (fun p : Fin r × Fin k ↦ M.μ.real (U p.1) * M.q p.2) (Finset.mem_univ (j, s))
    dsimp only [C₂]; linarith
  refine ⟨C₂, hC₂_pos, fun c₂ hc₂ ε_n minPts_n hε_mem hminPts_mem δ hδ ↦ ?_⟩
  let γ : ℝ := min (c₁ / 4) (min (ε₀ / 3) (ε₀ / 3 - C₁))
  have hγ_pos : 0 < γ := by
    refine lt_min (by linarith [hc₁.1]) (lt_min (by positivity) ?_)
    linarith
  have hγ_c₁ : γ ≤ c₁ / 4 := min_le_left _ _
  have hγ_eps0 : γ ≤ ε₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_gap : γ ≤ ε₀ / 3 - C₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η_bad, hη_bad_pos, hη_cap, haas_core⟩ :=
    aas_good_core_bounds D hB h0 hfront h_sparsity S (lt_min hc₂.1 (half_pos hδ))
      hγ_pos h_cont_aas hr U hU_open hU_ne hC₂_lt
  have hη_bad_c₂ : η_bad < c₂ := lt_of_lt_of_le hη_cap (min_le_left _ _)
  have hη_bad_δ : 2 * η_bad ≤ δ := by linarith [lt_of_lt_of_le hη_cap (min_le_right _ _)]
  have haas := @Aas.inter _ _ S.prob S.instProb _ _ haas_core h_discont_aas
    (fun n ↦ D.measurableSet_discontinuity_event hB h0 S ε₀ n)
  refine @Aas.mono _ _ S.prob S.instProb _ _ haas (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨⟨hn1, ⟨hA, hcnt, hV_eig⟩, hcont_ω, hlab_ω, hU_ω, hUU_ω⟩, hdisc_ω⟩
  have hε_nn : 0 ≤ ε_n n := le_trans (div_nonneg hc₁.1.le (Real.sqrt_nonneg _)) (hε_mem n).1
  refine ⟨hA, exists_isDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
    (ε_n n) (minPts_n n) hε_nn, fun P hP ↦ ?_⟩
  rcases isDBSPECOutput_iff.mp hP with ⟨m', V_hat, hV, hDB⟩
  have hm' : m' = M.spectralCount B := by
    rw [hV.card_eq, ← eigCountIn_of_isSymm hA (scaleSet ((n : ℝ) * ρ n) B), hcnt]
  subst hm'
  obtain ⟨O, hO, hfrob⟩ := hV_eig V_hat hV
  have hIgood_bad : ((Finset.univ \ goodIndices V_hat
      (D.sampleEmbedding hB h0 n (S.Z n ω)) O γ).card : ℝ) ≤ η_bad * (n : ℝ) := by
    refine card_compl_goodIndices_le_of_frobeniusNorm_le hn1 V_hat
      (D.sampleEmbedding hB h0 n (S.Z n ω)) O hγ_pos hη_bad_pos.le ?_
    rwa [hatPsiMat_sampleEmbedding_eq]
  exact algGuarantee_at M hn1 hO hc₁.1 hC₁_lt (hε_mem n).1 (hε_mem n).2 hC₂_pos
    (hminPts_mem n).1 (hminPts_mem n).2 hγ_c₁ hγ_eps0 hγ_gap hη_bad_c₂ hη_bad_δ
    hIgood_bad hcont_ω hdisc_ω U hr hU_open hU_ne hU_cov hU_diam hlab_ω hU_ω hUU_ω hDB

end AsymptoticEngine

end Papers.arxiv_2608_11321
