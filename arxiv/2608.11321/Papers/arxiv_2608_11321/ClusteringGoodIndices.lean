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

public import Papers.arxiv_2608_11321.ClusteringLemmas
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sample Region WLLN, Orthogonal Row Rotation, and Good-Index Lemma

Weak law of large numbers for empirical latent-space region counts (`clusterRegionSet`),
orthogonal Procrustes row rotation `orthoRowMap`, good-index finset `goodIndices`, and the
`a.a.s.` good-index concentration lemma `BlockEigenData.lem_allgood` for Avrachenkov,
Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent geometry*
(`arXiv:2608.11321v1`), Section 5.2 (`eq: Def_Igood`, `lem: allgood`):

* `tendstoInProb_card_clusterRegionSet_div_n`, `aas_card_clusterRegionSet_ge`,
  `aas_card_filter_label_abs_le`: Chebyshev WLLN for empirical frequencies in `W × {s}` and `{s}`.
* `orthoRowMap`, `goodIndices`: row-wise orthogonal alignment and good-index finset `I_good`.
* `BlockEigenData.lem_allgood`: `# I_good / n → 1` in probability (`lem: allgood`).

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Sample Indicator-Count WLLN -/

section IndicatorWLLN

lemma MultiClusterModel.latentClusterMeasure_real_prod_singleton {d k : ℕ}
    (M : MultiClusterModel d k) (W : Set M.X) (s : Fin k) :
    M.latentClusterMeasure.real (W ×ˢ ({s} : Set (Fin k))) = M.μ.real W * M.q s := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [M.latentClusterMeasure_def, measureReal_def, Measure.prod_prod,
    M.clusterMeasure_singleton s, ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.q_nonneg s)]
  rfl

/-- Finset of vertices in `Fin n` with latent position in `W` and cluster label `s`. -/
noncomputable def clusterRegionSet {X : Type*} {n k : ℕ} (X_v : Fin n → X) (σ : Fin n → Fin k)
    (W : Set X) (s : Fin k) : Finset (Fin n) :=
  have := Classical.decPred fun v : Fin n ↦ X_v v ∈ W ∧ σ v = s
  Finset.univ.filter fun v : Fin n ↦ X_v v ∈ W ∧ σ v = s

lemma clusterRegionSet_def {X : Type*} {n k : ℕ} (X_v : Fin n → X) (σ : Fin n → Fin k)
    (W : Set X) (s : Fin k) :
    clusterRegionSet X_v σ W s =
      (have := Classical.decPred fun v : Fin n ↦ X_v v ∈ W ∧ σ v = s
      Finset.univ.filter fun v : Fin n ↦ X_v v ∈ W ∧ σ v = s) := by rfl

@[simp]
lemma mem_clusterRegionSet {X : Type*} {n k : ℕ} {X_v : Fin n → X} {σ : Fin n → Fin k}
    {W : Set X} {s : Fin k} {v : Fin n} :
    v ∈ clusterRegionSet X_v σ W s ↔ X_v v ∈ W ∧ σ v = s := by
  classical simp [clusterRegionSet]

/-- Weak law of large numbers for empirical proportions of vertices falling in `W × {s}`. -/
lemma tendstoInProb_card_clusterRegionSet_div_n {d k : ℕ} {M : MultiClusterModel d k}
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω) {W : Set M.X}
    (hW : MeasurableSet W) (s : Fin k) :
    TendstoInProb S.prob
      (fun n ω ↦ ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) W s).card : ℝ) / (n : ℝ))
      (M.μ.real W * M.q s) := by
  classical
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  have : IsProbabilityMeasure M.latentClusterMeasure :=
    M.isProbabilityMeasure_latentClusterMeasure
  let g : M.X × Fin k → ℝ := (W ×ˢ ({s} : Set (Fin k))).indicator (fun _ ↦ 1)
  have hWS_meas : MeasurableSet (W ×ˢ ({s} : Set (Fin k))) := hW.prod (measurableSet_singleton s)
  have hg_meas : Measurable g := measurable_const.indicator hWS_meas
  have hg_bd : ∀ z : M.X × Fin k, g z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    by_cases hz : z ∈ W ×ˢ ({s} : Set (Fin k)) <;> simp [g, hz]
  have hg_memLp : MemLp g 2 M.latentClusterMeasure :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd z).1]; exact (hg_bd z).2)
  have hvar_g : Var[g; M.latentClusterMeasure] ≤ 1 := by
    have hpop := ProbabilityTheory.variance_le_sq_of_bounded (μ := M.latentClusterMeasure)
      (Filter.Eventually.of_forall hg_bd) hg_meas.aemeasurable
    linarith
  have hint_g : ∫ z : M.X × Fin k, g z ∂M.latentClusterMeasure = M.μ.real W * M.q s := by
    change ∫ z, (W ×ˢ ({s} : Set (Fin k))).indicator 1 z ∂M.latentClusterMeasure = _
    rw [integral_indicator_one hWS_meas, M.latentClusterMeasure_real_prod_singleton W s]
  rw [tendstoInProb_iff]
  intro ε hε
  have hbound_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * ε ^ 2)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 / ε ^ 2) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hdiv.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : IsProbabilityMeasure (S.prob n) := S.instProb n
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let Y : (Fin n → M.X × Fin k) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, g (z v)
  have hY_meas : Measurable Y :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun v _ ↦
      hg_meas.comp (measurable_pi_apply v))
  have hY_memLp : MemLp Y 2 (latentClusterPiMeasure M n) := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ v : Fin n, g (z v)|
        ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, |g (z v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ by
            rw [abs_of_nonneg (hg_bd (z v)).1]; exact (hg_bd (z v)).2)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 := by simp [hn_pos.ne']
  have hint_eval : ∀ v : Fin n,
      ∫ z : Fin n → M.X × Fin k, g (z v) ∂(latentClusterPiMeasure M n) =
        M.μ.real W * M.q s := fun v ↦ by
    have hmp : MeasurePreserving (Function.eval v) (latentClusterPiMeasure M n)
        M.latentClusterMeasure := by
      rw [latentClusterPiMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ M.latentClusterMeasure) v
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable)
    rw [hmp.map_eq, hint_g] at hmap; exact hmap.symm
  have hint_Y : (latentClusterPiMeasure M n)[Y] = M.μ.real W * M.q s := by
    have hint_gv : ∀ v : Fin n, Integrable (fun z : Fin n → M.X × Fin k ↦ g (z v))
        (latentClusterPiMeasure M n) := fun v ↦
      Integrable.of_bound ((hg_meas.comp (measurable_pi_apply v)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd (z v)).1]; exact (hg_bd (z v)).2)
    change ∫ z, (n : ℝ)⁻¹ * ∑ v : Fin n, g (z v) ∂(latentClusterPiMeasure M n) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun v _ ↦ hint_gv v]
    simp_rw [hint_eval]; simp [hn_pos.ne']
  have hvar_Y : Var[Y; latentClusterPiMeasure M n] ≤ 1 / (n : ℝ) := by
    let Sfn : (Fin n → M.X × Fin k) → ℝ := ∑ v : Fin n, fun z ↦ g (z v)
    have hY_eq : Y = fun z ↦ (n : ℝ)⁻¹ * Sfn z := by ext z; simp [Y, Sfn, Finset.sum_apply]
    have hvar_sum : Var[Sfn; latentClusterPiMeasure M n] =
        ∑ _ : Fin n, Var[g; M.latentClusterMeasure] := by
      rw [latentClusterPiMeasure_def]
      exact ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n ↦ M.latentClusterMeasure)
        (X := fun _ ↦ g) (fun _ ↦ hg_memLp)
    calc Var[Y; latentClusterPiMeasure M n]
        = ((n : ℝ)⁻¹) ^ 2 * Var[Sfn; latentClusterPiMeasure M n] := by
          rw [hY_eq, ProbabilityTheory.variance_const_mul]
      _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[g; M.latentClusterMeasure]) := by
          rw [hvar_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * 1) := by gcongr
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_memLp hε
  rw [hint_Y] at hcheb
  have hev_meas : MeasurableSet {z : Fin n → M.X × Fin k | ε ≤ |Y z - M.μ.real W * M.q s|} :=
    (continuous_abs.measurable.comp (hY_meas.sub measurable_const)) measurableSet_Ici
  have hmeas_eq : (S.prob n).real {ω : Ω n | ε ≤ |Y (S.Z n ω) - M.μ.real W * M.q s|} =
      (latentClusterPiMeasure M n).real {z | ε ≤ |Y z - M.μ.real W * M.q s|} := by
    change ((S.prob n) {ω : Ω n | ε ≤ |Y (S.Z n ω) - M.μ.real W * M.q s|}).toReal =
      ((latentClusterPiMeasure M n) {z | ε ≤ |Y z - M.μ.real W * M.q s|}).toReal
    rw [← S.map_Z_eq n, Measure.map_apply (S.measurable_Z n) hev_meas]
    rfl
  have hcard_eq : ∀ ω : Ω n,
      ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) W s).card : ℝ) / (n : ℝ) = Y (S.Z n ω) := fun ω ↦ by
    rw [clusterRegionSet_def, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsum : (∑ v : Fin n,
          @ite ℝ (S.X_rv n v ω ∈ W ∧ S.label n v ω = s) _ 1 0) =
        ∑ v : Fin n, g (S.Z n ω v) :=
      Finset.sum_congr rfl fun v _ ↦ by
        by_cases hv : S.X_rv n v ω ∈ W ∧ S.label n v ω = s <;> simp [g, hv]
    rw [hsum, div_eq_inv_mul]
  calc (S.prob n).real {ω | ε ≤ |((clusterRegionSet (fun v ↦ S.X_rv n v ω)
          (fun v ↦ S.label n v ω) W s).card : ℝ) / (n : ℝ) - M.μ.real W * M.q s|}
      = (S.prob n).real {ω | ε ≤ |Y (S.Z n ω) - M.μ.real W * M.q s|} := by
        simp_rw [hcard_eq]
    _ = (latentClusterPiMeasure M n).real {z | ε ≤ |Y z - M.μ.real W * M.q s|} := hmeas_eq
    _ ≤ Var[Y; latentClusterPiMeasure M n] / ε ^ 2 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
    _ ≤ (1 / (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hvar_Y (sq_nonneg ε)
    _ = 1 / ((n : ℝ) * ε ^ 2) := by ring

lemma measurable_card_clusterRegionSet {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) {W : Set M.X} (hW : MeasurableSet W) (s : Fin k)
    (n : ℕ) :
    Measurable fun ω : Ω n ↦
      ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) W s).card : ℝ) := by
  classical
  have hsum : (fun ω : Ω n ↦ ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) W s).card : ℝ)) =
      fun ω ↦ ∑ v : Fin n, (W ×ˢ ({s} : Set (Fin k))).indicator (fun _ ↦ (1 : ℝ))
        (S.X_rv n v ω, S.label n v ω) := by
    ext ω
    rw [clusterRegionSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : S.X_rv n v ω ∈ W ∧ S.label n v ω = s <;> simp [hv]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun v _ ↦ ?_
  exact (measurable_const.indicator (hW.prod (measurableSet_singleton s))).comp
    ((S.h_meas_X n v).prodMk (S.h_meas_label n v))

lemma aas_card_clusterRegionSet_ge {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) {W : Set M.X} (hW : MeasurableSet W) (s : Fin k)
    {η : ℝ} (hη : 0 < η) :
    Aas S.prob fun n ↦ {ω : Ω n | (M.μ.real W * M.q s - η) * (n : ℝ) ≤
      ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) W s).card : ℝ)} := by
  have := S.instProb
  have hwlln := tendstoInProb_iff.mp (tendstoInProb_card_clusterRegionSet_div_n S hW s) η hη
  refine Aas.of_compl_tendsto_zero
    (fun n ↦ (measurable_card_clusterRegionSet S hW s n) measurableSet_Ici) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := S.instProb n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  have hlt : ((clusterRegionSet (fun v ↦ S.X_rv n v ω)
      (fun v ↦ S.label n v ω) W s).card : ℝ) / (n : ℝ) < M.μ.real W * M.q s - η :=
    (div_lt_iff₀ hn_pos).mpr hω
  linarith [neg_le_abs (((clusterRegionSet (fun v ↦ S.X_rv n v ω)
    (fun v ↦ S.label n v ω) W s).card : ℝ) / (n : ℝ) - M.μ.real W * M.q s)]

lemma aas_card_filter_label_abs_le {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) (s : Fin k) {η : ℝ} (hη : 0 < η) :
    Aas S.prob fun n ↦ {ω : Ω n | |((Finset.univ.filter fun v : Fin n ↦
      S.label n v ω = s).card : ℝ) - M.q s * (n : ℝ)| ≤ η * (n : ℝ)} := by
  have := S.instProb
  have hwlln := tendstoInProb_iff.mp
    (tendstoInProb_card_clusterRegionSet_div_n S MeasurableSet.univ s) η hη
  have hfilt : ∀ (n : ℕ) (ω : Ω n),
      (Finset.univ.filter fun v : Fin n ↦ S.label n v ω = s) =
      clusterRegionSet (fun v ↦ S.X_rv n v ω) (fun v ↦ S.label n v ω) Set.univ s :=
    fun n ω ↦ by ext v; simp
  refine Aas.of_compl_tendsto_zero (fun n ↦ ?_) ?_
  · simp_rw [hfilt n]
    exact (continuous_abs.measurable.comp
      ((measurable_card_clusterRegionSet S MeasurableSet.univ s n).sub measurable_const))
      measurableSet_Iic
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := S.instProb n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have : IsProbabilityMeasure M.μ := M.hμ_prob
    have hμ1 : M.μ.real (Set.univ : Set M.X) = 1 := probReal_univ
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    rw [hfilt n ω] at hω
    rw [hμ1, one_mul]
    have hlt : η < |((clusterRegionSet (fun v ↦ S.X_rv n v ω)
        (fun v ↦ S.label n v ω) Set.univ s).card : ℝ) / (n : ℝ) - M.q s| := by
      have h1 : |((clusterRegionSet (fun v ↦ S.X_rv n v ω)
          (fun v ↦ S.label n v ω) Set.univ s).card : ℝ) / (n : ℝ) - M.q s| * (n : ℝ) =
          |((clusterRegionSet (fun v ↦ S.X_rv n v ω)
          (fun v ↦ S.label n v ω) Set.univ s).card : ℝ) - M.q s * (n : ℝ)| := by
        conv_lhs => rhs; rw [← abs_of_pos hn_pos]
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
      rw [← h1] at hω; exact lt_of_mul_lt_mul_right hω hn_pos.le
    exact hlt.le

end IndicatorWLLN

/-! ### 2. Orthogonal Row Rotation, Good Indices, and `lem_allgood` -/

section GoodIndices

/-- Right-multiplication of a row embedding `x : ℝ^m` by an `m × m` matrix `O` (`x ↦ Oᵀ x`). -/
def orthoRowMap {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ∑ a : Fin m, x a * O a i

lemma orthoRowMap_def {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    orthoRowMap O x = WithLp.toLp 2 fun i : Fin m ↦ ∑ a : Fin m, x a * O a i := by rfl

@[simp]
lemma orthoRowMap_apply {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    orthoRowMap O x i = ∑ a : Fin m, x a * O a i := by rfl

lemma orthoRowMap_sub {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    orthoRowMap O (x - y) = orthoRowMap O x - orthoRowMap O y := by
  ext i
  simp only [orthoRowMap_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma norm_orthoRowMap {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖orthoRowMap O x‖ = ‖x‖ := by
  have hOO : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hO
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, orthoRowMap_apply]
  calc ∑ i : Fin m, (∑ a : Fin m, x a * O a i) ^ 2
      = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m, x a * x b * (O a i * O b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : Fin m, ∑ b : Fin m, x a * x b * (O * Oᵀ) a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply]
    _ = ∑ a : Fin m, ∑ b : Fin m, x a * x b * (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
        simp_rw [hOO]
    _ = ∑ a : Fin m, x a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [sq]
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim

lemma norm_orthoRowMap_sub {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖orthoRowMap O x - orthoRowMap O y‖ = ‖x - y‖ := by
  rw [← orthoRowMap_sub, norm_orthoRowMap hO]

lemma frobeniusNormSq_hatPsiMat_mul_sub {n m : ℕ}
    (V_hat V : Fin n → EuclideanSpace ℝ (Fin m)) (O : Matrix (Fin m) (Fin m) ℝ) :
    frobeniusNormSq (hatPsiMat V_hat * O - hatPsiMat V) =
      ∑ w : Fin n, ‖orthoRowMap O (V_hat w) - V w‖ ^ 2 := by
  rw [frobeniusNormSq_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Matrix.sub_apply, Matrix.mul_apply, hatPsiMat_apply]
  simp only [PiLp.sub_apply, orthoRowMap_apply, hatPsiMat_apply]

/-- Good index set `I_good = {w | ‖Oᵀ V̂_w - V_w‖ < γ / √n}` (`main.tex`, eq. `eq: Def_Igood`). -/
noncomputable def goodIndices {n m : ℕ} (V_hat V : Fin n → EuclideanSpace ℝ (Fin m))
    (O : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) : Finset (Fin n) :=
  have := Classical.decPred fun w : Fin n ↦ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ)
  Finset.univ.filter fun w ↦ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ)

lemma goodIndices_def {n m : ℕ} (V_hat V : Fin n → EuclideanSpace ℝ (Fin m))
    (O : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    goodIndices V_hat V O γ =
      (have := Classical.decPred fun w : Fin n ↦ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ)
      Finset.univ.filter fun w ↦ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ)) := by rfl

@[simp]
lemma mem_goodIndices {n m : ℕ} {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)}
    {O : Matrix (Fin m) (Fin m) ℝ} {γ : ℝ} {w : Fin n} :
    w ∈ goodIndices V_hat V O γ ↔ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ) := by
  classical simp [goodIndices]

lemma card_compl_goodIndices_mul_le {n m : ℕ} (hn : 1 ≤ n)
    (V_hat V : Fin n → EuclideanSpace ℝ (Fin m)) (O : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) * (γ ^ 2 / (n : ℝ)) ≤
      frobeniusNorm (hatPsiMat V_hat * O - hatPsiMat V) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [frobeniusNorm_sq, frobeniusNormSq_hatPsiMat_mul_sub]
  calc ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) * (γ ^ 2 / (n : ℝ))
      = ∑ _ ∈ Finset.univ \ goodIndices V_hat V O γ, (γ / √(n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hn_pos.le]
    _ ≤ ∑ w ∈ Finset.univ \ goodIndices V_hat V O γ, ‖orthoRowMap O (V_hat w) - V w‖ ^ 2 := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hnot : ¬ ‖orthoRowMap O (V_hat w) - V w‖ < γ / √(n : ℝ) := by
          simpa [Finset.mem_sdiff] using hw
        exact pow_le_pow_left₀ (by positivity) (not_lt.mp hnot) 2
    _ ≤ ∑ w : Fin n, ‖orthoRowMap O (V_hat w) - V w‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

lemma card_compl_goodIndices_le_of_frobeniusNorm_le {n m : ℕ} (hn : 1 ≤ n)
    (V_hat V : Fin n → EuclideanSpace ℝ (Fin m)) (O : Matrix (Fin m) (Fin m) ℝ)
    {γ η_bad : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η_bad)
    (hfrob : frobeniusNorm (hatPsiMat V_hat * O - hatPsiMat V) ≤ γ * √η_bad) :
    ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) ≤ η_bad * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := card_compl_goodIndices_mul_le hn V_hat V O hγ.le
  have h2 : frobeniusNorm (hatPsiMat V_hat * O - hatPsiMat V) ^ 2 ≤ γ ^ 2 * η_bad := by
    have hsq := pow_le_pow_left₀ (frobeniusNorm_nonneg _) hfrob 2
    rwa [mul_pow, Real.sq_sqrt hη] at hsq
  have h3 : ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) * (γ ^ 2 / (n : ℝ)) ≤
      γ ^ 2 * η_bad := h1.trans h2
  have hpos : 0 < γ ^ 2 / (n : ℝ) := div_pos (sq_pos_of_pos hγ) hn_pos
  calc ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ)
      ≤ (γ ^ 2 * η_bad) / (γ ^ 2 / (n : ℝ)) := (le_div_iff₀ hpos).mpr h3
    _ = η_bad * (n : ℝ) := by field_simp [hγ.ne', hn_pos.ne']

/-- Almost all indices are good (`main.tex`, Lemma `lem: allgood`). -/
theorem BlockEigenData.lem_allgood {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)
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
    {γ : ℝ} (hγ : 0 < γ) :
    TendstoInProb S.prob
      (fun n ω ↦ ((goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω))
        (O n ω) γ).card : ℝ) / (n : ℝ)) 1 := by
  have hproc := tendstoInProb_iff.mp
    (D.eigenvectorsMatch_tendstoInProb hB h0 hfront h_sparsity S V_hat hV_hat)
  rw [tendstoInProb_iff]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hproc (γ * √ε) (by positivity))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := S.instProb n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (procrustesDist_nonneg _ _)] at hω ⊢
  let I_good := goodIndices (V_hat n ω) (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) γ
  have hle_n : (I_good.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ I_good).trans_eq (Fintype.card_fin n)
  have habs_eq : |(I_good.card : ℝ) / (n : ℝ) - 1| =
      ((Finset.univ \ I_good).card : ℝ) / (n : ℝ) := by
    have hsum : I_good.card + (Finset.univ \ I_good).card = n := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) I_good
      rw [Finset.univ_inter, Finset.card_fin] at h
      omega
    have hcard_compl : (I_good.card : ℝ) + ((Finset.univ \ I_good).card : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum
    have hle1 : (I_good.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hle_n
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    field_simp [hn_pos.ne']
    linarith
  have hbad_ge : ε * (n : ℝ) ≤ ((Finset.univ \ I_good).card : ℝ) := by
    rw [habs_eq, le_div_iff₀ hn_pos] at hω
    exact hω
  have hfrob_bd := card_compl_goodIndices_mul_le hn (V_hat n ω)
    (D.sampleEmbedding hB h0 n (S.Z n ω)) (O n ω) hγ.le
  rw [hatPsiMat_sampleEmbedding_eq, (hO n ω).2] at hfrob_bd
  have hsq : (γ * √ε) ^ 2 ≤
      procrustesDist (hatPsiMat (V_hat n ω)) (D.sampleEigenMat hB h0 n (S.Z n ω)) ^ 2 := by
    calc (γ * √ε) ^ 2 = ε * (n : ℝ) * (γ ^ 2 / (n : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt hε.le]; field_simp [hn_pos.ne']
      _ ≤ ((Finset.univ \ I_good).card : ℝ) * (γ ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbad_ge (by positivity)
      _ ≤ _ := hfrob_bd
  exact (sq_le_sq₀ (by positivity) (procrustesDist_nonneg _ _)).mp hsq

end GoodIndices

end Papers.arxiv_2608_11321
