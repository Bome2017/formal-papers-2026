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

public import Papers.arxiv_2608_11321.CounterexampleDensity
public import Papers.arxiv_2608_11321.CounterexampleProfile

/-!
# Recovery Event, Pigeonhole Lemmas, and Middle-Band Density Chaining

Event-level, pigeonhole, and middle-band DBSCAN chaining infrastructure for the Appendix A
proportional-rows counterexample (`arXiv:2608.11321v1`, `main.tex:1225-1240`), proved under
standard Lean axioms:

* `IsApproxBlockRecovery`: the `(δ, c₁, c₂)`-DBSPEC recovery event of `thm: AlgGuarantee2`.
* `not_aas_of_eventually_disjoint_meas` and `exists_measurable_goodEvent_with_two_sets`:
  disproof bridge bypassing measurability of `IsApproxBlockRecovery` and intersecting the good
  event with two empirical label-band hitting events.
* `isSpectralEmbedding_one_of_isDBSPECOutput`, `exists_core_mem_epsNeighborhood_of_mem_cluster`,
  `exists_good_mem_cluster_of_emp_gt`, `exists_good_mem_clusters_union_of_emp_gt`,
  `exists_cluster_good_in_band`, `eq_of_mid_band_core`, and `extract_witness_from_recovery`:
  dimension reduction to 1D, cluster-label pigeonhole, and multi-bin density chaining.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2608_11321

/-! ### 1. Recovery Event and Asymptotic Disproof Bridge -/

/-- The `(δ, c₁, c₂)`-DBSPEC approximate block recovery event of `thm: AlgGuarantee2`. -/
def IsApproxBlockRecovery {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) (B : Set ℝ) (c₁ c₂ δ : ℝ) (n : ℕ) (ω : Ω n) :
    Prop :=
  ∃ hA : (S.A n ω).IsSymm,
    (∃ P : DBSCANPartition (Fin n),
      IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
        (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P) ∧
    ∀ P : DBSCANPartition (Fin n),
      IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
        (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
      ∃ C : Fin k → Finset (Fin n),
        Function.Injective C ∧
        (∀ i, C i ∈ P.clusters) ∧
        (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
        (∀ i, |((C i).card : ℝ) - M.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
        ∃ π : Equiv.Perm (Fin k),
          ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤ δ * (n : ℝ)

lemma isApproxBlockRecovery_def {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) (B : Set ℝ) (c₁ c₂ δ : ℝ) (n : ℕ) (ω : Ω n) :
    IsApproxBlockRecovery S B c₁ c₂ δ n ω =
      (∃ hA : (S.A n ω).IsSymm,
        (∃ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P) ∧
        ∀ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
          ∃ C : Fin k → Finset (Fin n),
            Function.Injective C ∧
            (∀ i, C i ∈ P.clusters) ∧
            (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
            (∀ i, |((C i).card : ℝ) - M.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
            ∃ π : Equiv.Perm (Fin k),
              ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                δ * (n : ℝ)) := by rfl

@[simp]
lemma isApproxBlockRecovery_iff {d k : ℕ} {M : MultiClusterModel d k} {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) (B : Set ℝ) (c₁ c₂ δ : ℝ) (n : ℕ) (ω : Ω n) :
    IsApproxBlockRecovery S B c₁ c₂ δ n ω ↔
      ∃ hA : (S.A n ω).IsSymm,
        (∃ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P) ∧
        ∀ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
          ∃ C : Fin k → Finset (Fin n),
            Function.Injective C ∧
            (∀ i, C i ∈ P.clusters) ∧
            (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
            (∀ i, |((C i).card : ℝ) - M.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
            ∃ π : Equiv.Perm (Fin k),
              ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                δ * (n : ℝ) := by rfl

lemma not_aas_of_eventually_disjoint_meas {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    (hP : ∀ n, IsProbabilityMeasure (P n)) {E H : ∀ n, Set (Ω n)}
    (hHm : ∀ n, MeasurableSet (H n)) (hHp : ∀ᶠ n in atTop, 1 / 2 ≤ (P n).real (H n))
    (hDisj : ∀ᶠ n in atTop, ∀ ω ∈ H n, ω ∉ E n) : ¬ Aas P E := by
  intro hAas
  rw [aas_iff] at hAas
  have hle : ∀ᶠ n in atTop, (P n).real (E n) ≤ 1 / 2 := by
    filter_upwards [hHp, hDisj] with n hpn hdn
    have : IsProbabilityMeasure (P n) := hP n
    have hsub : E n ⊆ (H n)ᶜ := fun ω hωE hωH ↦ hdn ω hωH hωE
    have hmon : (P n).real (E n) ≤ (P n).real (H n)ᶜ := measureReal_mono hsub
    rw [probReal_compl_eq_one_sub (hHm n)] at hmon
    linarith
  have h1 : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto hAas hle
  norm_num at h1

private lemma measurableSet_empiricalCount_ge {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {E : Set (propRowsCounterModel.X × Fin 2)} (hEm : MeasurableSet E) (c : ℝ) (n : ℕ) :
    MeasurableSet {ω : Ω n | c ≤ (empiricalCount (S.Z n ω) E : ℝ) / n} := by
  have hsum : (fun ω : Ω n ↦ (empiricalCount (S.Z n ω) E : ℝ) / n) =
      fun ω ↦ (∑ v : Fin n, E.indicator (fun _ ↦ (1 : ℝ)) (S.Z n ω v)) / n := by
    ext ω; rw [empiricalCount_eq_sum_indicator]
  have hm : Measurable fun ω : Ω n ↦ (empiricalCount (S.Z n ω) E : ℝ) / n := by
    rw [hsum]
    exact (Finset.measurable_sum Finset.univ fun v _ ↦
      (measurable_const.indicator hEm).comp
        ((measurable_pi_apply v).comp (S.measurable_Z n))).div_const (n : ℝ)
  exact measurableSet_Ici.preimage hm

lemma exists_measurable_goodEvent_with_two_sets {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (hN : 1 ≤ N) {η_coord η_grid η_bad : ℝ}
    (hηc : 0 < η_coord) (hηg : 0 < η_grid) (hηb : 0 < η_bad)
    {E₀ E₁ : Set (propRowsCounterModel.X × Fin 2)}
    (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁) {η_hit : ℝ} (hηh : 0 < η_hit) :
    ∃ H : ∀ n : ℕ, Set (Ω n),
      (∀ n : ℕ, MeasurableSet (H n)) ∧
      (∀ᶠ n : ℕ in atTop, 1 / 2 ≤ (S.prob n).real (H n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ ω ∈ H n,
        IsGoodCounterSample S N η_coord η_grid η_bad n ω ∧
        propRowsCounterModel.latentClusterMeasure.real E₀ - η_hit ≤
          (empiricalCount (S.Z n ω) E₀ : ℝ) / n ∧
        propRowsCounterModel.latentClusterMeasure.real E₁ - η_hit ≤
          (empiricalCount (S.Z n ω) E₁ : ℝ) / n) := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  obtain ⟨G, hGm, hGp, hGe⟩ := exists_measurable_goodEvent_counterexample h_sparsity S N hN
    hηc hηg hηb (by norm_num : (0 : ℝ) < 1 / 4)
  let F₀ : ∀ n, Set (Ω n) := fun n ↦
    {ω | propRowsCounterModel.latentClusterMeasure.real E₀ - η_hit ≤
      (empiricalCount (S.Z n ω) E₀ : ℝ) / n}
  let F₁ : ∀ n, Set (Ω n) := fun n ↦
    {ω | propRowsCounterModel.latentClusterMeasure.real E₁ - η_hit ≤
      (empiricalCount (S.Z n ω) E₁ : ℝ) / n}
  have hF₀m : ∀ n, MeasurableSet (F₀ n) := fun n ↦
    measurableSet_empiricalCount_ge S hE₀ _ n
  have hF₁m : ∀ n, MeasurableSet (F₁ n) := fun n ↦
    measurableSet_empiricalCount_ge S hE₁ _ n
  have hA₀ := aas_empirical_ge S hE₀ hηh
  have hA₁ := aas_empirical_ge S hE₁ hηh
  have hc₀ :=
    (hA₀.compl_tendsto_zero hF₀m).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hc₁ :=
    (hA₁.compl_tendsto_zero hF₁m).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  let H : ∀ n, Set (Ω n) := fun n ↦ G n ∩ F₀ n ∩ F₁ n
  have hHm : ∀ n, MeasurableSet (H n) := fun n ↦ ((hGm n).inter (hF₀m n)).inter (hF₁m n)
  refine ⟨H, hHm, ?_, ?_⟩
  · filter_upwards [hGp, hc₀, hc₁] with n hgn h0 h1
    have hGc : (S.prob n).real (G n)ᶜ ≤ 1 / 4 := by
      rw [probReal_compl_eq_one_sub (hGm n)]; linarith
    have hset : (H n)ᶜ = (G n)ᶜ ∪ (F₀ n)ᶜ ∪ (F₁ n)ᶜ := by
      ext ω; simp [H, or_assoc]
    have hcu : (S.prob n).real (H n)ᶜ ≤ 1 / 2 := by
      have hu1 := measureReal_union_le (μ := S.prob n) ((G n)ᶜ ∪ (F₀ n)ᶜ) (F₁ n)ᶜ
      have hu2 := measureReal_union_le (μ := S.prob n) (G n)ᶜ (F₀ n)ᶜ
      rw [hset]; linarith
    rw [probReal_compl_eq_one_sub (hHm n)] at hcu; linarith
  · filter_upwards [hGe] with n hgn ω ⟨⟨hωG, hω0⟩, hω1⟩
    exact ⟨hgn ω hωG, hω0, hω1⟩

/-! ### 2. 1D Embedding Extraction, Cluster Pigeonhole, and Mid-Band Chaining -/

lemma isSpectralEmbedding_one_of_isDBSPECOutput {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω} {N : ℕ}
    {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω) {hA : (S.A n ω).IsSymm}
    {ε minPts : ℝ} {P : DBSCANPartition (Fin n)}
    (hDBSPEC : IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter) ε minPts P) :
    ∃ V_hat : Fin n → EuclideanSpace ℝ (Fin 1),
      IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter) 1 V_hat ∧
      IsDBSCANOutput V_hat ε minPts P := by
  classical
  rcases (isDBSPECOutput_iff).mp hDBSPEC with ⟨m, V_m, hV_m, hDB_m⟩
  have hCnt : eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B_counter) = 1 :=
    ((isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood).2.2.1
  have hm : m = 1 := by
    have hcard := hV_m.card_eq (Λ := scaleSet ((n : ℝ) * ρ n) B_counter)
    rw [← eigCountIn_of_isSymm hA (scaleSet ((n : ℝ) * ρ n) B_counter)] at hcard
    exact hcard.trans hCnt
  let e : Fin 1 ≃ Fin m := finCongr hm.symm
  let V_hat : Fin n → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ WithLp.toLp 2 fun j : Fin 1 ↦ V_m v (e j)
  have hdist : ∀ p q : Fin n, ‖V_hat p - V_hat q‖ = ‖V_m p - V_m q‖ := fun p q ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_equiv e (fun _ ↦ by simp only [Finset.mem_univ]) (fun j _ ↦ ?_)
    simp [V_hat]
  exact ⟨V_hat, isSpectralEmbedding_congr hV_m e, (isDBSCANOutput_of_norm_sub_eq hdist).mpr hDB_m⟩

lemma exists_core_mem_epsNeighborhood_of_mem_cluster {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [SeminormedAddCommGroup E] {V : ι → E} {ε minPts : ℝ}
    {P : DBSCANPartition ι} (hDB : IsDBSCANOutput V ε minPts P) {C : Finset ι}
    (hC : C ∈ P.clusters) {p : ι} (hp : p ∈ C) :
    ∃ c : ι, IsCorePoint V ε minPts c ∧ p ∈ epsNeighborhood V ε c := by
  obtain ⟨c₀, _, _, hreach⟩ := ((isDBSCANOutput_iff).mp hDB).2.2 C hC p hp
  rw [densityReachable_def] at hreach
  induction hreach with
  | single h1 =>
      have h1' := directlyDensityReachable_iff.mp h1
      exact ⟨c₀, h1'.1, h1'.2⟩
  | tail _ hbc _ =>
      have hbc' := directlyDensityReachable_iff.mp hbc
      exact ⟨_, hbc'.1, hbc'.2⟩

lemma exists_good_mem_cluster_of_emp_gt {n : ℕ} (P : DBSCANPartition (Fin n))
    (C : Fin 2 → Finset (Fin n)) (hC_inj : Function.Injective C)
    (hC_mem : ∀ i, C i ∈ P.clusters) {δ : ℝ}
    (hC_card : ∀ i, |((C i).card : ℝ) - (1 / 2 : ℝ) * n| ≤ δ * n)
    (π : Equiv.Perm (Fin 2)) (label : Fin n → Fin 2)
    (hC_err : ∀ i, (((C (π i)).filter (fun v ↦ label v ≠ i)).card : ℝ) ≤ δ * n)
    (I_good : Finset (Fin n)) {η_bad : ℝ}
    (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (s : Fin 2) (A_set : Finset (Fin n)) (hA_sub : ∀ v ∈ A_set, label v = s)
    (hA_card : (3 * δ + η_bad) * n < (A_set.card : ℝ)) :
    ∃ v ∈ A_set, v ∈ I_good ∧ v ∈ C (π s) := by
  by_contra hnone
  push Not at hnone
  let s' : Fin 2 := if s = 0 then 1 else 0
  have hs' : s' ≠ s := by fin_cases s <;> decide
  have hdisj : Disjoint (C 0) (C 1) :=
    P.clusters_pairwiseDisjoint (hC_mem 0) (hC_mem 1) fun heq ↦ by
      have h01 := hC_inj heq; exact absurd h01 (by decide)
  have hunion_card : (C 0 ∪ C 1).card = (C 0).card + (C 1).card :=
    Finset.card_union_of_disjoint hdisj
  have hc0 := (abs_le.mp (hC_card 0)).1
  have hc1 := (abs_le.mp (hC_card 1)).1
  have hU_ge : (1 - 2 * δ) * n ≤ ((C 0 ∪ C 1).card : ℝ) := by
    have : ((C 0 ∪ C 1).card : ℝ) = ((C 0).card : ℝ) + ((C 1).card : ℝ) := by
      exact_mod_cast hunion_card
    linarith
  have hcomp_le : ((Finset.univ \ (C 0 ∪ C 1)).card : ℝ) ≤ 2 * δ * n := by
    have hsub_u : C 0 ∪ C 1 ⊆ Finset.univ := Finset.subset_univ _
    have hcs : (Finset.univ \ (C 0 ∪ C 1)).card = n - (C 0 ∪ C 1).card := by
      rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_fin]
    have hle_n : (C 0 ∪ C 1).card ≤ n := (Finset.card_le_card hsub_u).trans_eq (Finset.card_fin n)
    rw [hcs, Nat.cast_sub hle_n]
    linarith
  have hsub_pi : C 0 ∪ C 1 ⊆ C (π s) ∪ C (π s') := by
    intro v hv
    have hmem_pi : ∀ i : Fin 2, i = π s ∨ i = π s' := fun i ↦ by
      rcases π.surjective i with ⟨j, rfl⟩
      fin_cases s <;> fin_cases j <;> simp [s']
    rcases Finset.mem_union.mp hv with hv0 | hv1
    · rcases hmem_pi 0 with h | h <;> rw [h] at hv0
      · exact Finset.mem_union_left _ hv0
      · exact Finset.mem_union_right _ hv0
    · rcases hmem_pi 1 with h | h <;> rw [h] at hv1
      · exact Finset.mem_union_left _ hv1
      · exact Finset.mem_union_right _ hv1
  have hcover : A_set ⊆
      (Finset.univ \ I_good) ∪
        ((C (π s')).filter (fun w ↦ label w ≠ s')) ∪
        (Finset.univ \ (C 0 ∪ C 1)) := by
    intro v hvA
    by_cases hvI : v ∈ I_good
    · have hv_not : v ∉ C (π s) := hnone v hvA hvI
      by_cases hvU : v ∈ C 0 ∪ C 1
      · rcases Finset.mem_union.mp (hsub_pi hvU) with h1 | h2
        · exact (hv_not h1).elim
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_filter.mpr ⟨h2, by rw [hA_sub v hvA]; exact hs'.symm⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩))
  have hU1 := Finset.card_union_le
    (Finset.univ \ I_good ∪ ((C (π s')).filter fun w ↦ label w ≠ s'))
    (Finset.univ \ (C 0 ∪ C 1))
  have hU2 := Finset.card_union_le
    (Finset.univ \ I_good) ((C (π s')).filter fun w ↦ label w ≠ s')
  have hcard_nat : A_set.card ≤ (Finset.univ \ I_good).card +
      ((C (π s')).filter fun w ↦ label w ≠ s').card + (Finset.univ \ (C 0 ∪ C 1)).card :=
    (Finset.card_le_card hcover).trans (hU1.trans (Nat.add_le_add_right hU2 _))
  have hcard_le : (A_set.card : ℝ) ≤
      ((Finset.univ \ I_good).card : ℝ) +
        (((C (π s')).filter (fun w ↦ label w ≠ s')).card : ℝ) +
        ((Finset.univ \ (C 0 ∪ C 1)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have herr := hC_err s'
  linarith

lemma exists_good_mem_clusters_union_of_emp_gt {n : ℕ} (P : DBSCANPartition (Fin n))
    (C : Fin 2 → Finset (Fin n)) (hC_inj : Function.Injective C)
    (hC_mem : ∀ i, C i ∈ P.clusters) {δ : ℝ}
    (hC_card : ∀ i, |((C i).card : ℝ) - (1 / 2 : ℝ) * n| ≤ δ * n)
    (I_good : Finset (Fin n)) {η_bad : ℝ}
    (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (A_set : Finset (Fin n)) (hA_card : (2 * δ + η_bad) * n < (A_set.card : ℝ)) :
    ∃ v ∈ A_set, v ∈ I_good ∧ (v ∈ C 0 ∨ v ∈ C 1) := by
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint (C 0) (C 1) :=
    P.clusters_pairwiseDisjoint (hC_mem 0) (hC_mem 1) fun heq ↦ by
      have h01 := hC_inj heq; exact absurd h01 (by decide)
  have hunion_card : (C 0 ∪ C 1).card = (C 0).card + (C 1).card :=
    Finset.card_union_of_disjoint hdisj
  have hc0 := (abs_le.mp (hC_card 0)).1
  have hc1 := (abs_le.mp (hC_card 1)).1
  have hU_ge : (1 - 2 * δ) * n ≤ ((C 0 ∪ C 1).card : ℝ) := by
    have : ((C 0 ∪ C 1).card : ℝ) = ((C 0).card : ℝ) + ((C 1).card : ℝ) := by
      exact_mod_cast hunion_card
    linarith
  have hcomp_le : ((Finset.univ \ (C 0 ∪ C 1)).card : ℝ) ≤ 2 * δ * n := by
    have hsub_u : C 0 ∪ C 1 ⊆ Finset.univ := Finset.subset_univ _
    have hcs : (Finset.univ \ (C 0 ∪ C 1)).card = n - (C 0 ∪ C 1).card := by
      rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_fin]
    have hle_n : (C 0 ∪ C 1).card ≤ n := (Finset.card_le_card hsub_u).trans_eq (Finset.card_fin n)
    rw [hcs, Nat.cast_sub hle_n]
    linarith
  have hcover : A_set ⊆ (Finset.univ \ I_good) ∪ (Finset.univ \ (C 0 ∪ C 1)) := by
    intro v hvA
    by_cases hvI : v ∈ I_good
    · have hnot := hnone v hvA hvI
      refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩)
      intro hvU
      rcases Finset.mem_union.mp hvU with h0 | h1 <;> [exact hnot.1 h0; exact hnot.2 h1]
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩)
  have hcard_le : (A_set.card : ℝ) ≤
      ((Finset.univ \ I_good).card : ℝ) + ((Finset.univ \ (C 0 ∪ C 1)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  linarith

lemma exists_cluster_good_in_band {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω} {N : ℕ}
    {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    (P : DBSCANPartition (Fin n)) (C : Fin 2 → Finset (Fin n))
    (hC_inj : Function.Injective C) (hC_mem : ∀ i, C i ∈ P.clusters)
    (hC_card : ∀ i, |((C i).card : ℝ) - (1 / 2 : ℝ) * n| ≤ (1 / 200 : ℝ) * n)
    (π : Equiv.Perm (Fin 2))
    (hC_err : ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤ (1 / 200 : ℝ) * n)
    (I_good : Finset (Fin n)) (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hηb : η_bad ≤ 0.001) (A B : ℝ)
    (hEmp0 : 0.04 - 0.001 ≤ (empiricalCount (S.Z n ω)
      {z : propRowsCounterModel.X × Fin 2 | z.2 = 0 ∧ counterRawCoord z ∈ Set.Icc A B} : ℝ) / n)
    (hEmp1 : 0.04 - 0.001 ≤ (empiricalCount (S.Z n ω)
      {z : propRowsCounterModel.X × Fin 2 | z.2 = 1 ∧ counterRawCoord z ∈ Set.Icc A B} : ℝ) / n) :
    ∃ v₀ v₁ : Fin n,
      v₀ ∈ I_good ∧ v₁ ∈ I_good ∧
      counterRawCoord (S.Z n ω v₀) ∈ Set.Icc A B ∧
      counterRawCoord (S.Z n ω v₁) ∈ Set.Icc A B ∧
      v₀ ∈ C (π 0) ∧ v₁ ∈ C (π 1) := by
  classical
  have hn1 : 1 ≤ n := ((isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood).1
  have hn_pos : (0 : ℝ) < n := by positivity
  let A₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    S.Z n ω v ∈ {z : propRowsCounterModel.X × Fin 2 | z.2 = 0 ∧ counterRawCoord z ∈ Set.Icc A B}
  let A₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    S.Z n ω v ∈ {z : propRowsCounterModel.X × Fin 2 | z.2 = 1 ∧ counterRawCoord z ∈ Set.Icc A B}
  have hA₀_card : (3 * (1 / 200 : ℝ) + η_bad) * n < (A₀.card : ℝ) := by
    simp only [empiricalCount_eq_card] at hEmp0
    have h1 := (le_div_iff₀ hn_pos).mp hEmp0
    change (0.04 - 0.001) * n ≤ (A₀.card : ℝ) at h1
    nlinarith
  have hA₁_card : (3 * (1 / 200 : ℝ) + η_bad) * n < (A₁.card : ℝ) := by
    simp only [empiricalCount_eq_card] at hEmp1
    have h1 := (le_div_iff₀ hn_pos).mp hEmp1
    change (0.04 - 0.001) * n ≤ (A₁.card : ℝ) at h1
    nlinarith
  obtain ⟨v₀, hv₀A, hv₀I, hv₀C⟩ := exists_good_mem_cluster_of_emp_gt P C hC_inj hC_mem hC_card π
    (fun v ↦ S.label n v ω) hC_err I_good hbad 0 A₀
    (fun v hv ↦ by simpa [BlockLatentSpaceSample.Z_apply] using (Finset.mem_filter.mp hv).2.1)
    hA₀_card
  obtain ⟨v₁, hv₁A, hv₁I, hv₁C⟩ := exists_good_mem_cluster_of_emp_gt P C hC_inj hC_mem hC_card π
    (fun v ↦ S.label n v ω) hC_err I_good hbad 1 A₁
    (fun v hv ↦ by simpa [BlockLatentSpaceSample.Z_apply] using (Finset.mem_filter.mp hv).2.1)
    hA₁_card
  exact ⟨v₀, v₁, hv₀I, hv₁I, (Finset.mem_filter.mp hv₀A).2.2, (Finset.mem_filter.mp hv₁A).2.2,
    hv₀C, hv₁C⟩

lemma exists_good_in_subinterval {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    {a b : ℝ}
    (hmass : 0 < rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid - η_bad) :
    ∃ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc a b := by
  classical
  have hG := (isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood
  have hn_pos : (0 : ℝ) < n := by positivity [hG.1]
  let A_set : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    counterRawCoord (S.Z n ω v) ∈ Set.Icc a b
  have hgrid := (hG.2.2.2.2.1 a b).1
  simp only [empiricalCount_eq_card] at hgrid
  have hA_ge :
      (rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid) * n ≤
        (A_set.card : ℝ) := (le_div_iff₀ hn_pos).mp hgrid
  by_contra hnone
  push Not at hnone
  have hsub : A_set ⊆ Finset.univ \ I_good := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI ↦ hnone v hvI (Finset.mem_filter.mp hv).2⟩
  have hle : (A_set.card : ℝ) ≤ ((Finset.univ \ I_good).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h1 : (rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid) * n ≤
      η_bad * n := hA_ge.trans (hle.trans hbad)
  have h2 : rawIntervalMass (a + (4 / 3 : ℝ) / N) (b - (4 / 3 : ℝ) / N) - η_grid ≤ η_bad :=
    (mul_le_mul_iff_left₀ hn_pos).mp h1
  linarith

lemma rawIntervalMass_of_subset_one_fourThirds {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 4 / 3) :
    rawIntervalMass a b = (5 / 4 : ℝ) * (b - a) := by
  rw [rawIntervalMass_def, min_eq_left (hb.trans (by norm_num : (4 / 3 : ℝ) ≤ 2)),
    max_eq_left ha, min_eq_left hb, max_eq_left ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans ha),
    max_eq_right (sub_nonneg.mpr hab)]
  ring

lemma rawIntervalMass_of_fourThirds_le {a b : ℝ} (ha : 4 / 3 ≤ a) (hab : a ≤ b) :
    rawIntervalMass a b ≤ (b - a) / 2 := by
  rw [rawIntervalMass_def]
  have h2 : min b (4 / 3) - max a (2 / 3) ≤ 0 := by
    linarith [min_le_right b (4 / 3), le_max_left a (2 / 3)]
  have h1a : max a 1 ≥ a := le_max_left a 1
  have h1b : min b 2 ≤ b := min_le_left b 2
  have h1 : max 0 (min b 2 - max a 1) ≤ b - a := max_le (sub_nonneg.mpr hab) (by linarith)
  rw [max_eq_left h2]
  linarith

lemma eq_of_mid_band_core {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    {P : DBSCANPartition (Fin n)} (hDB : IsDBSCANOutput V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P)
    {s_sign : ℝ} (hs : s_sign = 1 ∨ s_sign = -1)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hcoord : ∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v -
      counterRawCoord (S.Z n ω v)| ≤ η_coord)
    {A B : ℝ} (hAB : A < B) (M : ℕ) (hM : 1 ≤ M)
    (hcore : ∀ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc A B →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v)
    (hadj : 2 * (B - A) / M + 2 * η_coord ≤ c₁ / alpha0)
    (hbins : ∀ j : Fin M, 0 < rawIntervalMass
      (A + (j : ℝ) * ((B - A) / M) + (4 / 3 : ℝ) / N)
      (A + ((j : ℝ) + 1) * ((B - A) / M) - (4 / 3 : ℝ) / N) - η_grid - η_bad)
    {v₀ v₁ : Fin n} (hv₀I : v₀ ∈ I_good) (hv₁I : v₁ ∈ I_good)
    (hv₀_mem : counterRawCoord (S.Z n ω v₀) ∈ Set.Icc A B)
    (hv₁_mem : counterRawCoord (S.Z n ω v₁) ∈ Set.Icc A B)
    {C₀ C₁ : Finset (Fin n)} (hC₀ : C₀ ∈ P.clusters) (hC₁ : C₁ ∈ P.clusters)
    (hv₀_C : v₀ ∈ C₀) (hv₁_C : v₁ ∈ C₁) : C₀ = C₁ := by
  have hn1 : 1 ≤ n := ((isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood).1
  have hε : 0 ≤ c₁ / √(n : ℝ) := by positivity
  let w_bin : ℝ := (B - A) / M
  have hw_pos : 0 < w_bin := by positivity
  have hw_ex : ∀ j : Fin M, ∃ w ∈ I_good,
      counterRawCoord (S.Z n ω w) ∈ Set.Icc (A + (j : ℝ) * w_bin) (A + ((j : ℝ) + 1) * w_bin) :=
    fun j ↦ exists_good_in_subinterval hGood hbad (hbins j)
  choose w hwI hw_mem using hw_ex
  have hw_AB : ∀ j : Fin M, counterRawCoord (S.Z n ω (w j)) ∈ Set.Icc A B := fun j ↦ by
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj1_le : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
    have hlo : A ≤ A + (j : ℝ) * w_bin := le_add_of_nonneg_right (mul_nonneg hj_nn hw_pos.le)
    have hhi : A + ((j : ℝ) + 1) * w_bin ≤ B := by
      calc A + ((j : ℝ) + 1) * w_bin ≤ A + (M : ℝ) * w_bin := by gcongr
        _ = B := by dsimp only [w_bin]; rw [mul_div_cancel₀ _ (by positivity)]; ring
    exact ⟨hlo.trans (hw_mem j).1, (hw_mem j).2.trans hhi⟩
  have hw_core : ∀ j : Fin M,
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) (w j) := fun j ↦
    hcore (w j) (hwI j) (hw_AB j)
  have hconn_of_dist : ∀ {u₁ u₂ : Fin n}, u₁ ∈ I_good → u₂ ∈ I_good →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) u₁ →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) u₂ →
      |counterRawCoord (S.Z n ω u₁) - counterRawCoord (S.Z n ω u₂)| ≤ 2 * w_bin →
      DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) u₁ u₂ := by
    intro u₁ u₂ hu₁I hu₂I hu₁c hu₂c hdiff
    have hsc : |counterScaledCoord n s_sign V_hat u₁ -
        counterScaledCoord n s_sign V_hat u₂| ≤ c₁ / alpha0 := by
      have h1 := abs_le.mp (hcoord u₁ hu₁I)
      have h2 := abs_le.mp (hcoord u₂ hu₂I)
      have hd := abs_le.mp hdiff
      have hadj' : 2 * w_bin + 2 * η_coord ≤ c₁ / alpha0 := by
        dsimp only [w_bin]; rw [← mul_div_assoc]; exact hadj
      rw [abs_le]
      constructor <;> linarith
    have hmem_eps : u₂ ∈ epsNeighborhood V_hat (c₁ / √(n : ℝ)) u₁ :=
      (mem_epsNeighborhood).mpr ((coord_norm_sub_iff hn1 hs V_hat c₁ u₁ u₂).mpr hsc)
    exact (densityConnected_core_iff_densityReachable hε hu₁c).mpr
      (DensityReachable.single (directlyDensityReachable_iff.mpr ⟨hu₁c, hmem_eps⟩))
  have hconn_0 : ∀ k : ℕ, (hk : k < M) →
      DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) (w ⟨0, hM⟩) (w ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero => exact densityConnected_core_refl hε (hw_core ⟨0, hM⟩)
    | succ k ih =>
        have hk' : k < M := Nat.lt_of_succ_lt hk
        have hstep : DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ))
            (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩) := by
          refine hconn_of_dist (hwI ⟨k, hk'⟩) (hwI ⟨k + 1, hk⟩)
            (hw_core ⟨k, hk'⟩) (hw_core ⟨k + 1, hk⟩) ?_
          have h1 := hw_mem ⟨k, hk'⟩
          have h2 := hw_mem ⟨k + 1, hk⟩
          rw [abs_le]; push_cast at h2
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact densityConnected_core_trans (hw_core ⟨k, hk'⟩) (ih hk') hstep
  have hconn_all : ∀ j₁ j₂ : Fin M,
      DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) (w j₁) (w j₂) := fun j₁ j₂ ↦
    densityConnected_core_trans (hw_core ⟨0, hM⟩)
      (densityConnected_symm (hconn_0 j₁.1 j₁.2)) (hconn_0 j₂.1 j₂.2)
  have hbin_of_Icc : ∀ {u : Fin n}, counterRawCoord (S.Z n ω u) ∈ Set.Icc A B →
      ∃ j : Fin M,
        |counterRawCoord (S.Z n ω u) - counterRawCoord (S.Z n ω (w j))| ≤ 2 * w_bin := by
    intro u hu
    by_cases huB : counterRawCoord (S.Z n ω u) = B
    · refine ⟨⟨M - 1, by omega⟩, ?_⟩
      have hwM := hw_mem ⟨M - 1, by omega⟩
      have hsub_le : B - A = (M : ℝ) * w_bin := by
        dsimp only [w_bin]; rw [mul_div_cancel₀ _ (by positivity)]
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      have h_b : A + (((M - 1 : ℕ) : ℝ) + 1) * w_bin = B := by rw [hM1]; linarith
      have h_a : A + ((M - 1 : ℕ) : ℝ) * w_bin = B - w_bin := by rw [hM1]; linarith
      rw [h_b, h_a] at hwM
      rw [huB, abs_le]; constructor <;> linarith [hwM.1, hwM.2]
    · have hu_lt : counterRawCoord (S.Z n ω u) < B := lt_of_le_of_ne hu.2 huB
      let j : ℕ := Nat.floor ((counterRawCoord (S.Z n ω u) - A) / w_bin)
      have harg_nn : 0 ≤ (counterRawCoord (S.Z n ω u) - A) / w_bin :=
        div_nonneg (sub_nonneg.mpr hu.1) hw_pos.le
      have harg_lt : (counterRawCoord (S.Z n ω u) - A) / w_bin < (M : ℝ) := by
        rw [div_lt_iff₀ hw_pos]
        have hMw : (M : ℝ) * w_bin = B - A := by
          dsimp only [w_bin]; rw [mul_div_cancel₀ _ (by positivity)]
        linarith
      have hj_lt : j < M := by
        by_contra hle
        have h1 : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast not_lt.mp hle
        linarith [Nat.floor_le harg_nn]
      refine ⟨⟨j, hj_lt⟩, ?_⟩
      have hwj := hw_mem ⟨j, hj_lt⟩
      have h_lo : A + (j : ℝ) * w_bin ≤ counterRawCoord (S.Z n ω u) := by
        have := (le_div_iff₀ hw_pos).mp (Nat.floor_le harg_nn)
        linarith
      have h_hi : counterRawCoord (S.Z n ω u) ≤ A + ((j : ℝ) + 1) * w_bin := by
        have h_lt : (counterRawCoord (S.Z n ω u) - A) / w_bin < (j : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hw_pos).mp h_lt
        linarith
      rw [abs_le]; constructor <;> linarith [hwj.1, hwj.2]
  obtain ⟨j₀, hj₀⟩ := hbin_of_Icc hv₀_mem
  obtain ⟨j₁, hj₁⟩ := hbin_of_Icc hv₁_mem
  have hv₀c := hcore v₀ hv₀I hv₀_mem
  have hv₁c := hcore v₁ hv₁I hv₁_mem
  have hc0 : DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v₀ (w j₀) :=
    hconn_of_dist hv₀I (hwI j₀) hv₀c (hw_core j₀) hj₀
  have hc1 : DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) (w j₁) v₁ :=
    hconn_of_dist (hwI j₁) hv₁I (hw_core j₁) hv₁c (by rwa [abs_sub_comm])
  have hconn_v01 : DensityConnected V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v₀ v₁ :=
    densityConnected_core_trans (hw_core j₀) hc0
      (densityConnected_core_trans (hw_core j₁) (hconn_all j₀ j₁) hc1)
  obtain ⟨C', hC', hv₀C', hv₁C'⟩ :=
    (((isDBSCANOutput_iff).mp hDB).2.1 v₀ v₁ hv₀c hv₁c).mpr hconn_v01
  exact (P.eq_of_mem_clusters hC₀ hC' hv₀_C hv₀C').trans
    (P.eq_of_mem_clusters hC' hC₁ hv₁C' hv₁_C)

lemma extract_witness_from_recovery {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω) {c₁ c₂ δ : ℝ}
    (hRec : IsApproxBlockRecovery S B_counter c₁ c₂ δ n ω) :
    ∃ (P : DBSCANPartition (Fin n)) (V_hat : Fin n → EuclideanSpace ℝ (Fin 1))
      (s_sign : ℝ) (I_good : Finset (Fin n)) (C : Fin 2 → Finset (Fin n))
      (π : Equiv.Perm (Fin 2)),
      (s_sign = 1 ∨ s_sign = -1) ∧
      ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n ∧
      (∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v - counterRawCoord (S.Z n ω v)| ≤
        η_coord) ∧
      IsDBSCANOutput V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P ∧
      Function.Injective C ∧
      (∀ i, C i ∈ P.clusters) ∧
      (∀ i, |((C i).card : ℝ) - (1 / 2 : ℝ) * n| ≤ δ * n) ∧
      (∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤ δ * n) := by
  rcases (isApproxBlockRecovery_iff _ _ _ _ _ _ _).mp hRec with ⟨hA, ⟨P, hP_db⟩, hP_all⟩
  obtain ⟨V_hat, hV1, hDB⟩ := isSpectralEmbedding_one_of_isDBSPECOutput hGood hP_db
  have hEmbed := ((isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood).2.2.2.2.2
  obtain ⟨s_sign, I_good, hs_sign, hbad, hcoord⟩ := hEmbed hA V_hat hV1
  obtain ⟨C, hC_inj, hC_mem, _, hC_card, π, hC_err⟩ := hP_all P hP_db
  have hC_card' : ∀ i, |((C i).card : ℝ) - (1 / 2 : ℝ) * n| ≤ δ * n := fun i ↦ by
    simpa [propRowsCounterModel_q] using hC_card i
  have hcoord' : ∀ v ∈ I_good,
      |counterScaledCoord n s_sign V_hat v - counterRawCoord (S.Z n ω v)| ≤ η_coord :=
    fun v hv ↦ by simpa only [counterScaledCoord_apply] using hcoord v hv
  exact ⟨P, V_hat, s_sign, I_good, C, π, hs_sign, hbad, hcoord', hDB, hC_inj, hC_mem, hC_card',
    hC_err⟩

end Papers.arxiv_2608_11321
