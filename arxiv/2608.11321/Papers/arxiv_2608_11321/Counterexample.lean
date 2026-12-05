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

public import Papers.arxiv_2608_11321.CounterexampleChaining

/-!
# Literal Disproof of `thm: AlgGuarantee2` under `HasDistinctRows` (`ass: NontrivialApx`)

Exhaustive proof across all parameter pairs `(c₁, c₂) ∈ (0, ∞)²` that literal Theorem
`thm: AlgGuarantee2` (`arXiv:2608.11321v1`, `main.tex:1225-1240`) under literal Assumption 4
(`ass: NontrivialApx = HasDistinctRows M.P`, `main.tex:1207`) is false on `propRowsCounterModel`
with `B_counter = (1/4, 1)`, proved under standard Lean axioms:

* `nonvacuity_propRowsCounterModel_literal_hypotheses`: verifies that `propRowsCounterModel` and
  `B_counter` satisfy every standing and local hypothesis of literal `thm: AlgGuarantee2`.
* `disproof_thm_algGuarantee2` and `disproof_thm_algGuarantee2_canonical`: refutes literal
  `thm: AlgGuarantee2` at `δ = 1 / 200` (and hence for `∀ δ > 0`) for every `c₁ > 0`, `c₂ > 0`.
* `thm_algGuarantee2_literal_false`: formal negation of the literal universal statement of
  `thm: AlgGuarantee2` under `HasDistinctRows M.P`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2608_11321

/-! ### 1. Shared Refutation Helpers and Exhaustive Parameter-Space Cases -/

private lemma measurableSet_label_rawIcc (s : Fin 2) (a b : ℝ) :
    MeasurableSet {z : propRowsCounterModel.X × Fin 2 |
      z.2 = s ∧ counterRawCoord z ∈ Set.Icc a b} :=
  (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurableSet_Icc.preimage measurable_counterRawCoord)

private lemma false_of_injective_clusters_close_core {n : ℕ}
    {E : Type*} [SeminormedAddCommGroup E] {V_hat : Fin n → E} {ε minPts : ℝ}
    {P : DBSCANPartition (Fin n)} (hDB : IsDBSCANOutput V_hat ε minPts P) (hε : 0 ≤ ε)
    {C : Fin 2 → Finset (Fin n)} (hC_inj : Function.Injective C)
    (hC_mem : ∀ i, C i ∈ P.clusters)
    (hclose : ∀ c₀ c₁' : Fin n,
      IsCorePoint V_hat ε minPts c₀ → IsCorePoint V_hat ε minPts c₁' →
      c₁' ∈ epsNeighborhood V_hat ε c₀) : False := by
  obtain ⟨p₀, hp₀⟩ := P.clusters_nonempty (C 0) (hC_mem 0)
  obtain ⟨p₁, hp₁⟩ := P.clusters_nonempty (C 1) (hC_mem 1)
  have hDB_out := (isDBSCANOutput_iff).mp hDB
  obtain ⟨c₀, hc₀C, hc₀_core, _⟩ := hDB_out.2.2 (C 0) (hC_mem 0) p₀ hp₀
  obtain ⟨c₁', hc₁C, hc₁_core, _⟩ := hDB_out.2.2 (C 1) (hC_mem 1) p₁ hp₁
  have hc₁_in := hclose c₀ c₁' hc₀_core hc₁_core
  have hconn : DensityConnected V_hat ε minPts c₀ c₁' :=
    (densityConnected_core_iff_densityReachable hε hc₀_core).mpr
      (DensityReachable.single (directlyDensityReachable_iff.mpr ⟨hc₀_core, hc₁_in⟩))
  obtain ⟨C', hC', h0C', h1C'⟩ := (hDB_out.2.1 c₀ c₁' hc₀_core hc₁_core).mpr hconn
  have h01 : C 0 = C 1 :=
    (P.eq_of_mem_clusters (hC_mem 0) hC' hc₀C h0C').trans
      (P.eq_of_mem_clusters hC' (hC_mem 1) h1C' hc₁C)
  exact absurd (hC_inj h01) (by decide)

private lemma isCorePoint_of_inner_mass {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω}
    {N : ℕ} {η_coord η_grid η_bad : ℝ} {n : ℕ} {ω : Ω n}
    (hGood : IsGoodCounterSample S N η_coord η_grid η_bad n ω)
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)} {s_sign : ℝ} (hs_sign : s_sign = 1 ∨ s_sign = -1)
    {I_good : Finset (Fin n)} (hbad : ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * n)
    (hcoord : ∀ v ∈ I_good,
      |counterScaledCoord n s_sign V_hat v - counterRawCoord (S.Z n ω v)| ≤ η_coord)
    {c₁ c₂ : ℝ} {v : Fin n} (hvI : v ∈ I_good)
    (hc₂ : c₂ ≤ rawIntervalMass
      (counterRawCoord (S.Z n ω v) - (c₁ / alpha0 - 2 * η_coord - (4 / 3 : ℝ) / N))
      (counterRawCoord (S.Z n ω v) + (c₁ / alpha0 - 2 * η_coord - (4 / 3 : ℝ) / N)) -
      η_grid - η_bad) :
    IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v := by
  have hnb := card_epsNeighborhood_good_ge hGood hs_sign hbad hcoord c₁ hvI
  have hn1 : 1 ≤ n := ((isGoodCounterSample_iff S N η_coord η_grid η_bad n ω).mp hGood).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_eq1 : counterRawCoord (S.Z n ω v) - (c₁ / alpha0 - 2 * η_coord) + (4 / 3 : ℝ) / N =
      counterRawCoord (S.Z n ω v) - (c₁ / alpha0 - 2 * η_coord - (4 / 3 : ℝ) / N) := by ring
  have h_eq2 : counterRawCoord (S.Z n ω v) + (c₁ / alpha0 - 2 * η_coord) - (4 / 3 : ℝ) / N =
      counterRawCoord (S.Z n ω v) + (c₁ / alpha0 - 2 * η_coord - (4 / 3 : ℝ) / N) := by ring
  rw [h_eq1, h_eq2] at hnb
  rw [isCorePoint_iff]
  nlinarith

private lemma exists_core_close_to_good_union {n : ℕ}
    {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)} {c₁ c₂ s_sign : ℝ}
    (hn1 : 1 ≤ n) (hs_sign : s_sign = 1 ∨ s_sign = -1)
    {P : DBSCANPartition (Fin n)} (hDB : IsDBSCANOutput V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P)
    {C : Fin 2 → Finset (Fin n)} (hC_mem : ∀ i, C i ∈ P.clusters)
    {v_top : Fin n} (hv_topC : v_top ∈ C 0 ∨ v_top ∈ C 1) :
    ∃ c_top : Fin n, IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) c_top ∧
      |counterScaledCoord n s_sign V_hat c_top - counterScaledCoord n s_sign V_hat v_top| ≤
        c₁ / alpha0 := by
  obtain ⟨c_top, hc_top_core, hv_top_eps⟩ : ∃ c_top : Fin n,
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) c_top ∧
      v_top ∈ epsNeighborhood V_hat (c₁ / √(n : ℝ)) c_top := by
    rcases hv_topC with h0 | h1
    · exact exists_core_mem_epsNeighborhood_of_mem_cluster hDB (hC_mem 0) h0
    · exact exists_core_mem_epsNeighborhood_of_mem_cluster hDB (hC_mem 1) h1
  exact ⟨c_top, hc_top_core,
    (coord_norm_sub_iff hn1 hs_sign V_hat c₁ c_top v_top).mp (mem_epsNeighborhood.mp hv_top_eps)⟩

private lemma exists_nat_grid_bound {w : ℝ} (hw : 0 < w) :
    ∃ N : ℕ, 1 ≤ N ∧ (4 / 3 : ℝ) / N < w := by
  refine ⟨Nat.ceil (2 / w) + 1, by omega, ?_⟩
  have hlt_N : 2 / w < ((Nat.ceil (2 / w) + 1 : ℕ) : ℝ) := by
    have hceil : 2 / w ≤ Nat.ceil (2 / w) := Nat.le_ceil _
    push_cast; linarith
  have h1 : (4 / 3 : ℝ) / (Nat.ceil (2 / w) + 1 : ℕ) < 2 / (Nat.ceil (2 / w) + 1 : ℕ) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  have h2 : (2 : ℝ) / (Nat.ceil (2 / w) + 1 : ℕ) < 2 / (2 / w) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hlt_N
  have h3 : (2 : ℝ) / (2 / w) = w := by field_simp [hw.ne']
  exact h1.trans (h2.trans_eq h3)

private lemma disproof_of_goodEvent_two_sets {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (N : ℕ) (hN : 1 ≤ N) (a b m0 m1 : ℝ) {η_coord η_g c₁ c₂ : ℝ}
    (hηc : 0 < η_coord) (hηg : 0 < η_g)
    (hm0 : propRowsCounterModel.latentClusterMeasure.real
      {z | z.2 = 0 ∧ counterRawCoord z ∈ Set.Icc a b} = m0)
    (hm1 : propRowsCounterModel.latentClusterMeasure.real
      {z | z.2 = 1 ∧ counterRawCoord z ∈ Set.Icc a b} = m1)
    (hcontra : ∀ {n : ℕ} {ω : Ω n},
      IsGoodCounterSample S N η_coord η_g η_g n ω →
      m0 - 0.001 ≤
        (empiricalCount (S.Z n ω) {z | z.2 = 0 ∧ counterRawCoord z ∈ Set.Icc a b} : ℝ) / n →
      m1 - 0.001 ≤
        (empiricalCount (S.Z n ω) {z | z.2 = 1 ∧ counterRawCoord z ∈ Set.Icc a b} : ℝ) / n →
      ∀ {P : DBSCANPartition (Fin n)} {V_hat : Fin n → EuclideanSpace ℝ (Fin 1)}
        {s_sign : ℝ} {I_good : Finset (Fin n)} {C : Fin 2 → Finset (Fin n)}
        {π : Equiv.Perm (Fin 2)},
        (s_sign = 1 ∨ s_sign = -1) →
        ((Finset.univ \ I_good).card : ℝ) ≤ η_g * n →
        (∀ v ∈ I_good, |counterScaledCoord n s_sign V_hat v - counterRawCoord (S.Z n ω v)| ≤
          η_coord) →
        IsDBSCANOutput V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
        Function.Injective C →
        (∀ i, C i ∈ P.clusters) →
        (∀ i, |((C i).card : ℝ) - 1 / 2 * n| ≤ 1 / 200 * n) →
        (∀ i, (((C (π i)).filter fun v ↦ S.label n v ω ≠ i).card : ℝ) ≤ 1 / 200 * n) →
        False) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  obtain ⟨H, hHm, hHp, hHe⟩ := exists_measurable_goodEvent_with_two_sets h_sparsity S N hN
    hηc hηg hηg (measurableSet_label_rawIcc 0 a b) (measurableSet_label_rawIcc 1 a b)
    (by norm_num : (0 : ℝ) < 0.001)
  refine not_aas_of_eventually_disjoint_meas S.instProb hHm hHp ?_
  filter_upwards [hHe] with n hn ω hωH hRec
  obtain ⟨hGood, hEmp0, hEmp1⟩ := hn ω hωH
  rw [hm0] at hEmp0
  rw [hm1] at hEmp1
  obtain ⟨P, V_hat, s_sign, I_good, C, π, hs_sign, hbad, hcoord, hDB, hC_inj, hC_mem, hC_card,
    hC_err⟩ := extract_witness_from_recovery hGood hRec
  exact hcontra hGood hEmp0 hEmp1 hs_sign hbad hcoord hDB hC_inj hC_mem hC_card hC_err

private lemma disproof_case1_c2_ge_one {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 1 ≤ c₂) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  refine not_aas_of_eventually_disjoint_meas this (fun _ ↦ MeasurableSet.univ)
    (Filter.Eventually.of_forall fun n ↦ by rw [probReal_univ]; norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω _ hRec
  rcases (isApproxBlockRecovery_iff _ _ _ _ _ _ _).mp hRec with ⟨hA, ⟨P, hP_db⟩, hP_all⟩
  rcases (isDBSPECOutput_iff).mp hP_db with ⟨m, V_hat, hV_hat, hDB⟩
  obtain ⟨C, hC_inj, hC_mem, _⟩ := hP_all P ((isDBSPECOutput_iff).mpr ⟨m, V_hat, hV_hat, hDB⟩)
  refine false_of_injective_clusters_close_core hDB (by positivity) hC_inj hC_mem
    fun c₀ c₁' hc₀_core _ ↦ ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc₀_ge : (n : ℝ) ≤ ((epsNeighborhood V_hat (c₁ / √(n : ℝ)) c₀).card : ℝ) := by
    have := isCorePoint_iff.mp hc₀_core
    nlinarith
  have hcard_univ : (epsNeighborhood V_hat (c₁ / √(n : ℝ)) c₀).card = n :=
    le_antisymm ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) (by exact_mod_cast hc₀_ge)
  have heps_univ : epsNeighborhood V_hat (c₁ / √(n : ℝ)) c₀ = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard_univ)
  exact heps_univ ▸ Finset.mem_univ c₁'

private lemma disproof_case2_r_ge_085 {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂_lt : c₂ < 1) (hr : 0.85 ≤ c₁ / alpha0) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let η_g : ℝ := min ((1 - c₂) / 4) 0.001
  have hηg : 0 < η_g := lt_min (by linarith) (by norm_num)
  refine disproof_of_goodEvent_two_sets h_sparsity S 3000 (by decide) 1.18 1.26 0.04 0.06
    (by norm_num : (0 : ℝ) < 0.0005) hηg
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 0 1.18 1.26]; norm_num)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 1 1.18 1.26]; norm_num)
    fun {n ω} hGood hEmp0 hEmp1 {P V_hat s_sign I_good C π} hs_sign hbad hcoord hDB hC_inj
      hC_mem hC_card hC_err ↦ ?_
  have hηg_le : η_g ≤ 0.001 := min_le_right _ _
  obtain ⟨v₀, v₁, hv₀I, hv₁I, hv₀_mem, hv₁_mem, hv₀C, hv₁C⟩ :=
    exists_cluster_good_in_band hGood P C hC_inj hC_mem hC_card π hC_err I_good hbad hηg_le
      1.18 1.26 hEmp0 (le_trans (by norm_num) hEmp1)
  have hcore : ∀ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.18 : ℝ) 1.26 →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v := by
    intro v hvI hv_mem
    refine isCorePoint_of_inner_mass hGood hs_sign hbad hcoord hvI ?_
    have hρ_ge : 0.83 ≤ c₁ / alpha0 - 2 * 0.0005 - (4 / 3 : ℝ) / ((3000 : ℕ) : ℝ) := by
      norm_num; linarith
    have hmass := rawIntervalMass_case2 hv_mem hρ_ge
    have hηg_le' : η_g ≤ (1 - c₂) / 4 := min_le_left _ _
    linarith
  have hC_eq : C (π 0) = C (π 1) := eq_of_mid_band_core hGood hc₁ hDB hs_sign hbad hcoord
    (by norm_num : (1.18 : ℝ) < 1.26) 1 (by decide) hcore (by linarith)
    (fun j ↦ by
      fin_cases j
      rw [rawIntervalMass_of_subset_one_fourThirds (by norm_num) (by norm_num) (by norm_num)]
      linarith)
    hv₀I hv₁I hv₀_mem hv₁_mem (hC_mem (π 0)) (hC_mem (π 1)) hv₀C hv₁C
  exact absurd (π.injective (hC_inj hC_eq)) (by decide)

private lemma disproof_case3a_mid_low {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hr0 : 0.50 ≤ c₁ / alpha0) (hr1 : c₁ / alpha0 < 0.85)
    (hc₂ : c₂ ≤ mMid (c₁ / alpha0) - 0.005) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let r : ℝ := c₁ / alpha0
  refine disproof_of_goodEvent_two_sets h_sparsity S 3000 (by decide) 1.18 1.26 0.04 0.06
    (by norm_num : (0 : ℝ) < 0.00025) (by norm_num : (0 : ℝ) < 0.001)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 0 1.18 1.26]; norm_num)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 1 1.18 1.26]; norm_num)
    fun {n ω} hGood hEmp0 hEmp1 {P V_hat s_sign I_good C π} hs_sign hbad hcoord hDB hC_inj
      hC_mem hC_card hC_err ↦ ?_
  obtain ⟨v₀, v₁, hv₀I, hv₁I, hv₀_mem, hv₁_mem, hv₀C, hv₁C⟩ :=
    exists_cluster_good_in_band hGood P C hC_inj hC_mem hC_card π hC_err I_good hbad le_rfl
      1.18 1.26 hEmp0 (le_trans (by norm_num) hEmp1)
  have hcore : ∀ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.18 : ℝ) 1.26 →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v := by
    intro v hvI hv_mem
    refine isCorePoint_of_inner_mass hGood hs_sign hbad hcoord hvI ?_
    have hρ_ge : r - 0.001 ≤ c₁ / alpha0 - 2 * 0.00025 - (4 / 3 : ℝ) / ((3000 : ℕ) : ℝ) := by
      dsimp only [r]; norm_num; linarith
    have hmass := rawIntervalMass_case3_inner hr0 hr1 hv_mem hρ_ge
    linarith
  have hC_eq : C (π 0) = C (π 1) := eq_of_mid_band_core hGood hc₁ hDB hs_sign hbad hcoord
    (by norm_num : (1.18 : ℝ) < 1.26) 1 (by decide) hcore (by linarith)
    (fun j ↦ by
      fin_cases j
      rw [rawIntervalMass_of_subset_one_fourThirds (by norm_num) (by norm_num) (by norm_num)]
      norm_num)
    hv₀I hv₁I hv₀_mem hv₁_mem (hC_mem (π 0)) (hC_mem (π 1)) hv₀C hv₁C
  exact absurd (π.injective (hC_inj hC_eq)) (by decide)

private lemma disproof_case3b_mid_high {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hr0 : 0.50 ≤ c₁ / alpha0) (hr1 : c₁ / alpha0 < 0.85)
    (hc₂ : mMid (c₁ / alpha0) - 0.005 < c₂) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let r : ℝ := c₁ / alpha0
  obtain ⟨G, hGm, hGp, hGe⟩ := exists_measurable_goodEvent_counterexample h_sparsity S 3000
    (by decide) (by norm_num : (0 : ℝ) < 0.00025) (by norm_num : (0 : ℝ) < 0.001)
    (by norm_num : (0 : ℝ) < 0.001) (by norm_num : (0 : ℝ) < 1 / 2)
  refine not_aas_of_eventually_disjoint_meas S.instProb hGm
    (hGp.mono fun _ h ↦ by linarith) ?_
  filter_upwards [hGe] with n hn ω hωG hRec
  have hGood := hn ω hωG
  obtain ⟨P, V_hat, s_sign, I_good, C, _, hs_sign, hbad, hcoord, hDB, hC_inj, hC_mem, _, _⟩ :=
    extract_witness_from_recovery hGood hRec
  have hn1 : 1 ≤ n := ((isGoodCounterSample_iff S 3000 0.00025 0.001 0.001 n ω).mp hGood).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcore_band : ∀ c : Fin n, IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) c →
      1.26 - r / 2 < counterScaledCoord n s_sign V_hat c ∧
        counterScaledCoord n s_sign V_hat c < 1.18 + r / 2 := by
    intro c hc
    have hle := card_epsNeighborhood_le hGood hs_sign hbad hcoord c₁ c
    have hcore_le := isCorePoint_iff.mp hc
    let u : ℝ := counterScaledCoord n s_sign V_hat c
    let ρ_out : ℝ := r + 0.00025 + (4 / 3 : ℝ) / 3000
    have hρ_le : ρ_out ≤ r + 0.001 := by dsimp only [ρ_out]; linarith
    have hmass_ge : mMid r - 0.007 < rawIntervalMass (u - ρ_out) (u + ρ_out) := by
      have hle_eq :
          rawIntervalMass (u - (c₁ / alpha0 + 0.00025) - (4 / 3 : ℝ) / 3000)
            (u + (c₁ / alpha0 + 0.00025) + (4 / 3 : ℝ) / 3000) =
          rawIntervalMass (u - ρ_out) (u + ρ_out) := by
        congr 1 <;> dsimp only [ρ_out, r] <;> ring
      change _ ≤ (rawIntervalMass (u - (c₁ / alpha0 + 0.00025) - (4 / 3 : ℝ) / 3000)
        (u + (c₁ / alpha0 + 0.00025) + (4 / 3 : ℝ) / 3000) + 0.001 + 0.001) * n at hle
      rw [hle_eq] at hle
      have hdiv : c₂ ≤ rawIntervalMass (u - ρ_out) (u + ρ_out) + 0.001 + 0.001 :=
        (mul_le_mul_iff_left₀ hn_pos).mp (hcore_le.trans hle)
      change mMid r - 0.005 < c₂ at hc₂
      linarith
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    have hout := rawIntervalMass_case3_outer hr0 hr1 hρ_le (by
      rcases hnot with h | h <;> [exact Or.inl h; exact Or.inr h])
    change rawIntervalMass (u - ρ_out) (u + ρ_out) ≤ mMid r - 0.04125 at hout
    linarith
  refine false_of_injective_clusters_close_core hDB (by positivity) hC_inj hC_mem
    fun c₀ c₁' hc₀_core hc₁_core ↦ ?_
  obtain ⟨hc₀_lo, hc₀_hi⟩ := hcore_band c₀ hc₀_core
  obtain ⟨hc₁_lo, hc₁_hi⟩ := hcore_band c₁' hc₁_core
  have hdiff : |counterScaledCoord n s_sign V_hat c₀ - counterScaledCoord n s_sign V_hat c₁'| ≤
      c₁ / alpha0 := by
    rw [abs_le]; constructor <;> dsimp only [r] at hc₀_lo hc₀_hi hc₁_lo hc₁_hi <;> linarith
  exact (mem_epsNeighborhood).mpr ((coord_norm_sub_iff hn1 hs_sign V_hat c₁ c₀ c₁').mpr hdiff)

private lemma disproof_case4a_mid_radius {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hr0 : 0.05 ≤ c₁ / alpha0) (hr1 : c₁ / alpha0 < 0.50) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let r : ℝ := c₁ / alpha0
  refine disproof_of_goodEvent_two_sets h_sparsity S 3000 (by decide) 1.10 1.22 0.06 0.09
    (by norm_num : (0 : ℝ) < 0.00025) (by norm_num : (0 : ℝ) < 0.001)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 0 1.10 1.22]; norm_num)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 1 1.10 1.22]; norm_num)
    fun {n ω} hGood hEmp0 hEmp1 {P V_hat s_sign I_good C π} hs_sign hbad hcoord hDB hC_inj
      hC_mem hC_card hC_err ↦ ?_
  have hG := (isGoodCounterSample_iff S 3000 0.00025 0.001 0.001 n ω).mp hGood
  have hn1 : 1 ≤ n := hG.1
  have hn_pos : (0 : ℝ) < n := by positivity
  classical
  let A_top : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.96 : ℝ) 2.00
  have htop_grid := (hG.2.2.2.2.1 1.96 2.00).1
  simp only [empiricalCount_eq_card] at htop_grid
  have htop_mass : (0.0195 : ℝ) ≤
      rawIntervalMass (1.96 + (4 / 3 : ℝ) / 3000) (2.00 - (4 / 3 : ℝ) / 3000) := by
    rw [rawIntervalMass_def, min_eq_left (by norm_num : 2.00 - (4 / 3 : ℝ) / 3000 ≤ 2),
      max_eq_left (by norm_num : (1 : ℝ) ≤ 1.96 + (4 / 3 : ℝ) / 3000),
      min_eq_right (by norm_num : (4 / 3 : ℝ) ≤ 2.00 - (4 / 3 : ℝ) / 3000),
      max_eq_left (by norm_num : (2 / 3 : ℝ) ≤ 1.96 + (4 / 3 : ℝ) / 3000),
      max_eq_right (by norm_num), max_eq_left (by norm_num)]
    norm_num
  have hAtop_card : (2 * (1 / 200 : ℝ) + 0.001) * n < (A_top.card : ℝ) := by
    have := (le_div_iff₀ hn_pos).mp htop_grid
    change (rawIntervalMass (1.96 + (4 / 3 : ℝ) / 3000) (2.00 - (4 / 3 : ℝ) / 3000) - 0.001) *
      n ≤ (A_top.card : ℝ) at this
    nlinarith
  obtain ⟨v_top, hv_topA, hv_topI, hv_topC⟩ := exists_good_mem_clusters_union_of_emp_gt P C
    hC_inj hC_mem hC_card I_good hbad A_top hAtop_card
  obtain ⟨c_top, hc_top_core, hdist_top⟩ :=
    exists_core_close_to_good_union hn1 hs_sign hDB hC_mem hv_topC
  have hctop_ge : 1.95975 - r ≤ counterScaledCoord n s_sign V_hat c_top := by
    have hv_lo : (1.96 : ℝ) ≤ counterRawCoord (S.Z n ω v_top) :=
      (Finset.mem_filter.mp hv_topA).2.1
    have h1 := abs_le.mp (hcoord v_top hv_topI)
    have h2 := abs_le.mp hdist_top
    linarith
  have hc₂_ub : c₂ ≤ rawIntervalMass (1.958 - 2 * r) 2 + 0.002 := by
    have hle := card_epsNeighborhood_le hGood hs_sign hbad hcoord c₁ c_top
    have hcore_le := isCorePoint_iff.mp hc_top_core
    have hm_top : rawIntervalMass
          (counterScaledCoord n s_sign V_hat c_top - (r + 0.00025) - (4 / 3 : ℝ) / 3000)
          (counterScaledCoord n s_sign V_hat c_top + (r + 0.00025) + (4 / 3 : ℝ) / 3000) ≤
        rawIntervalMass (1.958 - 2 * r) 2 :=
      (rawIntervalMass_le_right_two _ _).trans (rawIntervalMass_mono (by linarith) le_rfl)
    have hle' : c₂ * n ≤ (rawIntervalMass (1.958 - 2 * r) 2 + 0.002) * n := by
      have hsub : c₂ * n ≤ (rawIntervalMass
          (counterScaledCoord n s_sign V_hat c_top - (r + 0.00025) - (4 / 3 : ℝ) / 3000)
          (counterScaledCoord n s_sign V_hat c_top + (r + 0.00025) + (4 / 3 : ℝ) / 3000) +
          0.001 + 0.001) * n := hcore_le.trans hle
      nlinarith
    exact (mul_le_mul_iff_left₀ hn_pos).mp hle'
  obtain ⟨v₀, v₁, hv₀I, hv₁I, hv₀_mem, hv₁_mem, hv₀C, hv₁C⟩ :=
    exists_cluster_good_in_band hGood P C hC_inj hC_mem hC_card π hC_err I_good hbad le_rfl
      1.10 1.22 (le_trans (by norm_num) hEmp0) (le_trans (by norm_num) hEmp1)
  have hcore : ∀ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.10 : ℝ) 1.22 →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v := by
    intro v hvI hv_mem
    refine isCorePoint_of_inner_mass hGood hs_sign hbad hcoord hvI ?_
    have hρ_ge : r - 0.001 ≤ c₁ / alpha0 - 2 * 0.00025 - (4 / 3 : ℝ) / ((3000 : ℕ) : ℝ) := by
      dsimp only [r]; norm_num; linarith
    have hmass := rawIntervalMass_case4a hr0 hr1 hv_mem hρ_ge
    linarith
  have hC_eq : C (π 0) = C (π 1) := eq_of_mid_band_core hGood hc₁ hDB hs_sign hbad hcoord
    (by norm_num : (1.10 : ℝ) < 1.22) 10 (by decide) hcore (by linarith)
    (fun j ↦ by
      push_cast
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have hj9 : ((j : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_pred_of_lt j.isLt
      have ha1 : (1 : ℝ) ≤ 1.10 + (j : ℝ) * ((1.22 - 1.10) / 10) + (4 / 3 : ℝ) / 3000 := by
        linarith
      have hb2 :
          1.10 + ((j : ℝ) + 1) * ((1.22 - 1.10) / 10) - (4 / 3 : ℝ) / 3000 ≤ 4 / 3 := by
        linarith
      rw [rawIntervalMass_of_subset_one_fourThirds ha1 (by linarith) hb2]
      norm_num; linarith)
    hv₀I hv₁I hv₀_mem hv₁_mem (hC_mem (π 0)) (hC_mem (π 1)) hv₀C hv₁C
  exact absurd (π.injective (hC_inj hC_eq)) (by decide)

private lemma disproof_case4b_small_low {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hr1 : c₁ / alpha0 < 0.05) (hc₂ : c₂ ≤ 1.25 * (c₁ / alpha0)) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let r : ℝ := c₁ / alpha0
  have hr0 : 0 < r := div_pos hc₁ alpha0_pos
  let M : ℕ := Nat.ceil (0.48 / r) + 1
  have hM : 1 ≤ M := by omega
  let w_bin : ℝ := (0.12 : ℝ) / M
  have hw_pos : 0 < w_bin := by positivity
  have hw_lt : w_bin < r / 4 := by
    have hlt_M : 0.48 / r < (M : ℝ) := by
      have hceil : 0.48 / r ≤ Nat.ceil (0.48 / r) := Nat.le_ceil _
      push_cast [M]; linarith
    have h1 : (0.12 : ℝ) / M < 0.12 / (0.48 / r) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hlt_M
    have h2 : (0.12 : ℝ) / (0.48 / r) = r / 4 := by field_simp [hr0.ne']; norm_num
    exact h1.trans_eq h2
  let η_coord : ℝ := 0.005 * r
  let w_target : ℝ := min (0.005 * r) (w_bin / 8)
  have hwt_pos : 0 < w_target := lt_min (by positivity) (by positivity)
  let η_g : ℝ := min 0.001 w_target
  have hηc : 0 < η_coord := by positivity
  have hηg : 0 < η_g := lt_min (by norm_num) hwt_pos
  obtain ⟨N, hN, hw_grid⟩ := exists_nat_grid_bound hwt_pos
  refine disproof_of_goodEvent_two_sets h_sparsity S N hN 1.10 1.22 0.06 0.09 hηc hηg
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 0 1.10 1.22]; norm_num)
    (by rw [propRowsCounterModel_latentClusterMeasure_label_rawIcc 1 1.10 1.22]; norm_num)
    fun {n ω} hGood hEmp0 hEmp1 {P V_hat s_sign I_good C π} hs_sign hbad hcoord hDB hC_inj
      hC_mem hC_card hC_err ↦ ?_
  have hηg_le1 : η_g ≤ 0.001 := min_le_left _ _
  have hηg_le2 : η_g ≤ 0.005 * r := (min_le_right _ _).trans (min_le_left _ _)
  have hηg_le3 : η_g ≤ w_bin / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hw_grid1 : (4 / 3 : ℝ) / N < 0.005 * r := hw_grid.trans_le (min_le_left _ _)
  have hw_grid2 : (4 / 3 : ℝ) / N < w_bin / 8 := hw_grid.trans_le (min_le_right _ _)
  obtain ⟨v₀, v₁, hv₀I, hv₁I, hv₀_mem, hv₁_mem, hv₀C, hv₁C⟩ :=
    exists_cluster_good_in_band hGood P C hC_inj hC_mem hC_card π hC_err I_good hbad hηg_le1
      1.10 1.22 (le_trans (by norm_num) hEmp0) (le_trans (by norm_num) hEmp1)
  have hcore : ∀ v ∈ I_good, counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.10 : ℝ) 1.22 →
      IsCorePoint V_hat (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) v := by
    intro v hvI hv_mem
    refine isCorePoint_of_inner_mass hGood hs_sign hbad hcoord hvI ?_
    have hρ_ge : 0.97 * r ≤ c₁ / alpha0 - 2 * η_coord - (4 / 3 : ℝ) / N := by
      dsimp only [η_coord, r]; linarith
    have hmass := rawIntervalMass_case4b_mid hr0 hr1 hv_mem hρ_ge
    linarith
  have hadj : 2 * (1.22 - 1.10) / M + 2 * η_coord ≤ c₁ / alpha0 := by
    have hw_eq : 2 * (1.22 - 1.10 : ℝ) / M = 2 * w_bin := by dsimp only [w_bin]; ring
    rw [hw_eq]; dsimp only [η_coord, r]; linarith
  have hbins : ∀ j : Fin M, 0 < rawIntervalMass
      (1.10 + (j : ℝ) * ((1.22 - 1.10) / M) + (4 / 3 : ℝ) / N)
      (1.10 + ((j : ℝ) + 1) * ((1.22 - 1.10) / M) - (4 / 3 : ℝ) / N) - η_g - η_g := fun j ↦ by
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj1_le : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
    have hw_eq : ((1.22 - 1.10 : ℝ) / M) = w_bin := by dsimp only [w_bin]; ring
    rw [hw_eq]
    have hgrid_nn : (0 : ℝ) ≤ (4 / 3 : ℝ) / N := by positivity
    have ha1 : (1 : ℝ) ≤ 1.10 + (j : ℝ) * w_bin + (4 / 3 : ℝ) / N :=
      by linarith [mul_nonneg hj_nn hw_pos.le, hgrid_nn]
    have hab : 1.10 + (j : ℝ) * w_bin + (4 / 3 : ℝ) / N ≤
        1.10 + ((j : ℝ) + 1) * w_bin - (4 / 3 : ℝ) / N := by linarith
    have hb2 : 1.10 + ((j : ℝ) + 1) * w_bin - (4 / 3 : ℝ) / N ≤ 4 / 3 := by
      have hMw : (M : ℝ) * w_bin = 0.12 := by
        dsimp only [w_bin]; field_simp [(show (M : ℝ) ≠ 0 by positivity)]
      have : ((j : ℝ) + 1) * w_bin ≤ 0.12 := by
        calc ((j : ℝ) + 1) * w_bin ≤ (M : ℝ) * w_bin := by gcongr
          _ = 0.12 := hMw
      linarith
    rw [rawIntervalMass_of_subset_one_fourThirds ha1 hab hb2]
    linarith
  have hC_eq : C (π 0) = C (π 1) := eq_of_mid_band_core hGood hc₁ hDB hs_sign hbad hcoord
    (by norm_num : (1.10 : ℝ) < 1.22) M hM hcore hadj hbins
    hv₀I hv₁I hv₀_mem hv₁_mem (hC_mem (π 0)) (hC_mem (π 1)) hv₀C hv₁C
  exact absurd (π.injective (hC_inj hC_eq)) (by decide)

private lemma disproof_case4b_small_high {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (h_sparsity : IsSuperLogSparsity ρ)
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hr1 : c₁ / alpha0 < 0.05) (hc₂ : 1.25 * (c₁ / alpha0) < c₂) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  let r : ℝ := c₁ / alpha0
  have hr0 : 0 < r := div_pos hc₁ alpha0_pos
  let η : ℝ := 0.005 * r
  have hη : 0 < η := by positivity
  obtain ⟨N, hN, hw_grid⟩ := exists_nat_grid_bound hη
  have hη_bd : η ≤ 0.00025 := by dsimp only [η]; linarith
  obtain ⟨G, hGm, hGp, hGe⟩ := exists_measurable_goodEvent_counterexample h_sparsity S N hN
    hη hη hη (by norm_num : (0 : ℝ) < 1 / 2)
  refine not_aas_of_eventually_disjoint_meas S.instProb hGm
    (hGp.mono fun _ h ↦ by linarith) ?_
  filter_upwards [hGe] with n hn ω hωG hRec
  have hGood := hn ω hωG
  obtain ⟨P, V_hat, s_sign, I_good, C, _, hs_sign, hbad, hcoord, hDB, hC_inj, hC_mem, hC_card,
    _⟩ := extract_witness_from_recovery hGood hRec
  have hG := (isGoodCounterSample_iff S N η η η n ω).mp hGood
  have hn1 : 1 ≤ n := hG.1
  have hn_pos : (0 : ℝ) < n := by positivity
  classical
  let A_top : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    counterRawCoord (S.Z n ω v) ∈ Set.Icc (1.46 : ℝ) 2.00
  have htop_grid := (hG.2.2.2.2.1 1.46 2.00).1
  simp only [empiricalCount_eq_card] at htop_grid
  have hgrid_nn : (0 : ℝ) ≤ (4 / 3 : ℝ) / N := by positivity
  have htop_mass : (0.265 : ℝ) ≤
      rawIntervalMass (1.46 + (4 / 3 : ℝ) / N) (2.00 - (4 / 3 : ℝ) / N) := by
    rw [rawIntervalMass_def, min_eq_left (by linarith : 2.00 - (4 / 3 : ℝ) / N ≤ 2),
      max_eq_left (by linarith : (1 : ℝ) ≤ 1.46 + (4 / 3 : ℝ) / N),
      min_eq_right (by linarith : (4 / 3 : ℝ) ≤ 2.00 - (4 / 3 : ℝ) / N),
      max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 1.46 + (4 / 3 : ℝ) / N),
      max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  have hAtop_card : (2 * (1 / 200 : ℝ) + η) * n < (A_top.card : ℝ) := by
    have := (le_div_iff₀ hn_pos).mp htop_grid
    change (rawIntervalMass (1.46 + (4 / 3 : ℝ) / N) (2.00 - (4 / 3 : ℝ) / N) - η) * n ≤
      (A_top.card : ℝ) at this
    nlinarith
  obtain ⟨v_top, hv_topA, hv_topI, hv_topC⟩ := exists_good_mem_clusters_union_of_emp_gt P C
    hC_inj hC_mem hC_card I_good hbad A_top hAtop_card
  obtain ⟨c_top, hc_top_core, hdist_top⟩ :=
    exists_core_close_to_good_union hn1 hs_sign hDB hC_mem hv_topC
  have hctop_ge : 1.46 - 1.005 * r ≤ counterScaledCoord n s_sign V_hat c_top := by
    have hv_lo : (1.46 : ℝ) ≤ counterRawCoord (S.Z n ω v_top) :=
      (Finset.mem_filter.mp hv_topA).2.1
    have h1 := abs_le.mp (hcoord v_top hv_topI)
    have h2 := abs_le.mp hdist_top
    dsimp only [η] at h1
    linarith
  have hle := card_epsNeighborhood_le hGood hs_sign hbad hcoord c₁ c_top
  have hcore_le := isCorePoint_iff.mp hc_top_core
  let ρ_out : ℝ := r + η + (4 / 3 : ℝ) / N
  have hρ_nn : 0 ≤ ρ_out := by dsimp only [ρ_out]; positivity
  have hρ_le : ρ_out ≤ 1.01 * r := by dsimp only [ρ_out, η] at hw_grid ⊢; linarith
  have h43 : (4 / 3 : ℝ) ≤ counterScaledCoord n s_sign V_hat c_top - ρ_out := by
    have h1 : 1.46 - 2.015 * r ≤ counterScaledCoord n s_sign V_hat c_top - ρ_out := by linarith
    have h2 : (4 / 3 : ℝ) ≤ 1.46 - 2.015 * r := by linarith
    exact h2.trans h1
  have hmass_ub := rawIntervalMass_of_fourThirds_le h43 (by linarith :
    counterScaledCoord n s_sign V_hat c_top - ρ_out ≤
      counterScaledCoord n s_sign V_hat c_top + ρ_out)
  have hle_eq :
      rawIntervalMass
          (counterScaledCoord n s_sign V_hat c_top - (c₁ / alpha0 + η) - (4 / 3 : ℝ) / N)
          (counterScaledCoord n s_sign V_hat c_top + (c₁ / alpha0 + η) + (4 / 3 : ℝ) / N) =
        rawIntervalMass (counterScaledCoord n s_sign V_hat c_top - ρ_out)
          (counterScaledCoord n s_sign V_hat c_top + ρ_out) := by
    congr 1 <;> dsimp only [ρ_out, r] <;> ring
  rw [hle_eq] at hle
  have hc₂_ub : c₂ ≤ 1.02 * r := by
    have h2 : c₂ ≤ rawIntervalMass
        (counterScaledCoord n s_sign V_hat c_top - ρ_out)
        (counterScaledCoord n s_sign V_hat c_top + ρ_out) + η + η :=
      (mul_le_mul_iff_left₀ hn_pos).mp (hcore_le.trans hle)
    dsimp only [η] at h2
    linarith
  linarith

/-! ### 2. Public Non-Vacuity and Literal Disproof Theorems -/

/-- All standing and local hypotheses of literal Theorem `thm: AlgGuarantee2` hold jointly on
`(propRowsCounterModel, B_counter)` with `ρ_n ≡ 1`. -/
theorem nonvacuity_propRowsCounterModel_literal_hypotheses :
    HasDistinctRows propRowsCounterModel.P ∧
    MeasurableSet B_counter ∧
    (0 : ℝ) ∉ closure B_counter ∧
    propRowsCounterModel.spectralMeasure (frontier B_counter) = 0 ∧
    (∀ j : Fin 2, propRowsCounterModel.blockEigenvalues j ≠ 0 →
      propRowsCounterModel.blockEigenvalues j *
        propRowsCounterModel.toLatentSpaceModel.topEigenvalue ∈ B_counter) ∧
    IsSuperLogSparsity (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨propRowsCounterModel_hasDistinctRows,
    measurableSet_B_counter,
    zero_notMem_closure_B_counter,
    propRowsCounterModel_spectralMeasure_frontier_B_counter,
    propRowsCounterModel_nonzero_blockEigenvalue_mul_top_mem_B_counter,
    propRowsCounterModel_isSuperLogSparsity_one⟩

/-- For every `c₁ > 0` and `c₂ > 0` and every superlogarithmic sample `S` from
`propRowsCounterModel`, the DBSPEC recovery event with `δ = 1 / 200` fails to hold
asymptotically almost surely on `B_counter = (1/4, 1)`. -/
theorem disproof_thm_algGuarantee2 {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    (h_sparsity : IsSuperLogSparsity ρ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) :
    ¬ Aas S.prob fun n ↦ {ω : Ω n | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
  by_cases hc2_1 : 1 ≤ c₂
  · exact disproof_case1_c2_ge_one S hc₁ hc2_1
  · push Not at hc2_1
    by_cases hr_hi : 0.85 ≤ c₁ / alpha0
    · exact disproof_case2_r_ge_085 h_sparsity S hc₁ hc2_1 hr_hi
    · push Not at hr_hi
      by_cases hr_mid : 0.50 ≤ c₁ / alpha0
      · by_cases hc2_mid : c₂ ≤ mMid (c₁ / alpha0) - 0.005
        · exact disproof_case3a_mid_low h_sparsity S hc₁ hr_mid hr_hi hc2_mid
        · push Not at hc2_mid
          exact disproof_case3b_mid_high h_sparsity S hc₁ hr_mid hr_hi hc2_mid
      · push Not at hr_mid
        by_cases hr_low : 0.05 ≤ c₁ / alpha0
        · exact disproof_case4a_mid_radius h_sparsity S hc₁ hr_low hr_mid
        · push Not at hr_low
          by_cases hc2_small : c₂ ≤ 1.25 * (c₁ / alpha0)
          · exact disproof_case4b_small_low h_sparsity S hc₁ hr_low hc2_small
          · push Not at hc2_small
            exact disproof_case4b_small_high h_sparsity S hc₁ hr_low hc2_small

/-- Canonical dense sample (`ρ_n ≡ 1`) refutation of the `(∀ δ > 0, Aas ...)` conclusion of
literal Theorem `thm: AlgGuarantee2` on `(propRowsCounterModel, B_counter)` for every
`c₁ > 0` and `c₂ > 0`. -/
theorem disproof_thm_algGuarantee2_canonical :
    let ρ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
    let S := canonicalSample propRowsCounterModel ρ hρ
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ¬ ∀ δ : ℝ, 0 < δ →
        Aas S.prob fun n ↦ {ω | ∃ hA : (S.A n ω).IsSymm,
          (∃ P : DBSCANPartition (Fin n),
            IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter)
              (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P) ∧
          ∀ P : DBSCANPartition (Fin n),
            IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B_counter)
              (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
            ∃ C : Fin 2 → Finset (Fin n),
              Function.Injective C ∧
              (∀ i, C i ∈ P.clusters) ∧
              (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
              (∀ i, |((C i).card : ℝ) - propRowsCounterModel.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
              ∃ π : Equiv.Perm (Fin 2),
                ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                  δ * (n : ℝ)} := by
  intro ρ hρ S c₁ c₂ hc₁ hc₂ hAll
  have h1 :
      Aas S.prob fun n ↦ {ω | IsApproxBlockRecovery S B_counter c₁ c₂ (1 / 200) n ω} := by
    simpa only [isApproxBlockRecovery_def] using hAll (1 / 200) (by norm_num)
  exact disproof_thm_algGuarantee2 propRowsCounterModel_isSuperLogSparsity_one S c₁ c₂ hc₁ hc₂ h1

/-- Literal Theorem `thm: AlgGuarantee2` (`main.tex:1225-1240`) under literal Assumption 4
(`HasDistinctRows M.P`, `ass: NontrivialApx`) is false. -/
theorem thm_algGuarantee2_literal_false :
    ¬ (∀ {d k : ℕ} (M : MultiClusterModel d k),
      HasDistinctRows M.P →
      ∀ {B : Set ℝ}, MeasurableSet B → (0 : ℝ) ∉ closure B →
        M.spectralMeasure (frontier B) = 0 →
        (∀ j : Fin k, M.blockEigenvalues j ≠ 0 →
          M.blockEigenvalues j * M.toLatentSpaceModel.topEigenvalue ∈ B) →
        ∀ {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1},
          IsSuperLogSparsity ρ →
          ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
            (S : BlockLatentSpaceSample M ρ hρ Ω),
            ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ δ : ℝ, 0 < δ →
              Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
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
                        δ * (n : ℝ)}) := by
  intro hThm
  obtain ⟨hP, hB, h0, hfront, htop, hsp⟩ := nonvacuity_propRowsCounterModel_literal_hypotheses
  let ρ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
  let hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  let S := canonicalSample propRowsCounterModel ρ hρ
  obtain ⟨c₁, c₂, hc₁, hc₂, hAll⟩ := hThm propRowsCounterModel hP hB h0 hfront htop hsp S
  exact disproof_thm_algGuarantee2_canonical c₁ c₂ hc₁ hc₂ hAll

end Papers.arxiv_2608_11321
