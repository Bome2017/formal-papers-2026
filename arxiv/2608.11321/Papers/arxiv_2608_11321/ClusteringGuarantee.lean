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

public import Papers.arxiv_2608_11321.ClusteringConsistency

/-!
# DBSPEC Clustering Consistency Guarantees

Main clustering recovery guarantees and admissible parameter-range results for density-based
spectral clustering (`DBSPEC`) in the two-cluster and repaired multi-cluster block latent-space
models from Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous
latent geometry* (`arXiv:2608.11321v1`), Section 3 (`thm: AlgGuarantee`, `rem: AdmissibleRange`)
and Appendix A.3 (repaired `thm: AlgGuarantee2`):

* `rem_admissibleRange`, `thm_algGuarantee`: two-cluster admissible-range and fixed-parameter
  almost exact recovery (`n / 2 - o(n)` cluster sizes, `o(n)` misclassified vertices, and `o(n)`
  spurious clusters).
* `rem_admissibleRange2_repaired`, `thm_algGuarantee2_repaired`: multi-cluster admissible-range
  and fixed-parameter almost exact recovery (`q_i n - o(n)` cluster sizes) under the sharp
  non-proportional rows hypothesis `HasNonProportionalRows M.P`.

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Two-Cluster Consistency Guarantee (`thm: AlgGuarantee`, `rem: AdmissibleRange`) -/

section TwoClusterGuarantee

/-- Admissible parameter ranges `(ε_n, minPts_n)` for two-cluster DBSPEC consistency
(`main.tex`, Remark `rem: AdmissibleRange`). -/
theorem rem_admissibleRange {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0)
    (htop : (M.a - M.b) * M.toMultiCluster.toLatentSpaceModel.topEigenvalue / 2 ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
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
                ∃ C : Fin 2 → Finset (Fin n),
                  Function.Injective C ∧
                  (∀ i, C i ∈ P.clusters) ∧
                  (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
                  (∀ i, |((C i).card : ℝ) - (n : ℝ) / 2| ≤ δ * (n : ℝ)) ∧
                  ∃ π : Equiv.Perm (Fin 2),
                    ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                      δ * (n : ℝ)} := by
  obtain ⟨ε₀, hε₀_pos, h_disc⟩ := M.lem_discontinuity hB h0 htop S
  have h_disc' : ∃ ε₀ : ℝ, 0 < ε₀ ∧ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖M.blockEigenData.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.blockEigenData.sampleEmbedding hB h0 n (S.Z n ω) w‖} := by
    refine ⟨ε₀, hε₀_pos, ?_⟩
    simpa only [TwoClusterModel.sampleEmbedding_def] using h_disc
  obtain ⟨C₁, hC₁, hrest⟩ :=
    M.blockEigenData.algGuarantee_admissibleRange hB h0 hfront h_sparsity S h_disc'
  refine ⟨C₁, hC₁, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, hmain⟩ := hrest c₁ hc₁
  refine ⟨C₂, hC₂, fun c₂ hc₂ ε_n minPts_n hε_mem hmin_mem δ hδ ↦ ?_⟩
  refine @Aas.mono _ _ S.prob S.instProb _ _
    (hmain c₂ hc₂ ε_n minPts_n hε_mem hmin_mem δ hδ)
    (Filter.Eventually.of_forall fun n ω ⟨hA, hex, hall⟩ ↦ ⟨hA, hex, fun P hP ↦ ?_⟩)
  obtain ⟨C, hC_inj, hC_mem, hC_small, hC_card, hC_err⟩ := hall P hP
  refine ⟨C, hC_inj, hC_mem, hC_small, fun i ↦ ?_, Equiv.refl (Fin 2), fun i ↦ ?_⟩
  · simpa [TwoClusterModel.toMultiCluster_q, one_div, div_eq_mul_inv, mul_comm] using hC_card i
  · exact hC_err i

/-- Two-cluster DBSPEC consistency guarantee (`main.tex`, Theorem `thm: AlgGuarantee`). -/
theorem thm_algGuarantee {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0)
    (htop : (M.a - M.b) * M.toMultiCluster.toLatentSpaceModel.topEigenvalue / 2 ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ δ : ℝ, 0 < δ →
      Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
        (∃ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P) ∧
        ∀ P : DBSCANPartition (Fin n),
          IsDBSPECOutput (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
            (c₁ / √(n : ℝ)) (c₂ * (n : ℝ)) P →
          ∃ C : Fin 2 → Finset (Fin n),
            Function.Injective C ∧
            (∀ i, C i ∈ P.clusters) ∧
            (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
            (∀ i, |((C i).card : ℝ) - (n : ℝ) / 2| ≤ δ * (n : ℝ)) ∧
            ∃ π : Equiv.Perm (Fin 2),
              ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤ δ * (n : ℝ)} := by
  obtain ⟨C₁, hC₁, hrest⟩ := rem_admissibleRange M hB h0 hfront htop h_sparsity S
  have hc₁ : C₁ / 2 ∈ Set.Ioo (0 : ℝ) C₁ := ⟨half_pos hC₁, half_lt_self hC₁⟩
  obtain ⟨C₂, hC₂, hmain⟩ := hrest (C₁ / 2) hc₁
  have hc₂ : C₂ / 2 ∈ Set.Ioo (0 : ℝ) C₂ := ⟨half_pos hC₂, half_lt_self hC₂⟩
  refine ⟨C₁ / 2, C₂ / 2, half_pos hC₁, half_pos hC₂, fun δ hδ ↦ ?_⟩
  exact hmain (C₂ / 2) hc₂ (fun n ↦ (C₁ / 2) / √(n : ℝ)) (fun n ↦ (C₂ / 2) * (n : ℝ))
    (fun n ↦ ⟨le_rfl, div_le_div_of_nonneg_right hc₁.2.le (Real.sqrt_nonneg _)⟩)
    (fun n ↦ ⟨le_rfl, mul_le_mul_of_nonneg_right hc₂.2.le (Nat.cast_nonneg _)⟩)
    δ hδ

end TwoClusterGuarantee

/-! ### 2. Repaired Multi-Cluster Consistency Guarantee (`thm: AlgGuarantee2`) -/

section MultiClusterGuarantee

/-- Admissible parameter ranges `(ε_n, minPts_n)` for multi-cluster DBSPEC consistency under the
sharp non-proportional rows hypothesis `HasNonProportionalRows M.P`. -/
theorem rem_admissibleRange2_repaired {d k : ℕ} (M : MultiClusterModel d k)
    (hP : HasNonProportionalRows M.P) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0)
    (htop : ∀ j : Fin k, M.blockEigenvalues j ≠ 0 →
      M.blockEigenvalues j * M.toLatentSpaceModel.topEigenvalue ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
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
                  ∃ π : Equiv.Perm (Fin k),
                    ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤
                      δ * (n : ℝ)} := by
  obtain ⟨ε₀, hε₀_pos, h_disc⟩ := M.lem_discontinuity2_repaired hP hB h0 htop S
  have h_disc' : ∃ ε₀ : ℝ, 0 < ε₀ ∧ Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
      S.label n v ω ≠ S.label n w ω →
        ε₀ / √(n : ℝ) <
          ‖M.blockEigenData.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.blockEigenData.sampleEmbedding hB h0 n (S.Z n ω) w‖} := by
    refine ⟨ε₀, hε₀_pos, ?_⟩
    simpa only [MultiClusterModel.sampleEmbedding_def] using h_disc
  obtain ⟨C₁, hC₁, hrest⟩ :=
    M.blockEigenData.algGuarantee_admissibleRange hB h0 hfront h_sparsity S h_disc'
  refine ⟨C₁, hC₁, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, hmain⟩ := hrest c₁ hc₁
  refine ⟨C₂, hC₂, fun c₂ hc₂ ε_n minPts_n hε_mem hmin_mem δ hδ ↦ ?_⟩
  refine @Aas.mono _ _ S.prob S.instProb _ _
    (hmain c₂ hc₂ ε_n minPts_n hε_mem hmin_mem δ hδ)
    (Filter.Eventually.of_forall fun n ω ⟨hA, hex, hall⟩ ↦ ⟨hA, hex, fun P hP ↦ ?_⟩)
  obtain ⟨C, hC_inj, hC_mem, hC_small, hC_card, hC_err⟩ := hall P hP
  exact ⟨C, hC_inj, hC_mem, hC_small, hC_card, Equiv.refl (Fin k), hC_err⟩

/-- Repaired multi-cluster DBSPEC consistency guarantee (`main.tex`, Theorem `thm: AlgGuarantee2`)
under `HasNonProportionalRows M.P`. -/
theorem thm_algGuarantee2_repaired {d k : ℕ} (M : MultiClusterModel d k)
    (hP : HasNonProportionalRows M.P) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0)
    (htop : ∀ j : Fin k, M.blockEigenvalues j ≠ 0 →
      M.blockEigenvalues j * M.toLatentSpaceModel.topEigenvalue ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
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
              ∀ i, (((C (π i)).filter (fun v ↦ S.label n v ω ≠ i)).card : ℝ) ≤ δ * (n : ℝ)} := by
  obtain ⟨C₁, hC₁, hrest⟩ := rem_admissibleRange2_repaired M hP hB h0 hfront htop h_sparsity S
  have hc₁ : C₁ / 2 ∈ Set.Ioo (0 : ℝ) C₁ := ⟨half_pos hC₁, half_lt_self hC₁⟩
  obtain ⟨C₂, hC₂, hmain⟩ := hrest (C₁ / 2) hc₁
  have hc₂ : C₂ / 2 ∈ Set.Ioo (0 : ℝ) C₂ := ⟨half_pos hC₂, half_lt_self hC₂⟩
  refine ⟨C₁ / 2, C₂ / 2, half_pos hC₁, half_pos hC₂, fun δ hδ ↦ ?_⟩
  exact hmain (C₂ / 2) hc₂ (fun n ↦ (C₁ / 2) / √(n : ℝ)) (fun n ↦ (C₂ / 2) * (n : ℝ))
    (fun n ↦ ⟨le_rfl, div_le_div_of_nonneg_right hc₁.2.le (Real.sqrt_nonneg _)⟩)
    (fun n ↦ ⟨le_rfl, mul_le_mul_of_nonneg_right hc₂.2.le (Nat.cast_nonneg _)⟩)
    δ hδ

end MultiClusterGuarantee

end Papers.arxiv_2608_11321
