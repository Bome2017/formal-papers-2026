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

public import Papers.arxiv_2608_11321.SpectralConvergence
public import Papers.arxiv_2608_11321.DBSCAN
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Clustering Continuity, Discontinuity, and Sample Concentration Lemmas

Topological cover/connectivity lemmas on `M.X`, weak law of large numbers for eigenfunction
column normalizations and sample cluster-region indicators, and the spectral-embedding continuity
and discontinuity lemmas for Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering
with inhomogeneous latent geometry* (`arXiv:2608.11321v1`), Section 3.3 (`lem: continuity`,
`lem: discontinuity`) and Appendix A.3 (`lem: discontinuity2`):

* `LatentSpaceModel.exists_open_cover_diam_lt`, `exists_open_chain`: finite small-diameter open
  covers and connectivity chains on compact connected `M.X`.
* `BlockEigenData.aas_inv_norm_col_bounds`: asymptotically almost sure two-sided `O(n^{-1/2})`
  bounds for column normalization factors `Z_{p,n}`.
* `BlockEigenData.lem_continuity`, `MultiClusterModel.lem_continuity`,
  `TwoClusterModel.lem_continuity`: `a.a.s.` local continuity of limiting embeddings within each
  cluster (`lem: continuity`).
* `TwoClusterModel.lem_discontinuity` and `MultiClusterModel.lem_discontinuity2_repaired`:
  `a.a.s.` `ε₀ / √n` inter-cluster separation (`lem: discontinuity`, repaired
  `lem: discontinuity2` under `HasNonProportionalRows M.P`).

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Asymptotic Probability Helpers and Topological Covers -/

section Helpers

lemma aas_finset_iInter {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    (s : Finset ι) (E : ι → ∀ n, Set (Ω n))
    (hE_meas : ∀ i ∈ s, ∀ n, MeasurableSet (E i n))
    (hE_aas : ∀ i ∈ s, Aas P (E i)) :
    Aas P (fun n ↦ ⋂ i ∈ s, E i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      rw [aas_iff]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have := hP n
      exact probReal_univ.symm
  | @insert a t ha ih =>
      have h_eq : (fun n ↦ ⋂ i ∈ insert a t, E i n) =
          fun n ↦ E a n ∩ ⋂ i ∈ t, E i n := by
        ext n ω
        simp [Set.mem_iInter]
      rw [h_eq]
      have hEa := hE_aas a (Finset.mem_insert_self a t)
      have hEt := ih (fun i hi n ↦ hE_meas i (Finset.mem_insert_of_mem hi) n)
        (fun i hi ↦ hE_aas i (Finset.mem_insert_of_mem hi))
      have hmeas : ∀ n, MeasurableSet (⋂ i ∈ t, E i n) := fun n ↦
        MeasurableSet.biInter (Finset.countable_toSet t)
          fun i hi ↦ hE_meas i (Finset.mem_insert_of_mem hi) n
      exact @Aas.inter Ω _ P hP _ _ hEa hEt hmeas

lemma measurableSet_finset_forall {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    MeasurableSet {ω : Ω | ∀ i ∈ s, ω ∈ E i} := by
  have heq : {ω : Ω | ∀ i ∈ s, ω ∈ E i} = ⋂ i ∈ s, E i := by ext ω; simp
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet s) hE

lemma tendstoInProb_of_abs_sub_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    {f g : ∀ n, Ω n → ℝ} {L₁ L₂ : ℝ} (hf : TendstoInProb P f L₁)
    (hle : ∀ᶠ n in atTop, ∀ ω, |g n ω - L₂| ≤ |f n ω - L₁|) :
    TendstoInProb P g L₂ := by
  rw [tendstoInProb_iff] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf ε hε)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hle] with n hn
  have := hP n
  exact measureReal_mono fun ω hω ↦ hω.trans (hn ω)

end Helpers

section Topology

/-- Every compact nonempty latent space `M.X` admits a nonempty finite open cover of sets with
strictly bounded diameter `< δ`. -/
lemma LatentSpaceModel.exists_open_cover_diam_lt {d : ℕ} (M : LatentSpaceModel d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (U : Fin r → Set M.X),
      1 ≤ r ∧ (∀ j, IsOpen (U j)) ∧ (∀ j, (U j).Nonempty) ∧
      (⋃ j, U j) = Set.univ ∧ ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ := by
  have : CompactSpace M.X := M.compactSpace
  have : Nonempty M.X := M.nonempty
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover (fun x : M.X ↦ Metric.ball x (δ / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr
      ⟨x, Metric.mem_ball_self (half_pos hδ)⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := M.nonempty
    obtain ⟨a, haS, _⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ x₀))
    exact ⟨a, haS⟩
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, fun j ↦ Metric.ball (e.symm j).1 (δ / 2), Finset.one_le_card.mpr hS_ne,
    fun _ ↦ Metric.isOpen_ball, fun j ↦ ⟨(e.symm j).1, Metric.mem_ball_self (half_pos hδ)⟩,
    ?_, fun j x hx y hy ↦ ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ x))
    refine Set.mem_iUnion.mpr ⟨e ⟨a, haS⟩, ?_⟩
    simpa using hxa
  · rw [Metric.mem_ball] at hx hy
    calc dist x y ≤ dist x (e.symm j).1 + dist (e.symm j).1 y := dist_triangle _ _ _
      _ = dist x (e.symm j).1 + dist y (e.symm j).1 := by rw [dist_comm (e.symm j).1 y]
      _ < δ / 2 + δ / 2 := add_lt_add hx hy
      _ = δ := add_halves δ

/-- In a connected topological space covered by nonempty open sets `U j`, any two indices `j₀, j₁`
are joined by a finite chain of indices with nonempty pairwise intersections. -/
lemma exists_open_chain {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {r : ℕ}
    (U : Fin r → Set X) (hU_open : ∀ j, IsOpen (U j)) (hU_ne : ∀ j, (U j).Nonempty)
    (hU_cov : (⋃ j, U j) = Set.univ) (j₀ j₁ : Fin r) :
    ∃ (ℓ : ℕ) (g : Fin (ℓ + 1) → Fin r),
      g 0 = j₀ ∧ g (Fin.last ℓ) = j₁ ∧
      ∀ m : Fin ℓ, (U (g m.castSucc) ∩ U (g m.succ)).Nonempty := by
  classical
  let Reach : Fin r → Prop := fun j ↦ ∃ (ℓ : ℕ) (g : Fin (ℓ + 1) → Fin r),
    g 0 = j₀ ∧ g (Fin.last ℓ) = j ∧
    ∀ m : Fin ℓ, (U (g m.castSucc) ∩ U (g m.succ)).Nonempty
  have hR₀ : Reach j₀ := ⟨0, fun _ ↦ j₀, rfl, rfl, fun m ↦ Fin.elim0 m⟩
  have hstep : ∀ {i j : Fin r}, Reach i → (U i ∩ U j).Nonempty → Reach j := by
    rintro i j ⟨ℓ, g, hg0, hgl, hgstep⟩ hij
    let g' : Fin (ℓ + 2) → Fin r := fun t ↦ if h : t.1 < ℓ + 1 then g ⟨t.1, h⟩ else j
    have hg'_lt : ∀ t : Fin (ℓ + 1), g' t.castSucc = g t := fun t ↦ by
      dsimp only [g']
      split_ifs with h
      · rfl
      · exact (h t.isLt).elim
    have hg'_last : g' (Fin.last (ℓ + 1)) = j := by
      simp [g']
    refine ⟨ℓ + 1, g', ?_, hg'_last, fun m ↦ ?_⟩
    · simpa [Fin.castSucc_zero] using (hg'_lt 0).trans hg0
    · refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · rw [hg'_lt (Fin.last ℓ), hgl, Fin.succ_last, hg'_last]
        exact hij
      · rw [hg'_lt m'.castSucc, Fin.succ_castSucc, hg'_lt m'.succ]
        exact hgstep m'
  let V₁ : Set X := ⋃ j ∈ {j : Fin r | Reach j}, U j
  let V₂ : Set X := ⋃ j ∈ {j : Fin r | ¬ Reach j}, U j
  have hV₁_open : IsOpen V₁ := isOpen_biUnion fun j _ ↦ hU_open j
  have hV₂_open : IsOpen V₂ := isOpen_biUnion fun j _ ↦ hU_open j
  have hcov : Set.univ ⊆ V₁ ∪ V₂ := fun x _ ↦ by
    have hx : x ∈ ⋃ j, U j := hU_cov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    by_cases hRj : Reach j
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hRj, hj⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hRj, hj⟩)
  have hV₁_ne : (Set.univ ∩ V₁).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hU_ne j₀
    exact ⟨x₀, Set.mem_univ _, Set.mem_iUnion₂.mpr ⟨j₀, hR₀, hx₀⟩⟩
  have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨i, hRi, hxi⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨j, hRj, hxj⟩
    exact hRj (hstep hRi ⟨x, hxi, hxj⟩)
  have hV₂_empty : V₂ = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rcases isPreconnected_univ V₁ V₂ hV₁_open hV₂_open hcov hV₁_ne
      ⟨y, Set.mem_univ _, hy⟩ with ⟨z, _, hz₁, hz₂⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  obtain ⟨y₁, hy₁⟩ := hU_ne j₁
  by_contra hnot
  have hyV₂ : y₁ ∈ V₂ := Set.mem_iUnion₂.mpr ⟨j₁, hnot, hy₁⟩
  rw [hV₂_empty] at hyV₂
  exact hyV₂

end Topology

/-! ### 2. Column-Normalization WLLN and Continuity Lemma -/

namespace BlockEigenData

section NormWLLN

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

lemma tendstoInProb_sq_norm_col_div_n
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω)
    {p : Fin k × M.kernelEigenIdx} (hp : M.kernelEigenvalues p.2 ≠ 0) :
    TendstoInProb S.prob
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, D.contEigenfun p (S.Z n ω v) ^ 2) 1 := by
  let f : Fin 1 ↪ Fin k × M.kernelEigenIdx :=
    ⟨fun _ ↦ p, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hf_ker : ∀ j : Fin 1, M.kernelEigenvalues (f j).2 ≠ 0 := fun _ ↦ hp
  have hwlln := D.tendstoInProb_frobeniusNorm_evalGramMat S f hf_ker
  refine tendstoInProb_of_abs_sub_le S.instProb (L₁ := 0) (L₂ := 1) hwlln
    (Filter.Eventually.of_forall fun n ω ↦ ?_)
  have hgram_eq : D.evalGramMat f n (S.Z n ω) 0 0 =
      (n : ℝ)⁻¹ * ∑ v : Fin n, D.contEigenfun p (S.Z n ω v) ^ 2 := by
    rw [evalGramMat_apply]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ by rw [sq]; rfl
  rw [sub_zero, abs_of_nonneg (frobeniusNorm_nonneg _), ← hgram_eq]
  have hsq : |D.evalGramMat f n (S.Z n ω) 0 0 - 1| ^ 2 ≤
      frobeniusNorm (D.evalGramMat f n (S.Z n ω) - 1) ^ 2 := by
    rw [sq_abs, frobeniusNorm_sq, frobeniusNormSq_apply]
    simp
  exact (sq_le_sq₀ (abs_nonneg _) (frobeniusNorm_nonneg _)).mp hsq

private lemma measurableSet_inv_norm_col_bounds (p : Fin k × M.kernelEigenIdx) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    (S : BlockLatentSpaceSample M ρ hρ Ω) (n : ℕ) :
    MeasurableSet {ω : Ω n | 1 ≤ n ∧
      (WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
        EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
      1 / (2 * √(n : ℝ)) ≤
        ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖⁻¹ ∧
      ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
        EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)} := by
  by_cases hn : 1 ≤ n
  · let g : Ω n → ℝ := fun ω ↦ ∑ v : Fin n, D.contEigenfun p (S.Z n ω v) ^ 2
    have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun v _ ↦
      (((D.measurable_contEigenfun p).comp
        ((measurable_pi_apply v).comp (S.measurable_Z n)))).pow_const 2
    have hnorm_meas : Measurable fun ω : Ω n ↦
        ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖ := by
      have heq : (fun ω : Ω n ↦
            ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
              EuclideanSpace ℝ (Fin n))‖) = fun ω ↦ Real.sqrt (g ω) := by
        ext ω
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun v _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact hg_meas.sqrt
    have hset : {ω : Ω n | 1 ≤ n ∧
        (WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
        1 / (2 * √(n : ℝ)) ≤
          ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
            EuclideanSpace ℝ (Fin n))‖⁻¹ ∧
        ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)} =
        ({ω : Ω n | 0 < ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖} ∩
          {ω : Ω n | 1 / (2 * √(n : ℝ)) ≤
            ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
              EuclideanSpace ℝ (Fin n))‖⁻¹}) ∩
          {ω : Ω n | ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
            EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hn, true_and, norm_pos_iff, ne_eq,
        and_assoc]
    rw [hset]
    exact ((hnorm_meas measurableSet_Ioi).inter
      ((hnorm_meas.inv) measurableSet_Ici)).inter ((hnorm_meas.inv) measurableSet_Iic)
  · have hemp : {ω : Ω n | 1 ≤ n ∧
        (WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
        1 / (2 * √(n : ℝ)) ≤
          ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
            EuclideanSpace ℝ (Fin n))‖⁻¹ ∧
        ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)} = ∅ := by
      ext ω; simp [hn]
    rw [hemp]; exact MeasurableSet.empty

lemma aas_inv_norm_col_bounds {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω)
    (F : Finset (Fin k × M.kernelEigenIdx)) (hF : ∀ p ∈ F, M.kernelEigenvalues p.2 ≠ 0) :
    Aas S.prob fun n ↦ {ω : Ω n | 1 ≤ n ∧ ∀ p ∈ F,
      (WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
        EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
      1 / (2 * √(n : ℝ)) ≤
        ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
          EuclideanSpace ℝ (Fin n))‖⁻¹ ∧
      ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
        EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)} := by
  let E : (Fin k × M.kernelEigenIdx) → ∀ n, Set (Ω n) := fun p n ↦ {ω : Ω n | 1 ≤ n ∧
    (WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
      EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
    1 / (2 * √(n : ℝ)) ≤
      ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
        EuclideanSpace ℝ (Fin n))‖⁻¹ ∧
    ‖(WithLp.toLp 2 (fun v : Fin n ↦ D.contEigenfun p (S.Z n ω v)) :
      EuclideanSpace ℝ (Fin n))‖⁻¹ ≤ 2 / √(n : ℝ)}
  have hE_aas : ∀ p ∈ F, Aas S.prob (E p) := fun p hp ↦ by
    have := S.instProb
    have hprob := (tendstoInProb_iff.mp (D.tendstoInProb_sq_norm_col_div_n S (hF p hp)))
      (1 / 2 : ℝ) (by norm_num)
    refine Aas.of_compl_tendsto_zero (fun n ↦ D.measurableSet_inv_norm_col_bounds p S n) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := S.instProb n
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, hn, true_and] at hω ⊢
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun v ↦ D.contEigenfun p (S.Z n ω v)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hnorm_sq : ‖u‖ ^ 2 = ∑ v : Fin n, D.contEigenfun p (S.Z n ω v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
    have hlow : (n : ℝ) / 4 ≤ ‖u‖ ^ 2 := by
      have : 1 / 2 < (n : ℝ)⁻¹ * ‖u‖ ^ 2 := by rw [hnorm_sq]; linarith [hlt.1]
      have : (n : ℝ) / 2 < ‖u‖ ^ 2 := by
        calc (n : ℝ) / 2 = (n : ℝ) * (1 / 2) := by ring
          _ < (n : ℝ) * ((n : ℝ)⁻¹ * ‖u‖ ^ 2) := mul_lt_mul_of_pos_left this hn_pos
          _ = ‖u‖ ^ 2 := by field_simp [hn_pos.ne']
      linarith
    have hhigh : ‖u‖ ^ 2 ≤ 4 * (n : ℝ) := by
      have : (n : ℝ)⁻¹ * ‖u‖ ^ 2 < 3 / 2 := by rw [hnorm_sq]; linarith [hlt.2]
      have : ‖u‖ ^ 2 < 3 / 2 * (n : ℝ) := by
        calc ‖u‖ ^ 2 = (n : ℝ) * ((n : ℝ)⁻¹ * ‖u‖ ^ 2) := by field_simp [hn_pos.ne']
          _ < (n : ℝ) * (3 / 2) := mul_lt_mul_of_pos_left this hn_pos
          _ = 3 / 2 * (n : ℝ) := by ring
      linarith
    have hnorm_low : √(n : ℝ) / 2 ≤ ‖u‖ := by
      have hsq : (√(n : ℝ) / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num; exact hlow
      exact (sq_le_sq₀ (by positivity) (norm_nonneg u)).mp hsq
    have hnorm_high : ‖u‖ ≤ 2 * √(n : ℝ) := by
      have hsq : ‖u‖ ^ 2 ≤ (2 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num; exact hhigh
      exact (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp hsq
    have hnorm_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hnorm_low
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hnorm_pos
    have hinv_low : 1 / (2 * √(n : ℝ)) ≤ ‖u‖⁻¹ := by
      rw [one_div]; exact inv_anti₀ hnorm_pos hnorm_high
    have hinv_high : ‖u‖⁻¹ ≤ 2 / √(n : ℝ) := by
      rw [show (2 : ℝ) / √(n : ℝ) = (√(n : ℝ) / 2)⁻¹ by field_simp [hsqrt_pos.ne']]
      exact inv_anti₀ (by positivity) hnorm_low
    exact hω ⟨hu_ne, hinv_low, hinv_high⟩
  have h1 : Aas S.prob fun n ↦ {ω : Ω n | 1 ≤ n} := by
    rw [aas_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := S.instProb n
    simp [hn]
  have hcomb := @Aas.inter _ _ S.prob S.instProb _ _ h1
    (aas_finset_iInter S.instProb F E
      (fun p _ n ↦ D.measurableSet_inv_norm_col_bounds p S n) hE_aas)
    (fun n ↦ MeasurableSet.biInter (Finset.countable_toSet F)
      fun p _ ↦ D.measurableSet_inv_norm_col_bounds p S n)
  refine @Aas.mono _ _ S.prob S.instProb _ _ hcomb (Filter.Eventually.of_forall fun n ω hω ↦ ?_)
  rcases hω with ⟨hn1, hFω⟩
  refine ⟨hn1, fun p hp ↦ ?_⟩
  exact (Set.mem_iInter₂.mp hFω p hp).2

end NormWLLN

section Continuity

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

/-- Uniform `ε`-`δ` continuity of limiting spectral embeddings `D.sampleEmbedding` within each
cluster (`main.tex`, Lemma `lem: continuity`). -/
theorem lem_continuity {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
        dist (S.X_rv n v ω) (S.X_rv n w ω) < δ →
        S.label n v ω = S.label n w ω →
          ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w‖ < ε / √(n : ℝ)} := by
  intro ε hε
  have : CompactSpace M.X := M.compactSpace
  let m := M.spectralCount B
  let Mv : ℝ := (∑ j : Fin m, ∑ s : Fin k, |D.v (D.eigPairIdx hB h0 j).1.1 s|) + 1
  have hMv_pos : 0 < Mv := by positivity
  let η : ℝ := ε / (2 * Mv * √((m : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have huc : ∀ j : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ x y : M.X, dist x y < δ →
      |M.contRep (M.kernelEigenvalues (D.eigPairIdx hB h0 j).1.2)
          (M.kernelEigenbasis (D.eigPairIdx hB h0 j).1.2) x -
        M.contRep (M.kernelEigenvalues (D.eigPairIdx hB h0 j).1.2)
          (M.kernelEigenbasis (D.eigPairIdx hB h0 j).1.2) y| < η := fun j ↦ by
    have hcont : Continuous fun x : M.X ↦
        M.contRep (M.kernelEigenvalues (D.eigPairIdx hB h0 j).1.2)
          (M.kernelEigenbasis (D.eigPairIdx hB h0 j).1.2) x :=
      M.continuous_contRep _ _
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hcont) η hη_pos
    exact ⟨δ, hδ, fun x y hxy ↦ by simpa [Real.dist_eq] using hdist hxy⟩
  choose δj hδj_pos hδj_bd using huc
  let δ : ℝ := if hm : m = 0 then 1 else
    (Finset.univ : Finset (Fin m)).inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
      (Nat.pos_of_ne_zero hm))) δj
  have hδ_pos : 0 < δ := by
    by_cases hm : m = 0
    · simp [δ, hm]
    · simp only [δ, hm, ↓reduceDIte, Finset.lt_inf'_iff]
      intro j _; exact hδj_pos j
  have hδ_le : ∀ j : Fin m, δ ≤ δj j := fun j ↦ by
    have hm : m ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos j)
    simp only [δ, hm, ↓reduceDIte]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  let F : Finset (Fin k × M.kernelEigenIdx) := D.eigPairFinset h0
  have hF_ker : ∀ p ∈ F, M.kernelEigenvalues p.2 ≠ 0 := fun p hp ↦ by
    rw [mem_eigPairFinset] at hp
    intro hker0
    have heig0 : D.eigPair p = 0 := by simp [hker0]
    exact h0 (subset_closure (heig0 ▸ hp))
  have haas := D.aas_inv_norm_col_bounds S F hF_ker
  refine ⟨δ, hδ_pos, @Aas.mono _ _ S.prob S.instProb _ _ haas
    (Filter.Eventually.of_forall fun n ω ⟨hn1, hbounds⟩ v w hdist hlab ↦ ?_)⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_lt : ‖D.sampleEmbedding hB h0 n (S.Z n ω) v -
      D.sampleEmbedding hB h0 n (S.Z n ω) w‖ ^ 2 < (ε / √(n : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin m,
        ‖(D.sampleEmbedding hB h0 n (S.Z n ω) v -
          D.sampleEmbedding hB h0 n (S.Z n ω) w) j‖ ^ 2 ≤
          (ε / (√(n : ℝ) * √((m : ℝ) + 1))) ^ 2 := fun j ↦ by
      let p := (D.eigPairIdx hB h0 j).1
      have hpF : p ∈ F := (D.mem_eigPairFinset h0).mpr (D.eigPairIdx_mem hB h0 j)
      obtain ⟨hu_ne, _, hu_hi⟩ := hbounds p hpF
      let u : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun r : Fin n ↦ D.contEigenfun p (S.Z n ω r)
      have hsub_eq :
          (D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w) j =
          ‖u‖⁻¹ * D.v p.1 (S.label n v ω) *
            (M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) (S.X_rv n v ω) -
              M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) (S.X_rv n w ω)) := by
        simp only [PiLp.sub_apply, sampleEmbedding_apply, sampleEigenMat_apply,
          sampleEigenCol_apply]
        change (unitNormCol u) v - (unitNormCol u) w = _
        rw [unitNormCol_of_ne_zero hu_ne]
        simp only [PiLp.smul_apply, smul_eq_mul, u, contEigenfun_apply, S.Z_apply]
        rw [hlab]; ring
      have hv_le : |D.v p.1 (S.label n v ω)| ≤ Mv := by
        have h1 : |D.v p.1 (S.label n v ω)| ≤ ∑ s : Fin k, |D.v p.1 s| :=
          Finset.single_le_sum (f := fun s : Fin k ↦ |D.v p.1 s|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
        have h2 : (∑ s : Fin k, |D.v p.1 s|) ≤ ∑ i : Fin m, ∑ s : Fin k,
            |D.v (D.eigPairIdx hB h0 i).1.1 s| :=
          Finset.single_le_sum (f := fun i : Fin m ↦ ∑ s : Fin k,
              |D.v (D.eigPairIdx hB h0 i).1.1 s|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        linarith
      have hdiff_lt := hδj_bd j (S.X_rv n v ω) (S.X_rv n w ω) (hdist.trans_le (hδ_le j))
      rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
      have habs_le : ‖u‖⁻¹ * |D.v p.1 (S.label n v ω)| *
          |M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) (S.X_rv n v ω) -
            M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) (S.X_rv n w ω)| ≤
          (2 / √(n : ℝ)) * Mv * η :=
        mul_le_mul (mul_le_mul hu_hi hv_le (abs_nonneg _) (by positivity)) hdiff_lt.le
          (abs_nonneg _) (by positivity)
      have hcalc : (2 / √(n : ℝ)) * Mv * η = ε / (√(n : ℝ) * √((m : ℝ) + 1)) := by
        simp only [η]
        field_simp [hsqrt_pos.ne', hMv_pos.ne', (show √((m : ℝ) + 1) ≠ 0 by positivity)]
      exact pow_le_pow_left₀ (by positivity) (habs_le.trans_eq hcalc) 2
    calc ∑ j : Fin m, ‖(D.sampleEmbedding hB h0 n (S.Z n ω) v -
            D.sampleEmbedding hB h0 n (S.Z n ω) w) j‖ ^ 2
        ≤ ∑ _ : Fin m, (ε / (√(n : ℝ) * √((m : ℝ) + 1))) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ((m : ℝ) / ((m : ℝ) + 1)) * (ε / √(n : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
            Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
            div_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
      _ < 1 * (ε / √(n : ℝ)) ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos (div_pos hε hsqrt_pos))
          rw [div_lt_one (by positivity)]; linarith
      _ = (ε / √(n : ℝ)) ^ 2 := one_mul _
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq_lt

end Continuity

end BlockEigenData

section ModelContinuity

/-- Multi-cluster continuity lemma (`main.tex`, Lemma `lem: continuity`). -/
theorem MultiClusterModel.lem_continuity {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
        dist (S.X_rv n v ω) (S.X_rv n w ω) < δ →
        S.label n v ω = S.label n w ω →
          ‖M.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.sampleEmbedding hB h0 n (S.Z n ω) w‖ < ε / √(n : ℝ)} := by
  simpa only [MultiClusterModel.sampleEmbedding_def] using
    M.blockEigenData.lem_continuity hB h0 S

/-- Two-cluster continuity lemma (`main.tex`, Lemma `lem: continuity`). -/
theorem TwoClusterModel.lem_continuity {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
        dist (S.X_rv n v ω) (S.X_rv n w ω) < δ →
        S.label n v ω = S.label n w ω →
          ‖M.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.sampleEmbedding hB h0 n (S.Z n ω) w‖ < ε / √(n : ℝ)} := by
  simpa only [TwoClusterModel.sampleEmbedding_def] using
    M.blockEigenData.lem_continuity hB h0 S

end ModelContinuity

/-! ### 3. Top Eigenfunction Sign and Inter-Cluster Discontinuity Lemmas -/

section Discontinuity

lemma LatentSpaceModel.contRep_kernelEigenbasis_eq_pm_topEigenfunCont {d : ℕ}
    (M : LatentSpaceModel d) {i : M.kernelEigenIdx}
    (hi : M.kernelEigenvalues i = M.topEigenvalue) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ x : M.X, M.contRep (M.kernelEigenvalues i) (M.kernelEigenbasis i) x =
        sgn * M.topEigenfunCont x := by
  have : M.μ.IsOpenPosMeasure := M.hμ_openPos
  obtain ⟨t, ht⟩ := M.topEigenvalue_simple (hi ▸ M.kernelOp_kernelEigenbasis i)
  have ht_abs : |t| = 1 := by
    have hnorm := M.kernelEigenbasis.orthonormal.1 i
    rw [ht, norm_smul, M.norm_topEigenfun, mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm
  refine ⟨t, abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht_abs, fun x ↦ ?_⟩
  let f₁ : M.X → ℝ := M.contRep (M.kernelEigenvalues i) (M.kernelEigenbasis i)
  let f₂ : M.X → ℝ := fun y ↦ t * M.topEigenfunCont y
  have hf₁_cont : Continuous f₁ := M.continuous_contRep _ _
  have hf₂_cont : Continuous f₂ := continuous_const.mul M.topEigenfunCont.continuous
  have hae : f₁ =ᵐ[M.μ] f₂ := by
    have hcoe : (M.kernelEigenbasis i : M.X → ℝ) =ᵐ[M.μ]
        fun y ↦ t * (M.topEigenfun : M.X → ℝ) y := by
      filter_upwards [Lp.coeFn_smul t M.topEigenfun] with y hy
      rw [ht]; exact hy
    filter_upwards [M.contRep_ae_eq (hi ▸ M.topEigenvalue_pos.ne')
        (M.kernelOp_kernelEigenbasis i), hcoe, M.topEigenfunCont_ae_eq] with y hy1 hy2 hy3
    dsimp only [f₁, f₂]
    rw [hy1, hy2, ← hy3]
  by_contra hne
  have hopen : IsOpen {y : M.X | f₁ y ≠ f₂ y} := isClosed_eq hf₁_cont hf₂_cont |>.isOpen_compl
  have hpos : 0 < M.μ {y : M.X | f₁ y ≠ f₂ y} := hopen.measure_pos M.μ ⟨x, hne⟩
  exact hpos.ne' (ae_iff.mp hae)

/-- Two-cluster inter-cluster separation lemma (`main.tex`, Lemma `lem: discontinuity`): if
`(a - b) κ_* / 2 ∈ B`, then there exists `ε₀ > 0` such that `a.a.s.` `‖V_v - V_w‖ > ε₀ / √n`
whenever `σ_v ≠ σ_w`. -/
theorem TwoClusterModel.lem_discontinuity {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (htop : (M.a - M.b) * M.toMultiCluster.toLatentSpaceModel.topEigenvalue / 2 ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
        S.label n v ω ≠ S.label n w ω →
          ε₀ / √(n : ℝ) <
            ‖M.sampleEmbedding hB h0 n (S.Z n ω) v -
              M.sampleEmbedding hB h0 n (S.Z n ω) w‖} := by
  obtain ⟨i_top, hi_top, _⟩ :=
    M.toMultiCluster.toLatentSpaceModel.existsUnique_kernelEigenIdx_topEigenvalue
  obtain ⟨sgn, hsgn, hcont_eq⟩ :=
    M.toMultiCluster.toLatentSpaceModel.contRep_kernelEigenbasis_eq_pm_topEigenfunCont hi_top
  obtain ⟨c, hc_pos, hc_lt⟩ := M.toMultiCluster.toLatentSpaceModel.exists_pos_lt_topEigenfunCont
  let p : Fin 2 × M.toMultiCluster.kernelEigenIdx := (1, i_top)
  have hpB : M.blockEigenData.eigPair p ∈ B := by
    rw [BlockEigenData.eigPair_apply, M.blockEigenData_τ_one, hi_top]
    rwa [show (M.a - M.b) / 2 * M.toMultiCluster.toLatentSpaceModel.topEigenvalue =
      (M.a - M.b) * M.toMultiCluster.toLatentSpaceModel.topEigenvalue / 2 by ring]
  let j_top : Fin (M.toMultiCluster.spectralCount B) :=
    (M.blockEigenData.eigPairIdx hB h0).symm ⟨p, hpB⟩
  have hj_top : (M.blockEigenData.eigPairIdx hB h0 j_top).1 = p := by
    simp [j_top]
  have hp_ker : M.toMultiCluster.kernelEigenvalues p.2 ≠ 0 :=
    hi_top ▸ M.toMultiCluster.toLatentSpaceModel.topEigenvalue_pos.ne'
  have haas := M.blockEigenData.aas_inv_norm_col_bounds S {p} (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; exact hq ▸ hp_ker)
  refine ⟨c, hc_pos, @Aas.mono _ _ S.prob S.instProb _ _ haas
    (Filter.Eventually.of_forall fun n ω ⟨hn1, hbounds⟩ v w hne ↦ ?_)⟩
  obtain ⟨hu_ne, hu_lo, _⟩ := hbounds p (Finset.mem_singleton_self p)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun r : Fin n ↦ M.blockEigenData.contEigenfun p (S.Z n ω r)
  have hdiff_eq :
      M.blockEigenData.contEigenfun p (S.Z n ω v) -
        M.blockEigenData.contEigenfun p (S.Z n ω w) =
      (if S.label n v ω = 0 then (1 : ℝ) else -1) * sgn *
        (M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) +
          M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω)) := by
    simp only [S.Z_apply, p]
    rw [M.blockEigenData_contEigenfun_one i_top (S.X_rv n v ω) (S.label n v ω),
      M.blockEigenData_contEigenfun_one i_top (S.X_rv n w ω) (S.label n w ω),
      hcont_eq (S.X_rv n v ω), hcont_eq (S.X_rv n w ω)]
    have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s ↦ by fin_cases s <;> simp
    rcases hfin2 (S.label n v ω) with hv | hv <;> rcases hfin2 (S.label n w ω) with hw | hw
    · exact (hne (hv.trans hw.symm)).elim
    · simp [hv, hw]; ring
    · simp [hv, hw]; ring
    · exact (hne (hv.trans hw.symm)).elim
  have hcoord : c / √(n : ℝ) <
      ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
        M.sampleEmbedding hB h0 n (S.Z n ω) w) j_top‖ := by
    simp only [PiLp.sub_apply, sampleEmbedding_apply, BlockEigenData.sampleEmbedding_apply,
      BlockEigenData.sampleEigenMat_apply, hj_top, BlockEigenData.sampleEigenCol_apply]
    change c / √(n : ℝ) < ‖(unitNormCol u) v - (unitNormCol u) w‖
    rw [unitNormCol_of_ne_zero hu_ne]
    simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), hdiff_eq,
      abs_mul, abs_mul]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
    have hif_abs : |if S.label n v ω = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp
    have hpos_sum : 2 * c <
        M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) +
          M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) := by
      linarith [hc_lt (S.X_rv n v ω), hc_lt (S.X_rv n w ω)]
    have hpos_sum2 : 0 <
        M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) +
          M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) :=
      lt_trans (by positivity) hpos_sum
    rw [hif_abs, hsgn_abs, one_mul, one_mul, abs_of_pos hpos_sum2]
    calc c / √(n : ℝ) = (1 / (2 * √(n : ℝ))) * (2 * c) := by
          field_simp [hsqrt_pos.ne']
      _ < (1 / (2 * √(n : ℝ))) *
            (M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) +
              M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω)) :=
          mul_lt_mul_of_pos_left hpos_sum (by positivity)
      _ ≤ ‖u‖⁻¹ * (M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) +
          M.toMultiCluster.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω)) :=
          mul_le_mul_of_nonneg_right hu_lo hpos_sum2.le
  have hle_norm : ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
      M.sampleEmbedding hB h0 n (S.Z n ω) w) j_top‖ ≤
      ‖M.sampleEmbedding hB h0 n (S.Z n ω) v - M.sampleEmbedding hB h0 n (S.Z n ω) w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum
      (f := fun j : Fin (M.toMultiCluster.spectralCount B) ↦
        ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
          M.sampleEmbedding hB h0 n (S.Z n ω) w) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j_top)
  exact hcoord.trans_le hle_norm

/-- Repaired multi-cluster inter-cluster separation lemma (`lem: discontinuity2` in `main.tex`)
under `HasNonProportionalRows M.P`. -/
theorem MultiClusterModel.lem_discontinuity2_repaired {d k : ℕ} (M : MultiClusterModel d k)
    (hP : HasNonProportionalRows M.P) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B)
    (htop : ∀ j : Fin k, M.blockEigenvalues j ≠ 0 →
      M.blockEigenvalues j * M.toLatentSpaceModel.topEigenvalue ∈ B)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      Aas S.prob fun n ↦ {ω : Ω n | ∀ v w : Fin n,
        S.label n v ω ≠ S.label n w ω →
          ε₀ / √(n : ℝ) <
            ‖M.sampleEmbedding hB h0 n (S.Z n ω) v -
              M.sampleEmbedding hB h0 n (S.Z n ω) w‖} := by
  classical
  obtain ⟨i_top, hi_top, _⟩ := M.toLatentSpaceModel.existsUnique_kernelEigenIdx_topEigenvalue
  obtain ⟨sgn, hsgn, hcont_eq⟩ :=
    M.toLatentSpaceModel.contRep_kernelEigenbasis_eq_pm_topEigenfunCont hi_top
  obtain ⟨c, hc_pos, hc_lt⟩ := M.toLatentSpaceModel.exists_pos_lt_topEigenfunCont
  let C_hi : ℝ := M.toLatentSpaceModel.topEigenvalue⁻¹
  have hc_hi : ∀ x : M.X, M.toLatentSpaceModel.topEigenfunCont x ≤ C_hi := fun x ↦ by
    have h1 := M.toLatentSpaceModel.abs_contRep_le M.toLatentSpaceModel.topEigenvalue
      M.toLatentSpaceModel.topEigenfun x
    rw [M.toLatentSpaceModel.norm_topEigenfun, mul_one,
      abs_of_pos M.toLatentSpaceModel.topEigenvalue_pos] at h1
    exact (le_abs_self _).trans (by simpa [LatentSpaceModel.topEigenfunCont_apply] using h1)
  have hcC : c ≤ C_hi := by
    obtain ⟨x₀⟩ := M.toLatentSpaceModel.nonempty
    exact (hc_lt x₀).le.trans (hc_hi x₀)
  obtain ⟨η, hη_pos, hsep⟩ :=
    M.exists_compact_ray_sep (hasNonProportionalRows_iff.mp hP) hc_pos hcC
  let J : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ M.blockEigenvalues j ≠ 0
  let F : Finset (Fin k × M.kernelEigenIdx) := J.map
    ⟨fun j ↦ (j, i_top), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hF_ker : ∀ p ∈ F, M.kernelEigenvalues p.2 ≠ 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨j, _, rfl⟩
    exact hi_top ▸ M.toLatentSpaceModel.topEigenvalue_pos.ne'
  have hJ_mem : ∀ j ∈ J, M.blockEigenData.eigPair (j, i_top) ∈ B := fun j hj ↦ by
    rw [BlockEigenData.eigPair_apply, M.blockEigenData_τ, hi_top]
    exact htop j (Finset.mem_filter.mp hj).2
  let idx : {j // j ∈ J} → Fin (M.spectralCount B) := fun j ↦
    (M.blockEigenData.eigPairIdx hB h0).symm ⟨(j.1, i_top), hJ_mem j.1 j.2⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
    have heq := (M.blockEigenData.eigPairIdx hB h0).symm.injective h
    exact Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).1
  have hidx_val : ∀ j : {j // j ∈ J},
      (M.blockEigenData.eigPairIdx hB h0 (idx j)).1 = (j.1, i_top) := fun j ↦ by
    simp [idx]
  have haas := M.blockEigenData.aas_inv_norm_col_bounds S F hF_ker
  refine ⟨η / 4, by positivity, @Aas.mono _ _ S.prob S.instProb _ _ haas
    (Filter.Eventually.of_forall fun n ω ⟨hn1, hbounds⟩ v w hne ↦ ?_)⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge : (η / (2 * √(n : ℝ))) ^ 2 ≤
      ‖M.sampleEmbedding hB h0 n (S.Z n ω) v - M.sampleEmbedding hB h0 n (S.Z n ω) w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : {j // j ∈ J},
        (1 / (4 * (n : ℝ))) *
          (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
              M.blockRightEigenvec j.1 (S.label n v ω) -
            M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
              M.blockRightEigenvec j.1 (S.label n w ω)) ^ 2 ≤
          ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.sampleEmbedding hB h0 n (S.Z n ω) w) (idx j)‖ ^ 2 := fun j ↦ by
      have hpF : (j.1, i_top) ∈ F := Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩
      obtain ⟨hu_ne, hu_lo, _⟩ := hbounds (j.1, i_top) hpF
      let u : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun r : Fin n ↦ M.blockEigenData.contEigenfun (j.1, i_top) (S.Z n ω r)
      have hsub_eq :
          (M.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.sampleEmbedding hB h0 n (S.Z n ω) w) (idx j) =
          ‖u‖⁻¹ * sgn *
            (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
                M.blockRightEigenvec j.1 (S.label n v ω) -
              M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
                M.blockRightEigenvec j.1 (S.label n w ω)) := by
        simp only [PiLp.sub_apply, sampleEmbedding_apply, BlockEigenData.sampleEmbedding_apply,
          BlockEigenData.sampleEigenMat_apply, hidx_val, BlockEigenData.sampleEigenCol_apply]
        change (unitNormCol u) v - (unitNormCol u) w = _
        rw [unitNormCol_of_ne_zero hu_ne]
        simp only [PiLp.smul_apply, smul_eq_mul, u, BlockEigenData.contEigenfun_apply, S.Z_apply,
          M.blockEigenData_v, hcont_eq]
        ring
      have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hinv_sq : 1 / (4 * (n : ℝ)) ≤ (‖u‖⁻¹) ^ 2 := by
        have hsq : (1 / (2 * √(n : ℝ))) ^ 2 ≤ (‖u‖⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hu_lo 2
        refine le_trans (le_of_eq ?_) hsq
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [Real.norm_eq_abs, sq_abs, hsub_eq, mul_pow, mul_pow, hsgn_sq, mul_one]
      exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
    have hsum_idx :
        ∑ j : {j // j ∈ J},
          ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
            M.sampleEmbedding hB h0 n (S.Z n ω) w) (idx j)‖ ^ 2 ≤
          ∑ l : Fin (M.spectralCount B),
            ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
              M.sampleEmbedding hB h0 n (S.Z n ω) w) l‖ ^ 2 := by
      let fsum : Fin (M.spectralCount B) → ℝ := fun l ↦
        ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
          M.sampleEmbedding hB h0 n (S.Z n ω) w) l‖ ^ 2
      change ∑ j : {j // j ∈ J}, fsum (idx j) ≤ ∑ l : Fin (M.spectralCount B), fsum l
      rw [← Finset.sum_image (f := fsum) (g := idx) (fun _ _ _ _ h ↦ hidx_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsep_vw := hsep (S.label n v ω) (S.label n w ω) hne
      (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω))
      ⟨(hc_lt _).le, hc_hi _⟩
      (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω))
      ⟨(hc_lt _).le, hc_hi _⟩
    have hsep_sq : η ^ 2 ≤
        ∑ j ∈ J, (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
            M.blockRightEigenvec j (S.label n v ω) -
          M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
            M.blockRightEigenvec j (S.label n w ω)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hη_pos.le hsep_vw 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    calc (η / (2 * √(n : ℝ))) ^ 2 = (1 / (4 * (n : ℝ))) * η ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      _ ≤ (1 / (4 * (n : ℝ))) * ∑ j ∈ J,
            (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
                M.blockRightEigenvec j (S.label n v ω) -
              M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
                M.blockRightEigenvec j (S.label n w ω)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsep_sq (by positivity)
      _ = ∑ j : {j // j ∈ J}, (1 / (4 * (n : ℝ))) *
            (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
                M.blockRightEigenvec j.1 (S.label n v ω) -
              M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
                M.blockRightEigenvec j.1 (S.label n w ω)) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          exact (Finset.sum_coe_sort J (fun j ↦
            (M.toLatentSpaceModel.topEigenfunCont (S.X_rv n v ω) *
                M.blockRightEigenvec j (S.label n v ω) -
              M.toLatentSpaceModel.topEigenfunCont (S.X_rv n w ω) *
                M.blockRightEigenvec j (S.label n w ω)) ^ 2)).symm
      _ ≤ ∑ j : {j // j ∈ J},
            ‖(M.sampleEmbedding hB h0 n (S.Z n ω) v -
              M.sampleEmbedding hB h0 n (S.Z n ω) w) (idx j)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ ≤ _ := hsum_idx
  have hge : η / (2 * √(n : ℝ)) ≤
      ‖M.sampleEmbedding hB h0 n (S.Z n ω) v - M.sampleEmbedding hB h0 n (S.Z n ω) w‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge
  have hlt : (η / 4) / √(n : ℝ) < η / (2 * √(n : ℝ)) := by
    rw [div_div]; exact div_lt_div_of_pos_left hη_pos (by positivity) (by linarith)
  exact hlt.trans_le hge

end Discontinuity

end Papers.arxiv_2608_11321
