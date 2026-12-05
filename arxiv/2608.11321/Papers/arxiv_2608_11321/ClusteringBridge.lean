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

public import Papers.arxiv_2608_11321.ClusteringGoodIndices

/-!
# Deterministic DBSCAN Core, Connectivity, and Separation Bridge

Deterministic realization-level DBSCAN lemmas transferring spectral continuity, inter-cluster
separation, and `goodIndices` bounds to core points, intra-cluster density connectivity,
inter-cluster non-connectivity, and full cluster recovery for Avrachenkov, Sibemberg, and
Van Werde, *Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Section 5.2 (`lem: GoodCore`, `lem: DenseConnected`, `lem: NotDense`, `thm: AlgGuarantee`):

* `lem_goodCore_at`: every vertex in `I_good` is a DBSCAN core point.
* `lem_denseConnected_at`: vertices in `I_good` sharing a label are density connected.
* `lem_notDense_at`: vertices in `I_good` with distinct labels are not density connected.
* `algGuarantee_at`: full deterministic cluster size and misclassification error guarantees.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

section DeterministicEngine

private lemma card_inter_ge_sub_compl {n : ℕ} (I_good A : Finset (Fin n)) :
    (A.card : ℝ) - ((Finset.univ \ I_good).card : ℝ) ≤ ((I_good ∩ A).card : ℝ) := by
  have hsub : A ⊆ (I_good ∩ A) ∪ (Finset.univ \ I_good) := fun v hv ↦ by
    by_cases hv' : v ∈ I_good <;> simp [hv, hv']
  have hcard : A.card ≤ (I_good ∩ A).card + (Finset.univ \ I_good).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hreal : (A.card : ℝ) ≤ ((I_good ∩ A).card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma norm_Vhat_sub_le_eps {n m r : ℕ} {X_typ : Type*} [PseudoMetricSpace X_typ]
    {X_v : Fin n → X_typ} {σ : Fin n → Fin r}
    {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {c₁ γ δ_cont ε : ℝ} (hn : 1 ≤ n) (hγ_c₁ : γ ≤ c₁ / 4) (hε_lo : c₁ / √(n : ℝ) ≤ ε)
    (hcont : ∀ v w : Fin n, dist (X_v v) (X_v w) < δ_cont → σ v = σ w →
      ‖V v - V w‖ < (c₁ / 2) / √(n : ℝ))
    {v w : Fin n} (hv : v ∈ goodIndices V_hat V O γ) (hw : w ∈ goodIndices V_hat V O γ)
    (hdist : dist (X_v v) (X_v w) < δ_cont) (hlab : σ v = σ w) :
    ‖V_hat v - V_hat w‖ ≤ ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hv_bd := mem_goodIndices.mp hv
  have hw_bd := mem_goodIndices.mp hw
  have hV_bd := hcont v w hdist hlab
  have hlt : ‖V_hat v - V_hat w‖ < ε := by
    calc ‖V_hat v - V_hat w‖
        = ‖orthoRowMap O (V_hat v) - orthoRowMap O (V_hat w)‖ :=
          (norm_orthoRowMap_sub hO (V_hat v) (V_hat w)).symm
      _ = ‖(orthoRowMap O (V_hat v) - V v) + (V v - V w) +
            (V w - orthoRowMap O (V_hat w))‖ := by
          congr 1; abel
      _ ≤ ‖(orthoRowMap O (V_hat v) - V v) + (V v - V w)‖ +
            ‖V w - orthoRowMap O (V_hat w)‖ := norm_add_le _ _
      _ ≤ (‖orthoRowMap O (V_hat v) - V v‖ + ‖V v - V w‖) +
            ‖orthoRowMap O (V_hat w) - V w‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_sub_rev]
      _ < (γ / √(n : ℝ) + (c₁ / 2) / √(n : ℝ)) + γ / √(n : ℝ) := by linarith
      _ = (2 * γ + c₁ / 2) / √(n : ℝ) := by ring
      _ ≤ c₁ / √(n : ℝ) := by
          refine div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
      _ ≤ ε := hε_lo
  exact hlt.le

/-- Deterministic core-point lemma (`main.tex`, Lemma `lem: GoodCore`). -/
lemma lem_goodCore_at {d k n m r : ℕ} (M : MultiClusterModel d k) (hn : 1 ≤ n)
    {X_v : Fin n → M.X} {σ : Fin n → Fin k}
    {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {c₁ ε minPts C₂ γ δ_cont η_bad : ℝ} (hγ_c₁ : γ ≤ c₁ / 4)
    (hε_lo : c₁ / √(n : ℝ) ≤ ε) (hminPts_hi : minPts ≤ C₂ * (n : ℝ))
    (hcont : ∀ v w : Fin n, dist (X_v v) (X_v w) < δ_cont → σ v = σ w →
      ‖V v - V w‖ < (c₁ / 2) / √(n : ℝ))
    (U : Fin r → Set M.X) (hU_cov : (⋃ j, U j) = Set.univ)
    (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hIgood_bad : ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) ≤ η_bad * (n : ℝ))
    (hU_count : ∀ (j : Fin r) (s : Fin k), C₂ * (n : ℝ) + η_bad * (n : ℝ) ≤
      ((clusterRegionSet X_v σ (U j) s).card : ℝ)) :
    ∀ w ∈ goodIndices V_hat V O γ, IsCorePoint V_hat ε minPts w := by
  classical
  intro w hw
  have hwU : X_v w ∈ ⋃ j, U j := hU_cov.symm ▸ Set.mem_univ _
  rcases Set.mem_iUnion.mp hwU with ⟨j, hj⟩
  let A : Finset (Fin n) := clusterRegionSet X_v σ (U j) (σ w)
  have hsub : goodIndices V_hat V O γ ∩ A ⊆ epsNeighborhood V_hat ε w := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv_good, hvA⟩
    rcases mem_clusterRegionSet.mp hvA with ⟨hvU, hlab⟩
    rw [mem_epsNeighborhood]
    exact norm_Vhat_sub_le_eps hO hn hγ_c₁ hε_lo hcont hw hv_good
      (hU_diam j _ hj _ hvU) hlab.symm
  have hcard : C₂ * (n : ℝ) ≤ ((epsNeighborhood V_hat ε w).card : ℝ) := by
    have h1 := card_inter_ge_sub_compl (goodIndices V_hat V O γ) A
    have h2 : ((goodIndices V_hat V O γ ∩ A).card : ℝ) ≤
        ((epsNeighborhood V_hat ε w).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h3 := hU_count j (σ w)
    linarith
  rw [isCorePoint_iff]
  exact hminPts_hi.trans hcard

/-- Deterministic intra-cluster density-connectivity lemma
(`main.tex`, Lemma `lem: DenseConnected`). -/
lemma lem_denseConnected_at {d k n m r : ℕ} (M : MultiClusterModel d k) (hn : 1 ≤ n)
    {X_v : Fin n → M.X} {σ : Fin n → Fin k}
    {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {c₁ ε minPts γ δ_cont : ℝ} (hc₁_pos : 0 < c₁) (hγ_c₁ : γ ≤ c₁ / 4)
    (hε_lo : c₁ / √(n : ℝ) ≤ ε)
    (hcont : ∀ v w : Fin n, dist (X_v v) (X_v w) < δ_cont → σ v = σ w →
      ‖V v - V w‖ < (c₁ / 2) / √(n : ℝ))
    (U : Fin r → Set M.X) (hU_open : ∀ j, IsOpen (U j)) (hU_ne : ∀ j, (U j).Nonempty)
    (hU_cov : (⋃ j, U j) = Set.univ) (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hcore : ∀ w ∈ goodIndices V_hat V O γ, IsCorePoint V_hat ε minPts w)
    (hUU_ne : ∀ (j j' : Fin r) (s : Fin k), (U j ∩ U j').Nonempty →
      ∃ v ∈ goodIndices V_hat V O γ, X_v v ∈ U j ∩ U j' ∧ σ v = s)
    {s : Fin k} {w₁ w₂ : Fin n}
    (hw₁ : w₁ ∈ goodIndices V_hat V O γ) (hs₁ : σ w₁ = s)
    (hw₂ : w₂ ∈ goodIndices V_hat V O γ) (hs₂ : σ w₂ = s) :
    DensityConnected V_hat ε minPts w₁ w₂ := by
  have : ConnectedSpace M.X := M.toLatentSpaceModel.connectedSpace
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε_lo
  rw [densityConnected_core_iff_chain hε_nn (hcore w₁ hw₁) (hcore w₂ hw₂)]
  have hw₁U : X_v w₁ ∈ ⋃ j, U j := hU_cov.symm ▸ Set.mem_univ _
  have hw₂U : X_v w₂ ∈ ⋃ j, U j := hU_cov.symm ▸ Set.mem_univ _
  rcases Set.mem_iUnion.mp hw₁U with ⟨j₀, hj₀⟩
  rcases Set.mem_iUnion.mp hw₂U with ⟨j₁, hj₁⟩
  obtain ⟨ℓ, g, hg0, hgl, hgstep⟩ := exists_open_chain U hU_open hU_ne hU_cov j₀ j₁
  have hchain : ∀ (ℓ : ℕ) (g : Fin (ℓ + 1) → Fin r) (u : Fin n),
      u ∈ goodIndices V_hat V O γ → σ u = s → X_v u ∈ U (g 0) →
      g (Fin.last ℓ) = j₁ →
      (∀ m : Fin ℓ, (U (g m.castSucc) ∩ U (g m.succ)).Nonempty) →
      Relation.ReflTransGen
        (fun a b ↦ IsCorePoint V_hat ε minPts a ∧ IsCorePoint V_hat ε minPts b ∧
          ‖V_hat a - V_hat b‖ ≤ ε)
        u w₂ := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro g u hu hsu huU hgl _
        have hj01 : g 0 = j₁ := hgl
        have huU' : X_v u ∈ U j₁ := hj01 ▸ huU
        have hstep := norm_Vhat_sub_le_eps hO hn hγ_c₁ hε_lo hcont hu hw₂
          (hU_diam j₁ _ huU' _ hj₁) (hsu.trans hs₂.symm)
        exact Relation.ReflTransGen.single ⟨hcore u hu, hcore w₂ hw₂, hstep⟩
    | succ ℓ' ih =>
        intro g u hu hsu huU hgl hgstep
        obtain ⟨z, hz_good, hzU, hzs⟩ := hUU_ne (g 0) (g 1) s (hgstep 0)
        have hstep1 : Relation.ReflTransGen
            (fun a b ↦ IsCorePoint V_hat ε minPts a ∧ IsCorePoint V_hat ε minPts b ∧
              ‖V_hat a - V_hat b‖ ≤ ε)
            u z :=
          Relation.ReflTransGen.single ⟨hcore u hu, hcore z hz_good,
            norm_Vhat_sub_le_eps hO hn hγ_c₁ hε_lo hcont hu hz_good
              (hU_diam (g 0) _ huU _ hzU.1) (hsu.trans hzs.symm)⟩
        have htail : Relation.ReflTransGen
            (fun a b ↦ IsCorePoint V_hat ε minPts a ∧ IsCorePoint V_hat ε minPts b ∧
              ‖V_hat a - V_hat b‖ ≤ ε)
            z w₂ :=
          ih (fun t ↦ g t.succ) z hz_good hzs hzU.2 hgl (fun m ↦ hgstep m.succ)
        exact hstep1.trans htail
  exact hchain ℓ g w₁ hw₁ hs₁ (hg0 ▸ hj₀) hgl hgstep

/-- Deterministic inter-cluster separation lemma (`main.tex`, Lemma `lem: NotDense`). -/
lemma lem_notDense_at {k n m : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → Fin k} {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)}
    {O : Matrix (Fin m) (Fin m) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {c₁ C₁ c₂ ε minPts γ ε₀ η_bad : ℝ} (hc₁_pos : 0 < c₁) (hC₁_lt : C₁ < ε₀ / 3)
    (hε_lo : c₁ / √(n : ℝ) ≤ ε) (hε_hi : ε ≤ C₁ / √(n : ℝ))
    (hminPts_lo : c₂ * (n : ℝ) ≤ minPts) (hγ_eps0 : γ ≤ ε₀ / 3) (hγ_gap : γ ≤ ε₀ / 3 - C₁)
    (hη_bad_c₂ : η_bad < c₂)
    (hIgood_bad : ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) ≤ η_bad * (n : ℝ))
    (hdiscont : ∀ v w : Fin n, σ v ≠ σ w → ε₀ / √(n : ℝ) < ‖V v - V w‖)
    {s t : Fin k} (hst : s ≠ t) {w₁ w₂ : Fin n}
    (hw₁ : w₁ ∈ goodIndices V_hat V O γ) (hs₁ : σ w₁ = s)
    (hw₂ : w₂ ∈ goodIndices V_hat V O γ) (hs₂ : σ w₂ = t)
    (hcore₁ : IsCorePoint V_hat ε minPts w₁) (hcore₂ : IsCorePoint V_hat ε minPts w₂) :
    ¬ DensityConnected V_hat ε minPts w₁ w₂ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε_lo
  let R : Fin k → Set (EuclideanSpace ℝ (Fin m)) := fun u ↦
    {x | ∃ w : Fin n, σ w = u ∧ ‖orthoRowMap O x - V w‖ < ε₀ / (3 * √(n : ℝ))}
  let R₁ : Set (EuclideanSpace ℝ (Fin m)) := R s
  let R₂ : Set (EuclideanSpace ℝ (Fin m)) := ⋃ u ∈ (Finset.univ.erase s), R u
  have hsep : ∀ x ∈ R₁, ∀ y ∈ R₂, ε < ‖x - y‖ := by
    rintro x ⟨w_x, hwx_lab, hwx_bd⟩ y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨u, hu_mem, w_y, hwy_lab, hwy_bd⟩
    have hsu : s ≠ u := (Finset.mem_erase.mp hu_mem).1.symm
    have hVw := hdiscont w_x w_y (by rw [hwx_lab, hwy_lab]; exact hsu)
    have htri : ‖V w_x - V w_y‖ ≤
        ‖orthoRowMap O x - V w_x‖ + ‖x - y‖ + ‖orthoRowMap O y - V w_y‖ := by
      calc ‖V w_x - V w_y‖
          = ‖(V w_x - orthoRowMap O x) + (orthoRowMap O x - orthoRowMap O y) +
              (orthoRowMap O y - V w_y)‖ := by congr 1; abel
        _ ≤ ‖(V w_x - orthoRowMap O x) + (orthoRowMap O x - orthoRowMap O y)‖ +
              ‖orthoRowMap O y - V w_y‖ := norm_add_le _ _
        _ ≤ (‖V w_x - orthoRowMap O x‖ + ‖orthoRowMap O x - orthoRowMap O y‖) +
              ‖orthoRowMap O y - V w_y‖ := by gcongr; exact norm_add_le _ _
        _ = ‖orthoRowMap O x - V w_x‖ + ‖x - y‖ + ‖orthoRowMap O y - V w_y‖ := by
            rw [norm_sub_rev (V w_x), norm_orthoRowMap_sub hO]
    have hlt_xy : ε₀ / (3 * √(n : ℝ)) < ‖x - y‖ := by
      have hsum : ε₀ / √(n : ℝ) < ε₀ / (3 * √(n : ℝ)) + ‖x - y‖ + ε₀ / (3 * √(n : ℝ)) := by
        linarith
      linarith [show ε₀ / √(n : ℝ) = ε₀ / (3 * √(n : ℝ)) + ε₀ / (3 * √(n : ℝ)) +
        ε₀ / (3 * √(n : ℝ)) by ring]
    have hε_lt : ε < ε₀ / (3 * √(n : ℝ)) := by
      calc ε ≤ C₁ / √(n : ℝ) := hε_hi
        _ < (ε₀ / 3) / √(n : ℝ) := div_lt_div_of_pos_right hC₁_lt hsqrt_pos
        _ = ε₀ / (3 * √(n : ℝ)) := by ring
    exact hε_lt.trans hlt_xy
  have hcover : ∀ c : Fin n, IsCorePoint V_hat ε minPts c → V_hat c ∈ R₁ ∪ R₂ := by
    intro c hc
    by_contra hc_not
    have hnotR : ∀ u : Fin k, V_hat c ∉ R u := fun u hu ↦ by
      by_cases hus : u = s
      · subst hus; exact hc_not (Or.inl hu)
      · exact hc_not
          (Or.inr (Set.mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨hus, Finset.mem_univ _⟩, hu⟩))
    have hsub : epsNeighborhood V_hat ε c ⊆ Finset.univ \ goodIndices V_hat V O γ := by
      intro v hv
      rw [mem_epsNeighborhood] at hv
      have hvc_ge : ε₀ / (3 * √(n : ℝ)) ≤ ‖orthoRowMap O (V_hat c) - V v‖ := by
        by_contra hlt
        exact hnotR (σ v) ⟨v, rfl, not_le.mp hlt⟩
      have hv_dist : ‖orthoRowMap O (V_hat c) - orthoRowMap O (V_hat v)‖ ≤ C₁ / √(n : ℝ) := by
        rw [norm_orthoRowMap_sub hO]
        exact hv.trans hε_hi
      have htri : ‖orthoRowMap O (V_hat c) - V v‖ ≤
          ‖orthoRowMap O (V_hat c) - orthoRowMap O (V_hat v)‖ +
            ‖orthoRowMap O (V_hat v) - V v‖ := by
        calc ‖orthoRowMap O (V_hat c) - V v‖
            = ‖(orthoRowMap O (V_hat c) - orthoRowMap O (V_hat v)) +
                (orthoRowMap O (V_hat v) - V v)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have hv_bad : γ / √(n : ℝ) ≤ ‖orthoRowMap O (V_hat v) - V v‖ := by
        calc γ / √(n : ℝ) ≤ (ε₀ / 3 - C₁) / √(n : ℝ) :=
              div_le_div_of_nonneg_right hγ_gap hsqrt_pos.le
          _ = ε₀ / (3 * √(n : ℝ)) - C₁ / √(n : ℝ) := by ring
          _ ≤ ‖orthoRowMap O (V_hat c) - V v‖ -
                ‖orthoRowMap O (V_hat c) - orthoRowMap O (V_hat v)‖ := by linarith
          _ ≤ ‖orthoRowMap O (V_hat v) - V v‖ := by linarith
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv_good ↦
        not_le_of_gt (mem_goodIndices.mp hv_good) hv_bad⟩
    have hcard_lt : ((epsNeighborhood V_hat ε c).card : ℝ) < minPts := by
      have hle1 : ((epsNeighborhood V_hat ε c).card : ℝ) ≤
          ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hlt2 : η_bad * (n : ℝ) < c₂ * (n : ℝ) := mul_lt_mul_of_pos_right hη_bad_c₂ hn_pos
      linarith
    exact not_le_of_gt hcard_lt (isCorePoint_iff.mp hc)
  have hw₁_R : V_hat w₁ ∈ R₁ := by
    refine ⟨w₁, hs₁, ?_⟩
    exact (mem_goodIndices.mp hw₁).trans_le
      (by calc γ / √(n : ℝ) ≤ (ε₀ / 3) / √(n : ℝ) :=
            div_le_div_of_nonneg_right hγ_eps0 hsqrt_pos.le
        _ = ε₀ / (3 * √(n : ℝ)) := by ring)
  have hw₂_R : V_hat w₂ ∈ R₂ := by
    refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ _⟩,
      w₂, hs₂, ?_⟩
    exact (mem_goodIndices.mp hw₂).trans_le
      (by calc γ / √(n : ℝ) ≤ (ε₀ / 3) / √(n : ℝ) :=
            div_le_div_of_nonneg_right hγ_eps0 hsqrt_pos.le
        _ = ε₀ / (3 * √(n : ℝ)) := by ring)
  exact not_densityConnected_of_separated_regions hε_nn hsep hcover hcore₁ hcore₂ hw₁_R hw₂_R

/-- Deterministic full recovery guarantee on a single realization satisfying good bounds. -/
lemma algGuarantee_at {d k n m r : ℕ} (M : MultiClusterModel d k) (hn : 1 ≤ n)
    {X_v : Fin n → M.X} {σ : Fin n → Fin k}
    {V_hat V : Fin n → EuclideanSpace ℝ (Fin m)} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {c₁ C₁ c₂ C₂ ε minPts γ ε₀ δ_cont δ η_bad : ℝ}
    (hc₁_pos : 0 < c₁) (hC₁_lt : C₁ < ε₀ / 3) (hε_lo : c₁ / √(n : ℝ) ≤ ε)
    (hε_hi : ε ≤ C₁ / √(n : ℝ))
    (hC₂_pos : 0 < C₂) (hminPts_lo : c₂ * (n : ℝ) ≤ minPts) (hminPts_hi : minPts ≤ C₂ * (n : ℝ))
    (hγ_c₁ : γ ≤ c₁ / 4) (hγ_eps0 : γ ≤ ε₀ / 3) (hγ_gap : γ ≤ ε₀ / 3 - C₁)
    (hη_bad_c₂ : η_bad < c₂) (hη_bad_δ : 2 * η_bad ≤ δ)
    (hIgood_bad : ((Finset.univ \ goodIndices V_hat V O γ).card : ℝ) ≤ η_bad * (n : ℝ))
    (hcont : ∀ v w : Fin n, dist (X_v v) (X_v w) < δ_cont → σ v = σ w →
      ‖V v - V w‖ < (c₁ / 2) / √(n : ℝ))
    (hdiscont : ∀ v w : Fin n, σ v ≠ σ w → ε₀ / √(n : ℝ) < ‖V v - V w‖)
    (U : Fin r → Set M.X) (hr : 1 ≤ r) (hU_open : ∀ j, IsOpen (U j))
    (hU_ne : ∀ j, (U j).Nonempty) (hU_cov : (⋃ j, U j) = Set.univ)
    (hU_diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y < δ_cont)
    (hlabel_abs : ∀ s : Fin k,
      |((Finset.univ.filter fun v : Fin n ↦ σ v = s).card : ℝ) - M.q s * (n : ℝ)| ≤
        η_bad * (n : ℝ))
    (hU_count : ∀ (j : Fin r) (s : Fin k), C₂ * (n : ℝ) + η_bad * (n : ℝ) ≤
      ((clusterRegionSet X_v σ (U j) s).card : ℝ))
    (hUU_count : ∀ (j j' : Fin r) (s : Fin k), (U j ∩ U j').Nonempty →
      0 < ((clusterRegionSet X_v σ (U j ∩ U j') s).card : ℝ) - η_bad * (n : ℝ))
    {P : DBSCANPartition (Fin n)} (hP : IsDBSCANOutput V_hat ε minPts P) :
    ∃ C : Fin k → Finset (Fin n),
      Function.Injective C ∧
      (∀ i, C i ∈ P.clusters) ∧
      (∀ C' ∈ P.clusters, C' ∉ Set.range C → (C'.card : ℝ) ≤ δ * (n : ℝ)) ∧
      (∀ i, |((C i).card : ℝ) - M.q i * (n : ℝ)| ≤ δ * (n : ℝ)) ∧
      (∀ i, (((C i).filter (fun v ↦ σ v ≠ i)).card : ℝ) ≤ δ * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε_lo
  let I_good := goodIndices V_hat V O γ
  have hcore : ∀ w ∈ I_good, IsCorePoint V_hat ε minPts w :=
    lem_goodCore_at M hn hO hγ_c₁ hε_lo hminPts_hi hcont U hU_cov hU_diam hIgood_bad hU_count
  have hUU_ne : ∀ (j j' : Fin r) (s : Fin k), (U j ∩ U j').Nonempty →
      ∃ v ∈ I_good, X_v v ∈ U j ∩ U j' ∧ σ v = s := fun j j' s hne ↦ by
    let A := clusterRegionSet X_v σ (U j ∩ U j') s
    have hpos : 0 < ((I_good ∩ A).card : ℝ) :=
      lt_of_lt_of_le (hUU_count j j' s hne)
        ((sub_le_sub_left hIgood_bad _).trans (card_inter_ge_sub_compl I_good A))
    have hne_fin : (I_good ∩ A).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (by exact_mod_cast hpos))
    rcases hne_fin with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_good, hvA⟩
    exact ⟨v, hv_good, mem_clusterRegionSet.mp hvA⟩
  let S_cl : Fin k → Finset (Fin n) := fun i ↦ I_good.filter fun w ↦ σ w = i
  have hS_ne : ∀ i : Fin k, (S_cl i).Nonempty := fun i ↦ by
    let j₀ : Fin r := ⟨0, hr⟩
    let A := clusterRegionSet X_v σ (U j₀) i
    have hpos : 0 < ((I_good ∩ A).card : ℝ) := by
      have h1 := card_inter_ge_sub_compl I_good A
      have h2 := hU_count j₀ i
      have h3 : 0 < C₂ * (n : ℝ) := mul_pos hC₂_pos hn_pos
      linarith
    rcases Finset.card_pos.mp (Nat.cast_pos.mp (by exact_mod_cast hpos)) with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_good, hvA⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv_good, (mem_clusterRegionSet.mp hvA).2⟩⟩
  have hS_core : ∀ i, ∀ p ∈ S_cl i, IsCorePoint V_hat ε minPts p := fun i p hp ↦
    hcore p (Finset.mem_filter.mp hp).1
  have hS_conn : ∀ i, ∀ p ∈ S_cl i, ∀ q ∈ S_cl i, DensityConnected V_hat ε minPts p q :=
    fun i p hp q hq ↦
      lem_denseConnected_at M hn hO hc₁_pos hγ_c₁ hε_lo hcont U hU_open hU_ne hU_cov hU_diam
        hcore hUU_ne (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hS_sep : ∀ i j, i ≠ j → ∀ p ∈ S_cl i, ∀ q ∈ S_cl j,
      ¬ DensityConnected V_hat ε minPts p q := fun i j hij p hp q hq ↦
    lem_notDense_at hn hO hc₁_pos hC₁_lt hε_lo hε_hi hminPts_lo hγ_eps0 hγ_gap
      hη_bad_c₂ hIgood_bad hdiscont hij
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      (hS_core i p hp) (hS_core j q hq)
  obtain ⟨C, hC_mem, hC_inj, hC_sup⟩ :=
    hP.exists_distinct_clusters_superset hε_nn S_cl hS_ne hS_core hS_conn hS_sep
  have hη_nn : 0 ≤ η_bad :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hIgood_bad) hn_pos
  have hbad_le_delta : ((Finset.univ \ I_good).card : ℝ) ≤ δ * (n : ℝ) := by
    calc ((Finset.univ \ I_good).card : ℝ) ≤ η_bad * (n : ℝ) := hIgood_bad
      _ ≤ (2 * η_bad) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hη_bad_δ hn_pos.le
  refine ⟨C, hC_inj, hC_mem, ?_, ?_, ?_⟩
  · intro C' hC' hnot_range
    have hsub : C' ⊆ Finset.univ \ I_good := fun w hw ↦ by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hw_good ↦ ?_⟩
      have hwS : w ∈ S_cl (σ w) := Finset.mem_filter.mpr ⟨hw_good, rfl⟩
      have heq := P.eq_of_mem_clusters hC' (hC_mem (σ w)) hw (hC_sup (σ w) hwS)
      exact hnot_range ⟨σ w, heq.symm⟩
    have hcard : (C'.card : ℝ) ≤ ((Finset.univ \ I_good).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans hbad_le_delta
  · intro i
    let L_i := Finset.univ.filter fun v : Fin n ↦ σ v = i
    have hsub1 : L_i ⊆ C i ∪ (Finset.univ \ I_good) := fun v hv ↦ by
      by_cases hv_good : v ∈ I_good
      · exact Finset.mem_union_left _
          (hC_sup i (Finset.mem_filter.mpr ⟨hv_good, (Finset.mem_filter.mp hv).2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_good⟩)
    have hsub2 : C i ⊆ L_i ∪ (Finset.univ \ I_good) := fun v hv ↦ by
      by_cases hv_good : v ∈ I_good
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
        have heq_cl := P.eq_of_mem_clusters (hC_mem i) (hC_mem (σ v)) hv
          (hC_sup (σ v) (Finset.mem_filter.mpr ⟨hv_good, rfl⟩))
        exact (hC_inj heq_cl).symm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_good⟩)
    have hc1 : (L_i.card : ℝ) ≤ ((C i).card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have hc2 : ((C i).card : ℝ) ≤ (L_i.card : ℝ) + ((Finset.univ \ I_good).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have hlab_i := abs_le.mp (hlabel_abs i)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : 2 * η_bad * (n : ℝ) ≤ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hη_bad_δ hn_pos.le
      linarith
    · have : 2 * η_bad * (n : ℝ) ≤ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hη_bad_δ hn_pos.le
      linarith
  · intro i
    have hsub : (C i).filter (fun v ↦ σ v ≠ i) ⊆ Finset.univ \ I_good := fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hvC, hvne⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv_good ↦ ?_⟩
      have heq_cl := P.eq_of_mem_clusters (hC_mem i) (hC_mem (σ v)) hvC
        (hC_sup (σ v) (Finset.mem_filter.mpr ⟨hv_good, rfl⟩))
      exact hvne (hC_inj heq_cl).symm
    have hcard : (((C i).filter (fun v ↦ σ v ≠ i)).card : ℝ) ≤
        ((Finset.univ \ I_good).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans hbad_le_delta

end DeterministicEngine

end Papers.arxiv_2608_11321
