module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds", arXiv:2606.07459,
   https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Papers.arxiv_2606_07459.RandomGraphFamilies
public import Papers.arxiv_2606_07459.SparsifierDefs

/-!
# Canonical Weighted-Graph and Electrical-Network Bridges and Asymptotic Corollaries

Bundled equivalences and operator/resistance compatibility lemmas connecting the paper's
`ElectricalNetwork.ResistorNetwork` operators to `SimpleGraph.WeightedGraph` and
`SimpleGraph.effectiveResistance`, together with the asymptotic $1 - o(1)$ Erdős–Rényi corollary
and varying-$\varepsilon_n$ absorbed asymptotic corollaries for Erdős–Rényi and balanced
Stochastic Block Model sparsification in Joshua Steier, *Adjacency Spectral Radius Under Laplacian
Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459`), formalized in Lean
under standard Lean axioms.

## Main declarations
- **Weighted-graph & electrical-network equivalences**:
  `resistorNetworkEquivWeightedGraph`, `resistorNetworkEquivWeightedGraph_graph`,
  `resistorNetworkEquivWeightedGraph_weight`, `resistorNetworkEquivWeightedGraph_symm_conductance`,
  `resistorNetworkEquivWeightedGraph_symm_supportGraph`,
  `resistorNetworkEquivWeightedGraph_weightMatrix`, `resistorNetworkEquivWeightedGraph_laplacian`,
  `resistorNetworkEquivWeightedGraph_resistorNetwork_one`,
  `symm_ofSimpleGraph_eq_resistorNetwork_one`, `isLaplacianSparsifier_iff_weightedGraph_laplacian`,
  `mpEffectiveResistanceSym2_mk_eq_effectiveResistance_of_reachable`,
  `weightedGraph_weightMatrix_realSpectralRadius`,
  `ofSimpleGraph_weightMatrix_realSpectralRadius`.
- **Asymptotic Erdős–Rényi & absorbed SBM corollaries**:
  `tendsto_er_delocalized_distortion_joint_probReal`,
  `tendsto_er_delocalized_distortion_absorbed_joint_probReal`,
  `tendsto_sbm_delocalized_distortion_absorbed_joint_probReal`.

## Source correspondence
- Section 2: canonical bridges between `ElectricalNetwork.ResistorNetwork`,
  `SimpleGraph.WeightedGraph`, and `SimpleGraph.effectiveResistance`.
- `\label{cor:er}`: `tendsto_er_delocalized_distortion_joint_probReal` and
  `tendsto_er_delocalized_distortion_absorbed_joint_probReal`.
- `\label{cor:sbm}` (absorbed $\varepsilon = O(\sqrt{\log n / \Delta})$ clause):
  `tendsto_sbm_delocalized_distortion_absorbed_joint_probReal`.

## Formalization Notes
None.
-/

public section

open ElectricalNetwork Filter Finset MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_07459

/-! ### 1. Equivalence with `SimpleGraph.WeightedGraph` -/

/-- Canonical bijection between `ElectricalNetwork.ResistorNetwork V` and support-indexed
`SimpleGraph.WeightedGraph V`. -/
def resistorNetworkEquivWeightedGraph (V : Type*) :
    ResistorNetwork V ≃ SimpleGraph.WeightedGraph V where
  toFun H :=
    { graph := H.supportGraph
      weight := H.conductance
      weight_symm := H.conductance_symm
      weight_pos_of_adj := fun h ↦ (H.supportGraph_adj _ _).mp h
      weight_eq_zero_of_not_adj := fun h ↦
        le_antisymm (not_lt.mp (mt (H.supportGraph_adj _ _).mpr h)) (H.conductance_nonneg _ _) }
  invFun X :=
    { conductance := X.weight
      conductance_nonneg := X.weight_nonneg
      conductance_symm := X.weight_symm
      conductance_self := X.weight_self }
  left_inv H := by ext u v; rfl
  right_inv X := by
    ext u v
    · simp [ResistorNetwork.supportGraph_adj, X.weight_pos_iff]
    · rfl

@[simp]
theorem resistorNetworkEquivWeightedGraph_graph {V : Type*} (H : ResistorNetwork V) :
    (resistorNetworkEquivWeightedGraph V H).graph = H.supportGraph := by rfl

@[simp]
theorem resistorNetworkEquivWeightedGraph_weight {V : Type*} (H : ResistorNetwork V) (u v : V) :
    (resistorNetworkEquivWeightedGraph V H).weight u v = H.conductance u v := by rfl

@[simp]
theorem resistorNetworkEquivWeightedGraph_symm_conductance {V : Type*}
    (X : SimpleGraph.WeightedGraph V) (u v : V) :
    ((resistorNetworkEquivWeightedGraph V).symm X).conductance u v = X.weight u v := by rfl

@[simp]
theorem resistorNetworkEquivWeightedGraph_symm_supportGraph {V : Type*}
    (X : SimpleGraph.WeightedGraph V) :
    ((resistorNetworkEquivWeightedGraph V).symm X).supportGraph = X.graph := by
  ext u v; simp [ResistorNetwork.supportGraph_adj]

@[simp]
theorem resistorNetworkEquivWeightedGraph_weightMatrix {V : Type*} (H : ResistorNetwork V) :
    (resistorNetworkEquivWeightedGraph V H).weightMatrix = networkAdjMatrix H := by
  ext i j; simp

/-- The Laplacian `(resistorNetworkEquivWeightedGraph V H).laplacian` agrees identically with
`networkLapMatrix H`. -/
@[simp]
theorem resistorNetworkEquivWeightedGraph_laplacian {V : Type*} [Fintype V]
    (H : ResistorNetwork V) :
    (resistorNetworkEquivWeightedGraph V H).laplacian = networkLapMatrix H := by
  classical
  ext i j
  have hrow := (resistorNetworkEquivWeightedGraph V H).laplacian_mulVec_apply_univ
    (Pi.single j 1 : V → ℝ) i
  have hmul : ((resistorNetworkEquivWeightedGraph V H).laplacian *ᵥ
      (Pi.single j 1 : V → ℝ)) i =
      (resistorNetworkEquivWeightedGraph V H).laplacian i j := by
    rw [Matrix.mulVec_single_one]; simp
  rw [← hmul, hrow]
  by_cases hij : i = j
  · subst hij
    rw [networkLapMatrix_apply_same, networkDegree_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : k = i
    · subst hik; simp [H.conductance_self]
    · simp [hik]
  · rw [networkLapMatrix_apply_of_ne H hij, Finset.sum_eq_single j]
    · simp [hij]
    · intro k _ hkj; simp [hij, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem resistorNetworkEquivWeightedGraph_resistorNetwork_one {V : Type*} (G : SimpleGraph V) :
    resistorNetworkEquivWeightedGraph V (G.resistorNetwork 1) =
      SimpleGraph.WeightedGraph.ofSimpleGraph G := by
  apply SimpleGraph.WeightedGraph.ext
  · rw [resistorNetworkEquivWeightedGraph_graph,
      G.resistorNetwork_supportGraph_of_pos zero_lt_one,
      SimpleGraph.WeightedGraph.ofSimpleGraph_graph]
  · ext u v; by_cases h : G.Adj u v <;> simp [h]

@[simp]
theorem symm_ofSimpleGraph_eq_resistorNetwork_one {V : Type*} (G : SimpleGraph V) :
    (resistorNetworkEquivWeightedGraph V).symm (SimpleGraph.WeightedGraph.ofSimpleGraph G) =
      G.resistorNetwork 1 :=
  (resistorNetworkEquivWeightedGraph V).symm_apply_eq.mpr
    (resistorNetworkEquivWeightedGraph_resistorNetwork_one G).symm

/-- Characterization of `IsLaplacianSparsifier` in terms of `SimpleGraph.WeightedGraph.laplacian`
and `SimpleGraph.WeightedGraph.ofSimpleGraph`. -/
theorem isLaplacianSparsifier_iff_weightedGraph_laplacian {V : Type*} [Fintype V]
    (G : SimpleGraph V) (H : ResistorNetwork V) (ε : ℝ) :
    IsLaplacianSparsifier G H ε ↔
      (∀ u v, ¬ G.Adj u v → (resistorNetworkEquivWeightedGraph V H).weight u v = 0) ∧
      (1 - ε) • (SimpleGraph.WeightedGraph.ofSimpleGraph G).laplacian ≤
        (resistorNetworkEquivWeightedGraph V H).laplacian ∧
      (resistorNetworkEquivWeightedGraph V H).laplacian ≤
        (1 + ε) • (SimpleGraph.WeightedGraph.ofSimpleGraph G).laplacian := by
  classical
  rw [isLaplacianSparsifier_iff, resistorNetworkEquivWeightedGraph_laplacian,
    SimpleGraph.WeightedGraph.ofSimpleGraph_laplacian, lapMatrixReal_eq]
  rfl

/-! ### 2. General Reachability Resistance and Spectral-Radius Bridges -/

/-- On reachable vertex pairs (even in disconnected graphs),
`(G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v)` agrees with Thomson's variational
effective resistance `G.effectiveResistance 1 u v`. -/
theorem mpEffectiveResistanceSym2_mk_eq_effectiveResistance_of_reachable {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u v : V} (hreach : G.Reachable u v) :
    (G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v) = G.effectiveResistance 1 u v := by
  rw [ResistorNetwork.mpEffectiveResistanceSym2_mk, SimpleGraph.effectiveResistance_def]
  refine ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance ?_
  rwa [G.resistorNetwork_supportGraph_of_pos zero_lt_one]

/-- The real spectral radius of `(resistorNetworkEquivWeightedGraph V H).weightMatrix` agrees
with `networkAdjSpectralRadius H`. -/
theorem weightedGraph_weightMatrix_realSpectralRadius {V : Type*} [Fintype V]
    (H : ResistorNetwork V) :
    (resistorNetworkEquivWeightedGraph V H).weightMatrix.realSpectralRadius =
      networkAdjSpectralRadius H := by
  rw [resistorNetworkEquivWeightedGraph_weightMatrix, networkAdjSpectralRadius_def]

/-- The real spectral radius of `(SimpleGraph.WeightedGraph.ofSimpleGraph G).weightMatrix` agrees
with `G.adjSpectralRadius`. -/
@[simp]
theorem ofSimpleGraph_weightMatrix_realSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (SimpleGraph.WeightedGraph.ofSimpleGraph G).weightMatrix.realSpectralRadius =
      G.adjSpectralRadius := by
  rw [← resistorNetworkEquivWeightedGraph_resistorNetwork_one,
    weightedGraph_weightMatrix_realSpectralRadius,
    resistorNetwork_one_networkAdjSpectralRadius]

/-! ### 3. Asymptotic Erdős–Rényi and Varying-$\varepsilon_n$ Absorbed Corollaries -/

section Asymptotics

/-- **Asymptotic `1 - o(1)` fixed-$\varepsilon$ Erdős–Rényi sparsification corollary**: for `4 ≤
c`, `0 < ε ≤ 1 / 2`, and `n * p(n) / log n → ∞`, the joint
probability that `G ~ G(n + 2, p(n))` is connected and its Spielman–Srivastava sparsifier
achieves `|λ₁(A_H) - λ₁(A_G)| ≤ (432 / 25) * (ε / √c) * √(n p log n) +
(432 / 25) * (ε² / c) * (n p)` converges to `1` as `n → ∞`. -/
theorem tendsto_er_delocalized_distortion_joint_probReal (p : ℕ → unitInterval) {c ε : ℝ}
    (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hregime : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (p n : ℝ) /
      Real.log ((n + 2 : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      let q := ssSampleBudget c (Fintype.card (Fin (n + 2))) ε
      let n_r : ℝ := (Fintype.card (Fin (n + 2)) : ℝ)
      (jointSSMeasure (SimpleGraph.binomialRandom (Fin (n + 2)) (p n)) q).real
        {x : JointSSOutcome (Fin (n + 2)) q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r) +
                (432 / 25) * (ε ^ 2 / c) * (n_r * (p n : ℝ))})
      atTop (nhds 1) := by
  have hc_pos : 0 < c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hcast : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlow : Tendsto (fun n : ℕ ↦
      1 - 6 / ((n + 2 : ℕ) : ℝ) - 4 * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 6 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
    have h2 : Tendsto (fun n : ℕ ↦ 4 * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  let M : ℝ := if 8 * ε / Real.sqrt c < 1 then
      max 2500 (144 / (1 - 8 * ε / Real.sqrt c) ^ 2)
    else 2500
  have h_ev1 : ∀ᶠ n : ℕ in atTop, delocSampleThreshold 4 c ≤ n + 2 :=
    (tendsto_add_atTop_nat 2).eventually_ge_atTop (delocSampleThreshold 4 c)
  have h_ev2 : ∀ᶠ n : ℕ in atTop,
      M ≤ ((n + 2 : ℕ) : ℝ) * (p n : ℝ) / Real.log ((n + 2 : ℕ) : ℝ) :=
    hregime.eventually_ge_atTop M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [h_ev1, h_ev2] with n hn_deloc hn_M
  let n_r : ℝ := ((n + 2 : ℕ) : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast Nat.le_add_left 2 n
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hM_ge_2500 : 2500 ≤ M := by
    dsimp [M]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hreg_2500 : 2500 * Real.log n_r ≤ n_r * (p n : ℝ) :=
    (mul_le_mul_of_nonneg_right (hM_ge_2500.trans hn_M) hlog_pos.le).trans_eq
      (div_mul_cancel₀ _ hlog_pos.ne')
  have hnp_pos : 0 < n_r * (p n : ℝ) := by linarith
  by_cases hratio : 8 * ε / Real.sqrt c < 1
  · have hM_gap : 144 / (1 - 8 * ε / Real.sqrt c) ^ 2 ≤ M := by
      dsimp [M]; simp only [hratio, ↓reduceIte]; exact le_max_right _ _
    have hδ_pos : 0 < 1 - 8 * ε / Real.sqrt c := sub_pos.mpr hratio
    have hreg_gap : 144 * Real.log n_r ≤ (1 - 8 * ε / Real.sqrt c) ^ 2 * (n_r * (p n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (hM_gap.trans hn_M) hlog_pos.le
      rw [div_mul_cancel₀ _ hlog_pos.ne'] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (sq_nonneg (1 - 8 * ε / Real.sqrt c))
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hδ_pos.ne')] at hm2
      exact hm2
    have h12τ : 12 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r) ≤
        (1 - 8 * ε / Real.sqrt c) * (n_r * (p n : ℝ)) := by
      refine (sq_le_sq₀ (by positivity) (mul_nonneg hδ_pos.le hnp_pos.le)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hreg_gap hnp_pos.le]
    have hmargin : 8 * ε * ((n_r - 1) * (p n : ℝ) +
          4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) / Real.sqrt c ≤
        n_r * (p n : ℝ) - 2 * (4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) := by
      set τ : ℝ := 4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)
      have hsub : (n_r - 1) * (p n : ℝ) + τ ≤ n_r * (p n : ℝ) + τ := by linarith [(p n).2.1]
      have hdiv_le : 8 * ε * ((n_r - 1) * (p n : ℝ) + τ) / Real.sqrt c ≤
          (8 * ε / Real.sqrt c) * (n_r * (p n : ℝ) + τ) := by
        rw [show (8 * ε / Real.sqrt c) * (n_r * (p n : ℝ) + τ) =
            8 * ε * (n_r * (p n : ℝ) + τ) / Real.sqrt c by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub (by positivity)) hsc_pos.le
      have hrτ : (8 * ε / Real.sqrt c + 2) * τ ≤ 3 * τ :=
        mul_le_mul_of_nonneg_right (by linarith) (by dsimp [τ]; positivity)
      linarith [show 3 * τ = 12 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r) by dsimp [τ]; ring]
    have hres := er_delocalized_distortion_joint_probReal_ge (V := Fin (n + 2)) (p n) hc hε0 hε
      (by simpa only [Fintype.card_fin] using hn_deloc)
      (by simpa only [Fintype.card_fin] using hreg_2500)
      (by simpa only [Fintype.card_fin] using hmargin)
    dsimp only at hres ⊢
    simp only [Fintype.card_fin] at hres ⊢
    refine hres.trans (measureReal_mono ?_ (measure_ne_top _ _))
    rintro x ⟨hG, ω, hsome, hSS_np, _⟩
    refine ⟨hG, ω, hsome, hSS_np.trans ?_⟩
    have hcoeff : (1944 / 175 : ℝ) ≤ 432 / 25 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (ε ^ 2 / c) * (n_r * (p n : ℝ)) by
      positivity)
    linarith
  · push Not at hratio
    have hε_ge : Real.sqrt c ≤ 8 * ε :=
      (one_mul (Real.sqrt c)).symm.trans_le ((le_div_iff₀ hsc_pos).mp hratio)
    set τ : ℝ := 4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)
    set q : ℕ := ssSampleBudget c (Fintype.card (Fin (n + 2))) ε
    let GoodGraph : SimpleGraph (Fin (n + 2)) → Prop := fun G ↦
      (maxDegreeNat G : ℝ) ≤ (n_r - 1) * (p n : ℝ) + τ
    let GoodSS : ∀ G : SimpleGraph (Fin (n + 2)),
        G.Connected → (Fin q → GraphEdge G) → Prop :=
      fun G hG ω ↦
        |networkAdjSpectralRadius (ssSparsifier hG ω) -
            (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c
    have hG_prob : 1 - 6 / n_r ≤ (SimpleGraph.binomialRandom (Fin (n + 2)) (p n)).real
        {G : SimpleGraph (Fin (n + 2)) | G.Connected ∧ GoodGraph G} := by
      have hsp := er_spectral_and_delocalized_probReal_ge (V := Fin (n + 2)) (p n)
        Fintype.one_lt_card (by simpa only [Fintype.card_fin] using hreg_2500)
      simp only [Fintype.card_fin] at hsp
      refine hsp.trans (measureReal_mono ?_ (measure_ne_top _ _))
      intro G ⟨hconn, _, hmaxdeg, _, _, _⟩
      exact ⟨hconn, hmaxdeg⟩
    have hSS_prob : ∀ (G : SimpleGraph (Fin (n + 2))) (hG : G.Connected), GoodGraph G →
        1 - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤ (ssSampleMeasure hG q).real {ω | GoodSS G hG ω} := by
      intro G hG _
      classical
      have hweyl := ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge hG hc hε0 hε
      have hle4 : 1 - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
          1 - 2 * (Fintype.card (Fin (n + 2)) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Fintype.card_fin]; dsimp only [n_r]
        linarith [show 0 ≤ ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
      exact hle4.trans (by simpa only [GoodSS, q] using hweyl)
    have hcomp := jointSSMeasure_real_ge_of_cond
      (μG := SimpleGraph.binomialRandom (Fin (n + 2)) (p n)) (q := q)
      (GoodGraph := GoodGraph) (GoodSS := GoodSS) (δ₁ := 6 / n_r)
      (δ₂ := 4 * n_r ^ (-(1 / 2 : ℝ))) (by positivity) (by positivity) hG_prob hSS_prob
    dsimp only at hcomp ⊢; simp only [Fintype.card_fin]
    refine hcomp.trans (measureReal_mono ?_ (measure_ne_top _ _))
    rintro x ⟨hG, ω, hsome, hmaxdeg, hSS⟩
    have h125τ : 12.5 * τ ≤ n_r * (p n : ℝ) := er_tau_le_np hn2 hreg_2500
    have hΔ_le : (maxDegreeNat x.graph : ℝ) ≤ (27 / 25) * (n_r * (p n : ℝ)) := by
      have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
      dsimp only [GoodGraph] at hmaxdeg; linarith
    have hcoef : 2 * ε / Real.sqrt c ≤ 16 * (ε ^ 2 / c) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hsc_pos hc_pos]
      have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
      calc 2 * ε * c = 2 * ε * (Real.sqrt c * Real.sqrt c) := by rw [hsc2]
        _ ≤ 2 * ε * ((8 * ε) * Real.sqrt c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_ge hsc_pos.le) (by positivity)
        _ = 16 * ε ^ 2 * Real.sqrt c := by ring
    have hSS' : |networkAdjSpectralRadius (ssSparsifier hG ω) -
        (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
        2 * ε * (maxDegreeNat x.graph : ℝ) / Real.sqrt c := by
      classical simpa only [GoodSS] using hSS
    have hweyl_np : 2 * ε * (maxDegreeNat x.graph : ℝ) / Real.sqrt c ≤
        (432 / 25) * (ε ^ 2 / c) * (n_r * (p n : ℝ)) := by
      calc 2 * ε * (maxDegreeNat x.graph : ℝ) / Real.sqrt c
          = (2 * ε / Real.sqrt c) * (maxDegreeNat x.graph : ℝ) := by ring
        _ ≤ (16 * (ε ^ 2 / c)) * ((27 / 25) * (n_r * (p n : ℝ))) :=
            mul_le_mul hcoef hΔ_le (Nat.cast_nonneg _) (by positivity)
        _ = (432 / 25) * (ε ^ 2 / c) * (n_r * (p n : ℝ)) := by ring
    refine ⟨hG, ω, hsome, (hSS'.trans hweyl_np).trans (le_add_of_nonneg_left ?_)⟩
    positivity

/-- **Varying-$\varepsilon_n$ absorbed asymptotic Erdős–Rényi corollary**:
for edge densities `p : ℕ → unitInterval` with `(n + 2) p(n) / log(n + 2) → ∞` and accuracy
parameters `ε : ℕ → ℝ` satisfying `0 < ε(n) ≤ C_abs * √(log(n + 2) / ((n + 2) p(n)))` (`0 ≤ C_abs`),
both `ε(n) ≤ 1 / 2` and the spectral-gap margin hold automatically for large `n`, and the joint
probability that `G ~ G(n + 2, p(n))` is connected and its Spielman–Srivastava sparsifier achieves
the absorbed `O(ε √(n p log n))` and `O(ε √(Δ log n))` distortion bounds tends to `1` as `n → ∞`. -/
theorem tendsto_er_delocalized_distortion_absorbed_joint_probReal (p : ℕ → unitInterval)
    (ε : ℕ → ℝ) {c C_abs : ℝ} (hc : 4 ≤ c) (hC_abs : 0 ≤ C_abs) (hε_pos : ∀ n, 0 < ε n)
    (habs : ∀ n, ε n ≤ C_abs * Real.sqrt (Real.log ((n + 2 : ℕ) : ℝ) /
      (((n + 2 : ℕ) : ℝ) * (p n : ℝ))))
    (hregime : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (p n : ℝ) /
      Real.log ((n + 2 : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      let q := ssSampleBudget c (Fintype.card (Fin (n + 2))) (ε n)
      let n_r : ℝ := (Fintype.card (Fin (n + 2)) : ℝ)
      (jointSSMeasure (SimpleGraph.binomialRandom (Fin (n + 2)) (p n)) q).real
        {x : JointSSOutcome (Fin (n + 2)) q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              ((432 / 25) / Real.sqrt c + (1944 / 175) * C_abs / c) *
                ε n * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (26 / Real.sqrt c + (144 / 7) * C_abs / c) *
                ε n * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)})
      atTop (nhds 1) := by
  have hc_pos : 0 < c := by linarith
  have hcast : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlow : Tendsto (fun n : ℕ ↦
      1 - 6 / ((n + 2 : ℕ) : ℝ) - 4 * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 6 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
    have h2 : Tendsto (fun n : ℕ ↦ 4 * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  let M : ℝ := max 2500 ((max (2 * C_abs) 16) ^ 2 * (C_abs + 1) ^ 2)
  have h_ev1 : ∀ᶠ n : ℕ in atTop, delocSampleThreshold 4 c ≤ n + 2 :=
    (tendsto_add_atTop_nat 2).eventually_ge_atTop (delocSampleThreshold 4 c)
  have h_ev2 : ∀ᶠ n : ℕ in atTop,
      M ≤ ((n + 2 : ℕ) : ℝ) * (p n : ℝ) / Real.log ((n + 2 : ℕ) : ℝ) :=
    hregime.eventually_ge_atTop M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [h_ev1, h_ev2] with n hn_deloc hn_M
  let n_r : ℝ := ((n + 2 : ℕ) : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast Nat.le_add_left 2 n
  have hn1 : 0 ≤ n_r - 1 := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hM_2500 : 2500 ≤ M := le_max_left _ _
  have hM_abs : (max (2 * C_abs) 16) ^ 2 * (C_abs + 1) ^ 2 ≤ M := le_max_right _ _
  have hreg_2500 : 2500 * Real.log n_r ≤ n_r * (p n : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (hM_2500.trans hn_M) hlog_pos.le).trans_eq
      (div_mul_cancel₀ _ hlog_pos.ne')
  have hnp_pos : 0 < n_r * (p n : ℝ) := by linarith
  have hratio_sq : Real.log n_r / (n_r * (p n : ℝ)) ≤
      1 / ((max (2 * C_abs) 16) ^ 2 * (C_abs + 1) ^ 2) := by
    have hpos_den : 0 < (max (2 * C_abs) 16) ^ 2 * (C_abs + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ hnp_pos hpos_den, one_mul]
    have hmul := mul_le_mul_of_nonneg_right (hM_abs.trans hn_M) hlog_pos.le
    rw [div_mul_cancel₀ _ hlog_pos.ne'] at hmul
    linarith
  have hsqrt_le : Real.sqrt (Real.log n_r / (n_r * (p n : ℝ))) ≤
      1 / (max (2 * C_abs) 16 * (C_abs + 1)) := by
    have hpos_m : 0 < max (2 * C_abs) 16 * (C_abs + 1) := by positivity
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (div_nonneg hlog_pos.le hnp_pos.le), div_pow, one_pow, mul_pow]
    exact hratio_sq
  have hε_small : ε n ≤ 1 / 16 := by
    have h1 := (habs n).trans (mul_le_mul_of_nonneg_left hsqrt_le hC_abs)
    have h2 : C_abs * (1 / (max (2 * C_abs) 16 * (C_abs + 1))) ≤ 1 / 16 := by
      have hm16 : 16 ≤ max (2 * C_abs) 16 := le_max_right _ _
      have hc1 : 0 < C_abs + 1 := by linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans h2
  have hε_half : ε n ≤ 1 / 2 := hε_small.trans (by norm_num)
  have hmargin : 8 * ε n * ((n_r - 1) * (p n : ℝ) +
        4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) / Real.sqrt c ≤
      n_r * (p n : ℝ) - 2 * (4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) := by
    have hsc2 : (2 : ℝ) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by linarith)
    have hτ_le : 12.5 * (4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) ≤ n_r * (p n : ℝ) := by
      refine (sq_le_sq₀ (by positivity) hnp_pos.le).mp ?_
      calc (12.5 * (4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r))) ^ 2
          = 2500 * (Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) ^ 2 := by ring
        _ = 2500 * (n_r * (p n : ℝ) * Real.log n_r) := by
            rw [Real.sq_sqrt (mul_nonneg hnp_pos.le hlog_pos.le)]
        _ ≤ (n_r * (p n : ℝ)) ^ 2 := by nlinarith
    have hnum_le : 8 * ε n * ((n_r - 1) * (p n : ℝ) +
          4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) ≤
        (27 / 50) * (n_r * (p n : ℝ)) := by
      have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
      have hsub : (n_r - 1) * (p n : ℝ) + 4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r) ≤
          (27 / 25) * (n_r * (p n : ℝ)) := by linarith
      calc 8 * ε n * ((n_r - 1) * (p n : ℝ) + 4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r))
          ≤ 8 * (1 / 16) * ((27 / 25) * (n_r * (p n : ℝ))) := by
            have h8ε : 8 * ε n ≤ 8 * (1 / 16) := by linarith
            exact mul_le_mul h8ε hsub (by positivity) (by norm_num)
        _ = (27 / 50) * (n_r * (p n : ℝ)) := by ring
    have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
    calc 8 * ε n * ((n_r - 1) * (p n : ℝ) + 4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) /
            Real.sqrt c
        ≤ ((27 / 50) * (n_r * (p n : ℝ))) / 2 :=
          div_le_div₀ (by positivity) hnum_le zero_lt_two hsc2
      _ ≤ (21 / 25) * (n_r * (p n : ℝ)) := by linarith
      _ ≤ n_r * (p n : ℝ) - 2 * (4 * Real.sqrt (n_r * (p n : ℝ) * Real.log n_r)) := by linarith
  simpa only [Fintype.card_fin] using
    er_delocalized_distortion_absorbed_joint_probReal_ge (V := Fin (n + 2)) (p n) hc (hε_pos n)
      hε_half hC_abs (by simpa only [Fintype.card_fin] using hn_deloc)
      (by simpa only [Fintype.card_fin] using hreg_2500)
      (by simpa only [Fintype.card_fin] using hmargin)
      (by simpa only [Fintype.card_fin] using habs n)

/-- **Varying-$\varepsilon_m$ absorbed asymptotic balanced SBM corollary**:
for fixed communities `k ≥ 1`, `c_r * p(m) ≤ r(m) ≤ p(m)` (`0 < c_r`), `n * p(m) / (k * log n) → ∞`
(`n = k * (m + 3)`), and accuracy parameters `0 < ε(m) ≤ C_abs * √(log n / (2 * n * p(m)))`
(`0 ≤ C_abs`), the joint probability that `G ~ SBM(n, k, p(m), r(m))` is connected,
`Δ = Θ(n p)`, and `|λ₁(A_H) - λ₁(A_G)| ≤ O(ε √(Δ log n))` converges to `1` as `m → ∞`. -/
theorem tendsto_sbm_delocalized_distortion_absorbed_joint_probReal (k : ℕ) (hk : 1 ≤ k)
    (p r : ℕ → unitInterval) (ε : ℕ → ℝ) {c_r c C_abs : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : ∀ m : ℕ, c_r * (p m : ℝ) ≤ (r m : ℝ)) (hrp : ∀ m : ℕ, (r m : ℝ) ≤ (p m : ℝ))
    (hc : 4 ≤ c) (hC_abs : 0 ≤ C_abs) (hε_pos : ∀ m, 0 < ε m)
    (habs : ∀ m, ε m ≤ C_abs * Real.sqrt (Real.log ((k * (m + 3) : ℕ) : ℝ) /
      (2 * ((k * (m + 3) : ℕ) : ℝ) * (p m : ℝ))))
    (hregime : Tendsto (fun m : ℕ ↦
      ((k * (m + 3) : ℕ) : ℝ) * (p m : ℝ) /
        ((k : ℝ) * Real.log ((k * (m + 3) : ℕ) : ℝ))) atTop atTop) :
    Tendsto (fun m : ℕ ↦
      let _ : Nontrivial (Fin k × Fin (m + 3)) :=
        ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
      let q := ssSampleBudget c (Fintype.card (Fin k × Fin (m + 3))) (ε m)
      let n_r : ℝ := (Fintype.card (Fin k × Fin (m + 3)) : ℝ)
      let K_sbm : ℝ := min ((8 / 3) * (k : ℝ)) ((8 / 3) / c_r)
      (jointSSMeasure (balancedSBMFin k (m + 3) (p m) (r m)) q).real
        {x : JointSSOutcome (Fin k × Fin (m + 3)) q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            (c_r / 2) * (n_r * (p m : ℝ)) ≤ (maxDegreeNat x.graph : ℝ) ∧
            (maxDegreeNat x.graph : ℝ) ≤ 2 * (n_r * (p m : ℝ)) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (6 * K_sbm / Real.sqrt c + (96 / (5 * c_r * c)) * C_abs) *
                ε m * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)})
      atTop (nhds 1) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hcast : Tendsto (fun m : ℕ ↦ ((k * (m + 3) : ℕ) : ℝ)) atTop atTop := by
    have hm : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    simpa [Function.comp_def, Nat.cast_mul] using Tendsto.const_mul_atTop hk_pos hm
  have hlow : Tendsto (fun m : ℕ ↦
      1 - 8 / ((k * (m + 3) : ℕ) : ℝ) - 4 * ((k * (m + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 8 / ((k * (m + 3) : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
    have h2 : Tendsto (fun m : ℕ ↦ 4 * ((k * (m + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  let K_sbm : ℝ := min ((8 / 3) * (k : ℝ)) ((8 / 3) / c_r)
  let B_inv : ℝ := max 2 (12 / (5 * c_r))
  let M : ℝ := max (144 ^ 2 * (k : ℝ) / c_r ^ 2) ((C_abs + 1) ^ 2 * (4 * B_inv) ^ 2)
  have h_ev1 : ∀ᶠ m : ℕ in atTop, delocSampleThreshold K_sbm c ≤ k * (m + 3) := by
    filter_upwards [(tendsto_add_atTop_nat 3).eventually_ge_atTop
      (delocSampleThreshold K_sbm c)] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hk)
  have h_ev2 : ∀ᶠ m : ℕ in atTop,
      M ≤ ((k * (m + 3) : ℕ) : ℝ) * (p m : ℝ) / ((k : ℝ) * Real.log ((k * (m + 3) : ℕ) : ℝ)) :=
    hregime.eventually_ge_atTop M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow tendsto_const_nhds ?_ (Eventually.of_forall fun m ↦ by
      let _ : Nontrivial (Fin k × Fin (m + 3)) :=
        ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
      exact measureReal_le_one)
  filter_upwards [h_ev1, h_ev2] with m hm_deloc hm_M
  let _ : Nontrivial (Fin k × Fin (m + 3)) :=
    ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let n_r : ℝ := ((k * (m + 3) : ℕ) : ℝ)
  have hn3 : 3 ≤ n_r := by
    have : 1 * 3 ≤ k * (m + 3) := Nat.mul_le_mul hk (Nat.le_add_left 3 m)
    dsimp [n_r]; exact_mod_cast this
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hklog_pos : 0 < (k : ℝ) * Real.log n_r := mul_pos hk_pos hlog_pos
  have hcard_eq : Fintype.card (Fin k × Fin (m + 3)) = k * (m + 3) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard_r : (Fintype.card (Fin k × Fin (m + 3)) : ℝ) = n_r := by
    dsimp [n_r]; exact_mod_cast hcard_eq
  have hM1 : 144 ^ 2 * (k : ℝ) / c_r ^ 2 ≤ M := le_max_left _ _
  have hM2 : (C_abs + 1) ^ 2 * (4 * B_inv) ^ 2 ≤ M := le_max_right _ _
  have hreg_sbm : 144 ^ 2 * (k : ℝ) ^ 2 * Real.log n_r ≤ c_r ^ 2 * (n_r * (p m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (hM1.trans hm_M) hklog_pos.le
    rw [div_mul_cancel₀ _ hklog_pos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg c_r)
    have hcr2_ne : c_r ^ 2 ≠ 0 := pow_ne_zero 2 hc_r_pos.ne'
    have hlhs : c_r ^ 2 * (144 ^ 2 * (k : ℝ) / c_r ^ 2 * ((k : ℝ) * Real.log n_r)) =
        144 ^ 2 * (k : ℝ) ^ 2 * Real.log n_r := by field_simp [hcr2_ne]
    linarith
  have hnp_pos : 0 < n_r * (p m : ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hreg_sbm) (sq_nonneg c_r)
  have hsqrt_le : Real.sqrt (Real.log n_r / (2 * n_r * (p m : ℝ))) ≤
      1 / ((C_abs + 1) * (4 * B_inv)) := by
    have hB_pos : 0 < B_inv := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have hden_pos : 0 < (C_abs + 1) * (4 * B_inv) := by positivity
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (div_nonneg hlog_pos.le (by linarith)), div_pow, one_pow]
    rw [div_le_div_iff₀ (by linarith) (by positivity), one_mul]
    have hmul := mul_le_mul_of_nonneg_right (hM2.trans hm_M) hklog_pos.le
    rw [div_mul_cancel₀ _ hklog_pos.ne'] at hmul
    have hk_ge : (C_abs + 1) ^ 2 * (4 * B_inv) ^ 2 * Real.log n_r ≤
        (C_abs + 1) ^ 2 * (4 * B_inv) ^ 2 * ((k : ℝ) * Real.log n_r) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlog_pos.le hk1) (by positivity)
    have hpow_eq : ((C_abs + 1) * (4 * B_inv)) ^ 2 =
        (C_abs + 1) ^ 2 * (4 * B_inv) ^ 2 := mul_pow _ _ 2
    linarith
  have hε_B : ε m ≤ 1 / (4 * B_inv) := by
    have hB_pos : 0 < B_inv := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have h1 := (habs m).trans (mul_le_mul_of_nonneg_left hsqrt_le hC_abs)
    have h2 : C_abs * (1 / ((C_abs + 1) * (4 * B_inv))) ≤ 1 / (4 * B_inv) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans h2
  have hε_half : ε m ≤ 1 / 2 := by
    have h2B : (2 : ℝ) ≤ 4 * B_inv := by
      have : (2 : ℝ) ≤ B_inv := le_max_left _ _; linarith
    exact hε_B.trans (one_div_le_one_div_of_le zero_lt_two h2B)
  have hmargin : 8 * ε m / Real.sqrt c ≤ (5 / 12) * c_r := by
    have hsc2 : (2 : ℝ) ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by linarith)
    have hB_cr : 12 / (5 * c_r) ≤ B_inv := le_max_right _ _
    have hε_cr : ε m ≤ (5 / 48) * c_r := by
      have hpos1 : 0 < 4 * (12 / (5 * c_r)) := by positivity
      have hdiv := hε_B.trans (one_div_le_one_div_of_le hpos1 (by linarith))
      have heq : 1 / (4 * (12 / (5 * c_r))) = (5 / 48) * c_r := by
        field_simp [hc_r_pos.ne']; norm_num
      rwa [heq] at hdiv
    calc 8 * ε m / Real.sqrt c ≤ (8 * ((5 / 48) * c_r)) / 2 :=
          div_le_div₀ (by positivity) (by linarith) zero_lt_two hsc2
      _ = (5 / 12) * c_r := by ring
  have hbal : IsBalancedPartition (Prod.fst : Fin k × Fin (m + 3) → Fin k) (m + 3) :=
    isBalancedPartition_prod_fst k (m + 3)
  simpa only [balancedSBMFin_def, hcard_eq, hcard_r, Fintype.card_fin] using
    sbm_delocalized_distortion_absorbed_joint_probReal_ge hbal (Nat.le_add_left 3 m) (p m) (r m)
      hc_r_pos (hcr m) (hrp m) hc (hε_pos m) hε_half hC_abs
      (by simpa only [hcard_r, Fintype.card_fin] using hreg_sbm)
      (by simpa only [hcard_eq, Fintype.card_fin] using hm_deloc)
      hmargin (by simpa only [hcard_r] using habs m)

end Asymptotics

end Papers.arxiv_2606_07459
