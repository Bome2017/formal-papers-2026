module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_11523.ChannelModel

import Mathlib.Tactic.Positivity

/-!
# Network Graph Construction, Node Reliability, Problem P0, and Variational Fiedler Value

Formalization of Section III (`\label{PF}`, `\eqref{lap}`, `\eqref{P0}`) and the variational
Rayleigh formulation `\eqref{norm}`–`\eqref{convex}` in Section IV-C of Mohammed Saif and
Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks*
(`arXiv:2606.11523v1`), built on `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`
and `PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity`:

1. **Incidence-matrix graph Laplacian (`\eqref{lap}`)**: oriented edge-list representation
   `WeightedEdgeList`, edge vectors $\mathbf{a}_l \in \mathbb{R}^V$, incidence matrix
   $\mathbf{A} \in \mathbb{R}^{V \times E}$ defined via
   `ElectricalNetwork.directedIncidenceMatrix`, exact identity
   $\mathbf{A} \mathrm{diag}(\mathbf{w}) \mathbf{A}^T = \sum_{l=1}^E w_l \mathbf{a}_l
   \mathbf{a}_l^T = \mathbf{L}$, and positive semidefiniteness of $\mathbf{L}$.
2. **SNR-threshold graph, augmentation, and node reliability**: `snrThresholdNetwork` on
   `Fin M ⊕ Fin K` built from UE-UAV and UAV-UAV SNR thresholds $(\gamma_0^{\mathrm{UE}},
   \gamma_0^{\mathrm{UAV}})$, connectivity criterion $0 < \lambda_2(\mathbf{L}) \iff \mathcal{G}$
   connected, augmentation monotonicity $\lambda_2(\mathbf{L}') \ge \lambda_2(\mathbf{L})$, and
   vertex-deleted node reliability $\mathcal{R}_k = \lambda_2(\mathcal{G}_{-k})$.
3. **3D geometry-coupled joint optimization formulation (`\eqref{P0}`)**: 3D distance path-loss
   (`distancePathLoss`, `ampDistancePathLoss`), position-updated channel `channelAtUavPos`,
   schedule variables `JointSchedule` $(\mathbf{X}, \mathbf{Z}, \boldsymbol{\alpha}, \mathbf{u})$,
   augmented network `jointAugmentedNetwork` $\mathbf{L}'(\boldsymbol{\alpha}, \mathbf{u},
   \mathbf{X}, \mathbf{Z})$ and Fiedler objective `jointObjective`, and 3D position-coupled
   joint feasibility `IsJointFeasible` (plus fixed-position specialization
   `IsStaticJointFeasible`).
4. **Variational Fiedler formulation (`\eqref{norm}`–`\eqref{convex}`)**: infimum and minimum
   attainment over unit mean-zero vectors $\{\mathbf{v} \in \mathbb{R}^V : \|\mathbf{v}\|_2 = 1,\,
   \mathbf{1}^T \mathbf{v} = 0\}$.

## Main declarations

- `Papers.arxiv_2606_11523.WeightedEdgeList`, `Papers.arxiv_2606_11523.edgeVector`,
  `Papers.arxiv_2606_11523.edgeIncidenceMatrix`,
  `Papers.arxiv_2606_11523.networkOfEdgeList`,
  `Papers.arxiv_2606_11523.incidence_mul_diagonal_mul_transpose_eq_sum`,
  `Papers.arxiv_2606_11523.incidence_mul_diagonal_mul_transpose_eq_laplacianMatrix`,
  `Papers.arxiv_2606_11523.laplacianMatrix_posSemidef`
- `Papers.arxiv_2606_11523.snrThresholdNetwork`,
  `Papers.arxiv_2606_11523.augmentNetwork`,
  `Papers.arxiv_2606_11523.fiedlerValue_augmentNetwork_ge`,
  `Papers.arxiv_2606_11523.fiedlerValue_pos_iff_connected`,
  `Papers.arxiv_2606_11523.deleteVertexNetwork`,
  `Papers.arxiv_2606_11523.nodeReliability`,
  `Papers.arxiv_2606_11523.nodeReliability_nonneg`,
  `Papers.arxiv_2606_11523.nodeReliability_pos_iff_connected`
- `Papers.arxiv_2606_11523.distancePathLoss`, `Papers.arxiv_2606_11523.ampDistancePathLoss`,
  `Papers.arxiv_2606_11523.channelAtUavPos`, `Papers.arxiv_2606_11523.JointSchedule`,
  `Papers.arxiv_2606_11523.jointRisNetwork`, `Papers.arxiv_2606_11523.jointAugmentedNetwork`,
  `Papers.arxiv_2606_11523.jointObjective`, `Papers.arxiv_2606_11523.IsJointFeasible`,
  `Papers.arxiv_2606_11523.IsStaticJointFeasible`
- `Papers.arxiv_2606_11523.fiedlerValue_eq_sInf_rayleigh`,
  `Papers.arxiv_2606_11523.fiedlerValue_isLeast_rayleigh`
- `Papers.arxiv_2606_11523.samplePathNetwork`,
  `Papers.arxiv_2606_11523.samplePathNetwork_nodeReliability_middle`,
  `Papers.arxiv_2606_11523.sampleUavNetwork`,
  `Papers.arxiv_2606_11523.sampleUavNetwork_reliability_uav2_pos`

## Source correspondence

Corresponds to `Globecom2027.tex`, Section III (`\label{PF}`,
`\eqref{lap}`, `\eqref{P0}`) and Section IV-C (`\eqref{norm}`–`\eqref{convex}`).

## Formalization Notes

In `Globecom2027.tex`, line 352 writes "The Laplacian matrix $\mathbf{L}$ is a positive
semi-definite matrix, i.e., $\mathbf{L} \geq 1$" instead of $\mathbf{L} \succeq 0$
(`Matrix.PosSemidef`). Positive semidefiniteness `L.PosSemidef` is proved in
`Papers.arxiv_2606_11523.laplacianMatrix_posSemidef`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_11523

/-! ### 1. Weighted Edge List and Incidence Matrix Laplacian -/

/-- Finite undirected weighted simple edge list on vertex type `V` with `numEdges` edges,
distinct endpoints `fst e ≠ snd e`, and nonnegative edge weights `weight e ≥ 0`. -/
@[ext]
structure WeightedEdgeList (V : Type*) where
  /-- Number of edges $E$. -/
  numEdges : ℕ
  /-- First endpoint of each edge $l$. -/
  fst : Fin numEdges → V
  /-- Second endpoint of each edge $l$. -/
  snd : Fin numEdges → V
  /-- Edges connect distinct vertices (simple graph, no self-loops). -/
  ne : ∀ e, fst e ≠ snd e
  /-- Nonnegative edge weight $w_l \ge 0$. -/
  weight : Fin numEdges → ℝ
  /-- Nonnegativity of edge weights. -/
  weight_nonneg : ∀ e, 0 ≤ weight e

section IncidenceMatrix

variable {V : Type*}

/-- Edge vector $\mathbf{a}_l \in \mathbb{R}^V$ for edge $l$ between `E.fst l` and `E.snd l`,
with $a_{l, \mathrm{fst}(l)} = 1$, $a_{l, \mathrm{snd}(l)} = -1$, and $0$ elsewhere. -/
noncomputable def edgeVector (E : WeightedEdgeList V) (l : Fin E.numEdges) : V → ℝ :=
  ElectricalNetwork.unitDemand (E.fst l) (E.snd l)

/-- Definitional unfolding of `edgeVector`. -/
lemma edgeVector_def (E : WeightedEdgeList V) (l : Fin E.numEdges) :
    edgeVector E l = ElectricalNetwork.unitDemand (E.fst l) (E.snd l) := rfl

@[simp, grind =]
lemma edgeVector_apply [DecidableEq V] (E : WeightedEdgeList V) (l : Fin E.numEdges) (v : V) :
    edgeVector E l v = (if v = E.fst l then (1 : ℝ) else 0) - if v = E.snd l then 1 else 0 := by
  classical
  simp only [edgeVector_def, ElectricalNetwork.unitDemand_def]
  congr 1 <;> split_ifs <;> simp_all

/-- Graph incidence matrix $\mathbf{A} \in \mathbb{R}^{V \times E}$ defined directly via the
canonical `ElectricalNetwork.directedIncidenceMatrix` (`+1` at `E.fst l`, `-1` at `E.snd l`). -/
def edgeIncidenceMatrix [DecidableEq V] (E : WeightedEdgeList V) :
    Matrix V (Fin E.numEdges) ℝ :=
  ElectricalNetwork.directedIncidenceMatrix E.snd E.fst

/-- Definitional unfolding of `edgeIncidenceMatrix`. -/
lemma edgeIncidenceMatrix_def [DecidableEq V] (E : WeightedEdgeList V) :
    edgeIncidenceMatrix E = ElectricalNetwork.directedIncidenceMatrix E.snd E.fst := rfl

@[simp, grind =]
lemma edgeIncidenceMatrix_apply [DecidableEq V] (E : WeightedEdgeList V) (v : V)
    (l : Fin E.numEdges) :
    edgeIncidenceMatrix E v l = edgeVector E l v := by
  rw [edgeIncidenceMatrix_def, ElectricalNetwork.directedIncidenceMatrix_apply, edgeVector_apply]

/-- Weighted resistor network induced by `E : WeightedEdgeList V`, summing weights over all
edges incident to `{x, y}` for `x ≠ y`. -/
def networkOfEdgeList [DecidableEq V] (E : WeightedEdgeList V) :
    ElectricalNetwork.ResistorNetwork V where
  conductance x y :=
    if x = y then 0
    else ∑ l : Fin E.numEdges,
      if (E.fst l = x ∧ E.snd l = y) ∨ (E.fst l = y ∧ E.snd l = x) then E.weight l else 0
  conductance_nonneg x y := by
    split_ifs
    · exact le_rfl
    · refine Finset.sum_nonneg fun l _ ↦ ?_
      split_ifs
      · exact E.weight_nonneg l
      · exact le_rfl
  conductance_symm x y := by
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · simp only [hxy, hxy.symm, ite_false]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hiff : ((E.fst l = x ∧ E.snd l = y) ∨ (E.fst l = y ∧ E.snd l = x)) ↔
          ((E.fst l = y ∧ E.snd l = x) ∨ (E.fst l = x ∧ E.snd l = y)) := by tauto
      simp only [hiff]
  conductance_self x := by simp

/-- Pointwise conductance of `networkOfEdgeList E`. -/
@[simp, grind =]
lemma networkOfEdgeList_conductance [DecidableEq V] (E : WeightedEdgeList V) (x y : V) :
    (networkOfEdgeList E).conductance x y =
      if x = y then 0
      else ∑ l : Fin E.numEdges,
        if (E.fst l = x ∧ E.snd l = y) ∨ (E.fst l = y ∧ E.snd l = x) then E.weight l else 0 :=
  rfl

/-- Bridge to canonical `ElectricalNetwork.busSusceptanceMatrix`:
$\mathbf{A} \mathrm{diag}(\mathbf{w}) \mathbf{A}^T$ equals
`ElectricalNetwork.busSusceptanceMatrix E.snd E.fst E.weight`. -/
theorem incidence_mul_diagonal_mul_transpose_eq_busSusceptanceMatrix [DecidableEq V]
    (E : WeightedEdgeList V) :
    edgeIncidenceMatrix E * Matrix.diagonal E.weight * (edgeIncidenceMatrix E)ᵀ =
      ElectricalNetwork.busSusceptanceMatrix E.snd E.fst E.weight :=
  (ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul E.snd E.fst E.weight).symm

/-- Rank-one decomposition of the incidence-matrix Laplacian `\eqref{lap}`:
$$\mathbf{A} \mathrm{diag}(\mathbf{w}) \mathbf{A}^T = \sum_{l=1}^E w_l \mathbf{a}_l
\mathbf{a}_l^T.$$ -/
theorem incidence_mul_diagonal_mul_transpose_eq_sum [DecidableEq V] (E : WeightedEdgeList V) :
    edgeIncidenceMatrix E * Matrix.diagonal E.weight * (edgeIncidenceMatrix E)ᵀ =
      ∑ l : Fin E.numEdges,
        E.weight l • Matrix.vecMulVec (edgeVector E l) (edgeVector E l) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    edgeIncidenceMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  calc ∑ x : Fin E.numEdges,
        (∑ y : Fin E.numEdges,
          edgeVector E y i * (if y = x then E.weight y else 0)) * edgeVector E x j
      = ∑ x : Fin E.numEdges, (edgeVector E x i * E.weight x) * edgeVector E x j := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx
          simp [hyx]
        · exact fun hx ↦ False.elim (hx (Finset.mem_univ x))
    _ = ∑ x : Fin E.numEdges, E.weight x * (edgeVector E x i * edgeVector E x j) := by
        refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma singleEdgeNetwork_laplacianMatrix_eq_rankOnePair [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (w : ℝ) (hw : 0 ≤ w) :
    (ElectricalNetwork.singleEdgeNetwork V u v w hw).laplacianMatrix =
      w • ElectricalNetwork.rankOnePair u v := by
  ext i j
  simp only [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply,
    ElectricalNetwork.singleEdgeNetwork_conductance, huv, ite_false, Matrix.smul_apply,
    ElectricalNetwork.rankOnePair_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hiu : i = u
    · have hiv : i ≠ v := hiu ▸ huv
      have hsum : (∑ k : V, if (i = u ∧ k = v) ∨ (i = v ∧ k = u) then w else 0) = w := by
        rw [Finset.sum_eq_single v]
        · simp [hiu]
        · intro k _ hkv
          split_ifs with h
          · rcases h with ⟨_, hkv'⟩ | ⟨hiv', _⟩
            · exact absurd hkv' hkv
            · exact absurd hiv' hiv
          · rfl
        · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
      rw [hsum]
      simp [hiu, huv]
    · by_cases hiv : i = v
      · have hsum : (∑ k : V, if (i = u ∧ k = v) ∨ (i = v ∧ k = u) then w else 0) = w := by
          rw [Finset.sum_eq_single u]
          · simp [hiv]
          · intro k _ hku
            split_ifs with h
            · rcases h with ⟨hiu', _⟩ | ⟨_, hku'⟩
              · exact absurd hiu' hiu
              · exact absurd hku' hku
            · rfl
          · exact fun hu ↦ False.elim (hu (Finset.mem_univ u))
        rw [hsum]
        simp [hiv, huv.symm]
      · have hsum : (∑ k : V, if (i = u ∧ k = v) ∨ (i = v ∧ k = u) then w else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [hiu, hiv]
        rw [hsum]
        simp [hiu, hiv]
  · simp only [hij, ite_false]
    by_cases hiu : i = u <;> by_cases hiv : i = v <;>
      by_cases hju : j = u <;> by_cases hjv : j = v <;>
      simp_all [huv.symm]

private lemma networkOfEdgeList_eq_sum_singleEdgeNetwork [Fintype V] [DecidableEq V]
    (E : WeightedEdgeList V) :
    (networkOfEdgeList E).laplacianMatrix =
      ∑ l : Fin E.numEdges,
        (ElectricalNetwork.singleEdgeNetwork V (E.fst l) (E.snd l)
          (E.weight l) (E.weight_nonneg l)).laplacianMatrix := by
  have hcond : ∀ x y : V,
      (networkOfEdgeList E).conductance x y =
        ∑ l : Fin E.numEdges,
          (ElectricalNetwork.singleEdgeNetwork V (E.fst l) (E.snd l)
            (E.weight l) (E.weight_nonneg l)).conductance x y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [ElectricalNetwork.ResistorNetwork.conductance_self]
    · simp only [networkOfEdgeList_conductance, hxy, ite_false,
        ElectricalNetwork.singleEdgeNetwork_conductance]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hiff : ((E.fst l = x ∧ E.snd l = y) ∨ (E.fst l = y ∧ E.snd l = x)) ↔
          ((x = E.fst l ∧ y = E.snd l) ∨ (x = E.snd l ∧ y = E.fst l)) := by tauto
      simp only [E.ne l, ite_false, hiff]
  ext i j
  simp only [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, Matrix.sum_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [ite_true, hcond]
    exact Finset.sum_comm
  · simp only [hij, ite_false, hcond, Finset.sum_neg_distrib]

/-- Identification of the incidence-matrix Laplacian `\eqref{lap}` with the weighted network
Laplacian:
$$\mathbf{A} \mathrm{diag}(\mathbf{w}) \mathbf{A}^T = \sum_{l=1}^E w_l \mathbf{a}_l
\mathbf{a}_l^T = \mathbf{L}.$$ -/
theorem incidence_mul_diagonal_mul_transpose_eq_laplacianMatrix [Fintype V] [DecidableEq V]
    (E : WeightedEdgeList V) :
    edgeIncidenceMatrix E * Matrix.diagonal E.weight * (edgeIncidenceMatrix E)ᵀ =
      (networkOfEdgeList E).laplacianMatrix := by
  rw [incidence_mul_diagonal_mul_transpose_eq_sum, networkOfEdgeList_eq_sum_singleEdgeNetwork]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [singleEdgeNetwork_laplacianMatrix_eq_rankOnePair (E.fst l) (E.snd l) (E.ne l)
    (E.weight l) (E.weight_nonneg l),
    ElectricalNetwork.rankOnePair_eq_vecMulVec_unitDemand, edgeVector_def]

/-- Positive semidefiniteness of the weighted graph Laplacian $\mathbf{L}$ (`L.PosSemidef`). -/
theorem laplacianMatrix_posSemidef [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) :
    N.laplacianMatrix.PosSemidef :=
  N.posSemidef_laplacianMatrix

end IncidenceMatrix

/-! ### 2. SNR-Threshold Network, Augmentation, and Node Reliability -/

section ConnectivityAndReliability

/-- Weighted undirected network on `Fin M ⊕ Fin K` (UEs `Sum.inl m` and UAVs `Sum.inr k`)
whose edges activate whenever the corresponding UE-UAV SNR exceeds `γUe` or UAV-UAV SNR
exceeds `γUav`. -/
noncomputable def snrThresholdNetwork {M K : ℕ} (ueUavSnr : Fin M → Fin K → ℝ)
    (uavUavSnr : Fin K → Fin K → ℝ)
    (γUe γUav : ℝ) (ueUavWeight : Fin M → Fin K → ℝ) (uavUavWeight : Fin K → Fin K → ℝ)
    (hUe_nn : ∀ m k, 0 ≤ ueUavWeight m k) (hUav_nn : ∀ k₁ k₂, 0 ≤ uavUavWeight k₁ k₂)
    (hUav_snr_symm : ∀ k₁ k₂, uavUavSnr k₁ k₂ = uavUavSnr k₂ k₁)
    (hUav_wt_symm : ∀ k₁ k₂, uavUavWeight k₁ k₂ = uavUavWeight k₂ k₁) :
    ElectricalNetwork.ResistorNetwork (Fin M ⊕ Fin K) where
  conductance := Sum.elim
    (fun m ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ if γUe ≤ ueUavSnr m k then ueUavWeight m k else 0))
    (fun k₁ ↦ Sum.elim (fun m ↦ if γUe ≤ ueUavSnr m k₁ then ueUavWeight m k₁ else 0)
      (fun k₂ ↦ if k₁ = k₂ then 0
        else if γUav ≤ uavUavSnr k₁ k₂ then uavUavWeight k₁ k₂ else 0))
  conductance_nonneg x y := by
    cases x <;> cases y <;> dsimp
    · exact le_rfl
    · split_ifs
      · exact hUe_nn _ _
      · exact le_rfl
    · split_ifs
      · exact hUe_nn _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact hUav_nn _ _
      · exact le_rfl
  conductance_symm x y := by
    rcases x with m₁ | k₁ <;> rcases y with m₂ | k₂
    · rfl
    · rfl
    · rfl
    · dsimp
      rcases eq_or_ne k₁ k₂ with rfl | h12
      · simp
      · simp [h12, h12.symm, hUav_snr_symm k₁ k₂, hUav_wt_symm k₁ k₂]
  conductance_self x := by
    cases x <;> simp

@[simp, grind =]
lemma snrThresholdNetwork_ue_uav {M K : ℕ} (ueUavSnr : Fin M → Fin K → ℝ)
    (uavUavSnr : Fin K → Fin K → ℝ) (γUe γUav : ℝ) (ueUavWeight : Fin M → Fin K → ℝ)
    (uavUavWeight : Fin K → Fin K → ℝ)
    (hUe_nn : ∀ m k, 0 ≤ ueUavWeight m k) (hUav_nn : ∀ k₁ k₂, 0 ≤ uavUavWeight k₁ k₂)
    (hUav_snr_symm : ∀ k₁ k₂, uavUavSnr k₁ k₂ = uavUavSnr k₂ k₁)
    (hUav_wt_symm : ∀ k₁ k₂, uavUavWeight k₁ k₂ = uavUavWeight k₂ k₁)
    (m : Fin M) (k : Fin K) :
    (snrThresholdNetwork ueUavSnr uavUavSnr γUe γUav ueUavWeight uavUavWeight
      hUe_nn hUav_nn hUav_snr_symm hUav_wt_symm).conductance (Sum.inl m) (Sum.inr k) =
      if γUe ≤ ueUavSnr m k then ueUavWeight m k else 0 := rfl

@[simp, grind =]
lemma snrThresholdNetwork_uav_uav {M K : ℕ} (ueUavSnr : Fin M → Fin K → ℝ)
    (uavUavSnr : Fin K → Fin K → ℝ) (γUe γUav : ℝ) (ueUavWeight : Fin M → Fin K → ℝ)
    (uavUavWeight : Fin K → Fin K → ℝ)
    (hUe_nn : ∀ m k, 0 ≤ ueUavWeight m k) (hUav_nn : ∀ k₁ k₂, 0 ≤ uavUavWeight k₁ k₂)
    (hUav_snr_symm : ∀ k₁ k₂, uavUavSnr k₁ k₂ = uavUavSnr k₂ k₁)
    (hUav_wt_symm : ∀ k₁ k₂, uavUavWeight k₁ k₂ = uavUavWeight k₂ k₁)
    (k₁ k₂ : Fin K) :
    (snrThresholdNetwork ueUavSnr uavUavSnr γUe γUav ueUavWeight uavUavWeight
      hUe_nn hUav_nn hUav_snr_symm hUav_wt_symm).conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then 0
      else if γUav ≤ uavUavSnr k₁ k₂ then uavUavWeight k₁ k₂ else 0 := rfl

variable {V : Type*}

/-- Augmented network $\mathcal{G}'(\mathcal{V}, \mathcal{E}')$ obtained by adding new
RIS-assisted edge conductances `N_new` to the existing network `N`. -/
def augmentNetwork (N N_new : ElectricalNetwork.ResistorNetwork V) :
    ElectricalNetwork.ResistorNetwork V :=
  N.add N_new

/-- Definitional unfolding of `augmentNetwork`. -/
lemma augmentNetwork_def (N N_new : ElectricalNetwork.ResistorNetwork V) :
    augmentNetwork N N_new = N.add N_new := rfl

@[simp, grind =]
lemma augmentNetwork_conductance (N N_new : ElectricalNetwork.ResistorNetwork V) (x y : V) :
    (augmentNetwork N N_new).conductance x y = N.conductance x y + N_new.conductance x y :=
  rfl

/-- Adding RIS-assisted links cannot decrease algebraic connectivity:
$\lambda_2(\mathbf{L}') \ge \lambda_2(\mathbf{L})$. -/
theorem fiedlerValue_augmentNetwork_ge [Fintype V]
    (N N_new : ElectricalNetwork.ResistorNetwork V) :
    N.algebraicConnectivity ≤ (augmentNetwork N N_new).algebraicConnectivity :=
  N.algebraicConnectivity_mono fun x y ↦ le_add_of_nonneg_right (N_new.conductance_nonneg x y)

/-- On any nontrivial finite vertex set, `0 < N.algebraicConnectivity ↔ N.Connected`. -/
theorem fiedlerValue_pos_iff_connected [Fintype V] [Nontrivial V]
    (N : ElectricalNetwork.ResistorNetwork V) :
    0 < N.algebraicConnectivity ↔ N.Connected :=
  N.algebraicConnectivity_pos_iff_connected

/-- Subgraph $\mathcal{G}_{-k}$ obtained by removing vertex `v` ($\mathrm{UAV}_k$) and all of its
incident edges from `N`. -/
def deleteVertexNetwork (N : ElectricalNetwork.ResistorNetwork V) (v : V) :
    ElectricalNetwork.ResistorNetwork {x : V // x ≠ v} where
  conductance x y := N.conductance x.1 y.1
  conductance_nonneg x y := N.conductance_nonneg x.1 y.1
  conductance_symm x y := N.conductance_symm x.1 y.1
  conductance_self x := N.conductance_self x.1

/-- Definitional unfolding of `deleteVertexNetwork`. -/
lemma deleteVertexNetwork_def (N : ElectricalNetwork.ResistorNetwork V) (v : V) :
    deleteVertexNetwork N v =
      { conductance := fun x y ↦ N.conductance x.1 y.1
        conductance_nonneg := fun x y ↦ N.conductance_nonneg x.1 y.1
        conductance_symm := fun x y ↦ N.conductance_symm x.1 y.1
        conductance_self := fun x ↦ N.conductance_self x.1 } := rfl

@[simp, grind =]
lemma deleteVertexNetwork_conductance (N : ElectricalNetwork.ResistorNetwork V) (v : V)
    (x y : {x : V // x ≠ v}) :
    (deleteVertexNetwork N v).conductance x y = N.conductance x.1 y.1 := rfl

/-- Node reliability $\mathcal{R}_k = \lambda_2(\mathcal{G}_{-k})$ of vertex `v` in `N`, defined
as the algebraic connectivity of the vertex-deleted subgraph `deleteVertexNetwork N v`. -/
noncomputable def nodeReliability [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (v : V) : ℝ :=
  (deleteVertexNetwork N v).algebraicConnectivity

/-- Definitional unfolding of `nodeReliability`. -/
lemma nodeReliability_def [Fintype V] [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V)
    (v : V) :
    nodeReliability N v = (deleteVertexNetwork N v).algebraicConnectivity := rfl

/-- Node reliability $\mathcal{R}_k$ is always nonnegative. -/
theorem nodeReliability_nonneg [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (v : V) :
    0 ≤ nodeReliability N v :=
  (deleteVertexNetwork N v).algebraicConnectivity_nonneg

/-- When `3 ≤ Fintype.card V`, `0 < nodeReliability N v ↔ (deleteVertexNetwork N v).Connected`. -/
theorem nodeReliability_pos_iff_connected [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) (N : ElectricalNetwork.ResistorNetwork V) (v : V) :
    0 < nodeReliability N v ↔ (deleteVertexNetwork N v).Connected := by
  have hsub_card : 2 ≤ Fintype.card {x : V // x ≠ v} := by
    have hcomp := Fintype.card_subtype_compl (fun x : V ↦ x = v)
    have hsing : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    have hne_eq : Fintype.card {x : V // x ≠ v} = Fintype.card {x : V // ¬ x = v} := rfl
    omega
  have : Nontrivial {x : V // x ≠ v} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nodeReliability_def]
  exact (deleteVertexNetwork N v).algebraicConnectivity_pos_iff_connected

end ConnectivityAndReliability

/-! ### 3. 3D Distance Path-Loss and Joint Optimization Problem `\eqref{P0}` -/

section PathLossAndJointP0

/-- Large-scale 3D distance power path-loss $\beta_0 / \|p - q\|_2^2$ with reference path-loss
$\beta_0$ at $d_{\mathrm{ref}} = 1$ m (`Globecom2027.tex`, Section V, line 581). -/
noncomputable def distancePathLoss (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  β₀ / dist p q ^ 2

/-- Definitional unfolding of `distancePathLoss`. -/
lemma distancePathLoss_def (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    distancePathLoss β₀ p q = β₀ / dist p q ^ 2 := rfl

/-- Large-scale 3D distance amplitude path-loss $\sqrt{\beta_0 / \|p - q\|_2^2}$ from Section V,
line 581. -/
noncomputable def ampDistancePathLoss (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (β₀ / dist p q ^ 2)

/-- Definitional unfolding of `ampDistancePathLoss`. -/
lemma ampDistancePathLoss_def (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    ampDistancePathLoss β₀ p q = Real.sqrt (β₀ / dist p q ^ 2) := rfl

/-- Nonnegativity of `distancePathLoss` when `0 ≤ β₀`. -/
theorem distancePathLoss_nonneg {β₀ : ℝ} (hβ : 0 ≤ β₀)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ distancePathLoss β₀ p q :=
  div_nonneg hβ (sq_nonneg _)

/-- Strict positivity of `distancePathLoss` for `0 < β₀` and distinct 3D points `p ≠ q`. -/
theorem distancePathLoss_pos {β₀ : ℝ} (hβ : 0 < β₀) {p q : EuclideanSpace ℝ (Fin 3)}
    (hpq : p ≠ q) :
    0 < distancePathLoss β₀ p q := by
  rw [distancePathLoss_def]
  have hdist : 0 < dist p q := dist_pos.mpr hpq
  positivity

/-- Nonnegativity of `ampDistancePathLoss`. -/
theorem ampDistancePathLoss_nonneg (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ampDistancePathLoss β₀ p q :=
  Real.sqrt_nonneg _

/-- Strict positivity of `ampDistancePathLoss` for `0 < β₀` and distinct 3D points `p ≠ q`. -/
theorem ampDistancePathLoss_pos {β₀ : ℝ} (hβ : 0 < β₀) {p q : EuclideanSpace ℝ (Fin 3)}
    (hpq : p ≠ q) :
    0 < ampDistancePathLoss β₀ p q := by
  rw [ampDistancePathLoss_def]
  exact Real.sqrt_pos.mpr (distancePathLoss_pos hβ hpq)

/-- Exact square identity `(ampDistancePathLoss β₀ p q) ^ 2 = distancePathLoss β₀ p q` for
`0 ≤ β₀` (valid for all `p, q`, including under totalized division when `p = q`). -/
theorem ampDistancePathLoss_sq_eq {β₀ : ℝ} (hβ : 0 ≤ β₀)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    ampDistancePathLoss β₀ p q ^ 2 = distancePathLoss β₀ p q := by
  rw [ampDistancePathLoss_def, distancePathLoss_def]
  exact Real.sq_sqrt (div_nonneg hβ (sq_nonneg _))

/-- Coordinate expansion of `distancePathLoss` in 3D Euclidean space. -/
theorem distancePathLoss_eq_div_sum_sq (β₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    distancePathLoss β₀ p q = β₀ / ∑ i : Fin 3, (p i - q i) ^ 2 := by
  rw [distancePathLoss_def, EuclideanSpace.dist_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- 3D geometry-coupled `UplinkRisChannel` obtained from `C` when the UAVs are placed at 3D
Cartesian coordinates `uavPos`, updating direct UE-UAV path losses (`βDir * distancePathLoss β₀`),
UE-RIS path losses (`distancePathLoss β₀ (uePos m) risPos`), and RIS-UAV path losses
(`distancePathLoss β₀ risPos (uavPos k)`). -/
noncomputable def channelAtUavPos (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) : UplinkRisChannel where
  numUes := C.numUes
  numUavs := C.numUavs
  numRisElements := C.numRisElements
  numPartitions := C.numPartitions
  transmitPower := C.transmitPower
  noisePower := C.noisePower
  directGain := C.directGain
  ueRisGain := C.ueRisGain
  risUavGain := C.risUavGain
  directPathLoss := fun m k ↦ βDir * distancePathLoss β₀ (uePos m) (uavPos k)
  ueRisPathLoss := fun m ↦ distancePathLoss β₀ (uePos m) risPos
  risUavPathLoss := fun k ↦ distancePathLoss β₀ risPos (uavPos k)
  transmitPower_pos := C.transmitPower_pos
  noisePower_pos := C.noisePower_pos
  directPathLoss_nonneg := fun m k ↦
    mul_nonneg hβDir (distancePathLoss_nonneg hβ₀ (uePos m) (uavPos k))
  ueRisPathLoss_nonneg := fun m ↦ distancePathLoss_nonneg hβ₀ (uePos m) risPos
  risUavPathLoss_nonneg := fun k ↦ distancePathLoss_nonneg hβ₀ risPos (uavPos k)

@[simp, grind =]
lemma channelAtUavPos_numUes (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).numUes = C.numUes := rfl

@[simp, grind =]
lemma channelAtUavPos_numUavs (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).numUavs = C.numUavs := rfl

@[simp, grind =]
lemma channelAtUavPos_numRisElements (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).numRisElements = C.numRisElements := rfl

@[simp, grind =]
lemma channelAtUavPos_numPartitions (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).numPartitions = C.numPartitions := rfl

@[simp, grind =]
lemma channelAtUavPos_transmitPower (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).transmitPower = C.transmitPower := rfl

@[simp, grind =]
lemma channelAtUavPos_noisePower (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).noisePower = C.noisePower := rfl

@[simp, grind =]
lemma channelAtUavPos_directPathLoss (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3))
    (m : Fin C.numUes) (k : Fin C.numUavs) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).directPathLoss m k =
      βDir * distancePathLoss β₀ (uePos m) (uavPos k) := rfl

@[simp, grind =]
lemma channelAtUavPos_ueRisPathLoss (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) (m : Fin C.numUes) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).ueRisPathLoss m =
      distancePathLoss β₀ (uePos m) risPos := rfl

@[simp, grind =]
lemma channelAtUavPos_risUavPathLoss (C : UplinkRisChannel) {β₀ βDir : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3)) (risPos : EuclideanSpace ℝ (Fin 3))
    (uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) (k : Fin C.numUavs) :
    (channelAtUavPos C hβ₀ hβDir uePos risPos uavPos).risUavPathLoss k =
      distancePathLoss β₀ risPos (uavPos k) := rfl

/-- Joint decision variables $(\mathbf{X}, \mathbf{Z}, \boldsymbol{\alpha}, \mathbf{u})$ for
the network connectivity maximization problem `\eqref{P0}`. -/
@[ext]
structure JointSchedule (C : UplinkRisChannel) where
  /-- Binary UE-to-RIS assignment $x_m \in \{0, 1\}$. -/
  ueAssign : Fin C.numUes → Bool
  /-- Binary RIS-to-UAV assignment $z_k \in \{0, 1\}$. -/
  uavAssign : Fin C.numUavs → Bool
  /-- Fractional RIS element allocation $\alpha_k \in [0, 1]$. -/
  alpha : Fin C.numUavs → ℝ
  /-- 3D Cartesian UAV positions $\mathbf{u}_k \in \mathbb{R}^3$. -/
  uavPos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)

/-- New RIS-assisted edge network $\mathcal{E}_{\mathrm{new}}(\boldsymbol{\alpha}, \mathbf{u},
\mathbf{X}, \mathbf{Z})$ induced by a `JointSchedule S`: each active link $(m, k)$ with
`S.ueAssign m = true` and `S.uavAssign k = true` carries SNR-based conductance
`expectedSinr (channelAtUavPos C ... S.uavPos) m k zNak (S.alpha k)`. -/
noncomputable def jointRisNetwork (C : UplinkRisChannel) {β₀ βDir zNak : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir) (hz : 0 ≤ zNak)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3)) (S : JointSchedule C) :
    ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs) where
  conductance x y :=
    match x, y with
    | Sum.inl m, Sum.inr k =>
      if S.ueAssign m && S.uavAssign k then
        expectedSinr (channelAtUavPos C hβ₀ hβDir uePos risPos S.uavPos) m k zNak (S.alpha k)
      else 0
    | Sum.inr k, Sum.inl m =>
      if S.ueAssign m && S.uavAssign k then
        expectedSinr (channelAtUavPos C hβ₀ hβDir uePos risPos S.uavPos) m k zNak (S.alpha k)
      else 0
    | _, _ => 0
  conductance_nonneg x y := by
    cases x <;> cases y <;> dsimp
    · exact le_rfl
    · split_ifs
      · exact expectedSinr_nonneg _ _ _ hz _
      · exact le_rfl
    · split_ifs
      · exact expectedSinr_nonneg _ _ _ hz _
      · exact le_rfl
    · exact le_rfl
  conductance_symm x y := by cases x <;> cases y <;> rfl
  conductance_self x := by cases x <;> rfl

/-- Updated graph $\mathcal{G}'(\boldsymbol{\alpha}, \mathbf{u}, \mathbf{X}, \mathbf{Z})$ in
`\eqref{P0}`, adding the position-dependent RIS links `jointRisNetwork` to `N_base`. -/
noncomputable def jointAugmentedNetwork (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir zNak : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir) (hz : 0 ≤ zNak)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3)) (S : JointSchedule C) :
    ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs) :=
  augmentNetwork N_base (jointRisNetwork C hβ₀ hβDir hz uePos risPos S)

/-- Objective function $\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}, \mathbf{u}, \mathbf{X},
\mathbf{Z}))$ of the joint optimization problem `\eqref{P0}` (`Globecom2027.tex`, line 368). -/
noncomputable def jointObjective (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir zNak : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir) (hz : 0 ≤ zNak)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3)) (S : JointSchedule C) : ℝ :=
  (jointAugmentedNetwork C N_base hβ₀ hβDir hz uePos risPos S).algebraicConnectivity

/-- Definitional unfolding of `jointObjective`. -/
lemma jointObjective_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir zNak : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir) (hz : 0 ≤ zNak)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3)) (S : JointSchedule C) :
    jointObjective C N_base hβ₀ hβDir hz uePos risPos S =
      (jointAugmentedNetwork C N_base hβ₀ hβDir hz uePos risPos S).algebraicConnectivity := rfl

/-- The `\eqref{P0}` objective `jointObjective` is always at least the base Fiedler value
$\lambda_2(\mathbf{L})$. -/
theorem jointObjective_ge_base (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir zNak : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir) (hz : 0 ≤ zNak)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3)) (S : JointSchedule C) :
    N_base.algebraicConnectivity ≤ jointObjective C N_base hβ₀ hβDir hz uePos risPos S :=
  fiedlerValue_augmentNetwork_ge N_base _

/-- Static-channel specialization of `\eqref{P0}` feasibility when UAV positions are already
fixed in `C`. -/
def IsStaticJointFeasible (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (zNak γTh : ℝ) (S : JointSchedule C) : Prop :=
  (Finset.univ.filter fun m ↦ S.ueAssign m).card ≤ 1 ∧
    1 ≤ (Finset.univ.filter fun k ↦ S.uavAssign k).card ∧
    (Finset.univ.filter fun k ↦ S.uavAssign k).card ≤ C.numPartitions ∧
    (∀ k, 0 ≤ S.alpha k ∧ S.alpha k ≤ 1) ∧
    (∀ k, S.uavAssign k = false → S.alpha k = 0) ∧
    (∑ k : Fin C.numUavs, S.alpha k) ≤ 1 ∧
    (∀ m k, S.ueAssign m = true → S.uavAssign k = true →
      nodeReliability N_base (Sum.inr k) * γTh ≤ expectedSinr C m k zNak (S.alpha k))

/-- Definitional unfolding of `IsStaticJointFeasible`. -/
lemma isStaticJointFeasible_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (zNak γTh : ℝ) (S : JointSchedule C) :
    IsStaticJointFeasible C N_base zNak γTh S =
      ((Finset.univ.filter fun m ↦ S.ueAssign m).card ≤ 1 ∧
        1 ≤ (Finset.univ.filter fun k ↦ S.uavAssign k).card ∧
        (Finset.univ.filter fun k ↦ S.uavAssign k).card ≤ C.numPartitions ∧
        (∀ k, 0 ≤ S.alpha k ∧ S.alpha k ≤ 1) ∧
        (∀ k, S.uavAssign k = false → S.alpha k = 0) ∧
        (∑ k : Fin C.numUavs, S.alpha k) ≤ 1 ∧
        (∀ m k, S.ueAssign m = true → S.uavAssign k = true →
          nodeReliability N_base (Sum.inr k) * γTh ≤ expectedSinr C m k zNak (S.alpha k))) := rfl

/-- Full 3D geometry-coupled feasibility predicate for `\eqref{P0}` (`Globecom2027.tex`,
lines 368–376): single-UE RIS association $\sum_m x_m \le 1$, UAV RIS link budget
$1 \le \sum_k z_k \le K_{\mathrm{RIS}}$, valid RIS element partition $0 \le \alpha_k \le 1$ with
$\sum_k \alpha_k \le 1$, distinct 3D node positions (`S.uavPos k ≠ risPos` and `S.uavPos k ≠
uePos m`), and per-UAV SINR constraints $\mathrm{SINR}_k(\alpha_k, \mathbf{u}) \ge \mathcal{R}_k
\gamma_{\mathrm{th}}$ evaluated on `channelAtUavPos C hβ₀ hβDir uePos risPos S.uavPos`. -/
def IsJointFeasible (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3))
    (zNak γTh : ℝ) (S : JointSchedule C) : Prop :=
  (∀ m k, S.ueAssign m = true → S.uavAssign k = true →
      S.uavPos k ≠ risPos ∧ S.uavPos k ≠ uePos m) ∧
    IsStaticJointFeasible (channelAtUavPos C hβ₀ hβDir uePos risPos S.uavPos)
      N_base zNak γTh
      { ueAssign := S.ueAssign
        uavAssign := S.uavAssign
        alpha := S.alpha
        uavPos := S.uavPos }

/-- Definitional unfolding of `IsJointFeasible`. -/
lemma isJointFeasible_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {β₀ βDir : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3))
    (zNak γTh : ℝ) (S : JointSchedule C) :
    IsJointFeasible C N_base hβ₀ hβDir uePos risPos zNak γTh S =
      ((∀ m k, S.ueAssign m = true → S.uavAssign k = true →
          S.uavPos k ≠ risPos ∧ S.uavPos k ≠ uePos m) ∧
        IsStaticJointFeasible (channelAtUavPos C hβ₀ hβDir uePos risPos S.uavPos)
          N_base zNak γTh
          { ueAssign := S.ueAssign
            uavAssign := S.uavAssign
            alpha := S.alpha
            uavPos := S.uavPos }) := rfl

end PathLossAndJointP0

/-! ### 4. Variational Rayleigh Formulation (`\eqref{norm}`–`\eqref{convex}`) -/

section VariationalRayleigh

variable {V : Type*} [Fintype V]

/-- Variational Rayleigh infimum characterization `\eqref{norm}`:
$$\lambda_2(\mathbf{L}) = \inf \left\{ \mathbf{v}^T \mathbf{L} \mathbf{v} :
\|\mathbf{v}\|_2 = 1,\, \mathbf{1}^T \mathbf{v} = 0 \right\}.$$ -/
theorem fiedlerValue_eq_sInf_rayleigh (L : Matrix V V ℝ) :
    Matrix.fiedlerValue L =
      sInf {r : ℝ | ∃ v : V → ℝ, (∑ x : V, v x ^ 2) = 1 ∧ (∑ x : V, v x) = 0 ∧
        r = v ⬝ᵥ L.mulVec v} :=
  Matrix.fiedlerValue_def L

/-- Minimum attainment `\eqref{convex}`: for `|V| ≥ 2` and any symmetric matrix `L` with
`L.mulVec 1 = 0`, `Matrix.fiedlerValue L` is the least element of the Rayleigh set. -/
theorem fiedlerValue_isLeast_rayleigh [Nontrivial V] {L : Matrix V V ℝ}
    (hL : L.IsSymm) (hL1 : L.mulVec (1 : V → ℝ) = 0) :
    IsLeast {r : ℝ | ∃ v : V → ℝ, (∑ x : V, v x ^ 2) = 1 ∧ (∑ x : V, v x) = 0 ∧
        r = v ⬝ᵥ L.mulVec v}
      (Matrix.fiedlerValue L) :=
  Matrix.isLeast_fiedlerValue hL hL1

end VariationalRayleigh

/-! ### 5. Concrete Weighted Graph Witnesses -/

/-- Concrete 3-vertex, 2-edge weighted path graph $0 - 2 - 1$ instantiating `WeightedEdgeList`
and `networkOfEdgeList`. -/
def sampleEdgeList : WeightedEdgeList (Fin 3) where
  numEdges := 2
  fst := ![0, 2]
  snd := ![2, 1]
  ne := fun e ↦ by fin_cases e <;> decide
  weight := ![1, 1]
  weight_nonneg := fun e ↦ by fin_cases e <;> norm_num

/-- Concrete 3-vertex weighted path network induced by `sampleEdgeList`. -/
def samplePathNetwork : ElectricalNetwork.ResistorNetwork (Fin 3) :=
  networkOfEdgeList sampleEdgeList

/-- On `samplePathNetwork`, deleting the middle vertex `2` leaves a disconnected 2-vertex graph
with node reliability `0`. -/
theorem samplePathNetwork_nodeReliability_middle :
    nodeReliability samplePathNetwork 2 = 0 := by
  rw [nodeReliability_def]
  have hnc : ¬ (deleteVertexNetwork samplePathNetwork 2).Connected := by
    intro hconn
    have hreach := hconn.preconnected ⟨0, by decide⟩ ⟨1, by decide⟩
    rcases hreach with ⟨w⟩
    have hinv : ∀ {a b : {x : Fin 3 // x ≠ 2}},
        (deleteVertexNetwork samplePathNetwork 2).supportGraph.Walk a b →
          (a.1 = 0 ↔ b.1 = 0) := by
      intro a b w'
      induction w' with
      | nil => rfl
      | @cons x y z hadj _ ih =>
        have hcond : 0 < (deleteVertexNetwork samplePathNetwork 2).conductance x y := hadj
        have hxy : x.1 = 0 ↔ y.1 = 0 := by
          fin_cases x <;> fin_cases y <;>
            simp [samplePathNetwork, sampleEdgeList] at hcond ⊢
        exact hxy.trans ih
    have h01 := (hinv w).mp rfl
    exact absurd h01 (by decide)
  have : Nontrivial {x : Fin 3 // x ≠ 2} := ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  have hpos := (deleteVertexNetwork samplePathNetwork 2).algebraicConnectivity_pos_iff_connected
  have hle : (deleteVertexNetwork samplePathNetwork 2).algebraicConnectivity ≤ 0 := by
    by_contra hgt
    exact hnc (hpos.mp (not_le.mp hgt))
  exact le_antisymm hle (deleteVertexNetwork samplePathNetwork 2).algebraicConnectivity_nonneg

/-- Concrete 5-vertex (2 UEs, 3 UAVs) wireless network built from `snrThresholdNetwork`, where
the three UAVs form a triangle and both UEs connect directly to UAVs `0` and `1` respectively. -/
noncomputable def sampleUavNetwork : ElectricalNetwork.ResistorNetwork (Fin 2 ⊕ Fin 3) :=
  snrThresholdNetwork
    (fun m k ↦ if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 80 else 50)
    (fun k₁ k₂ ↦ if k₁ = k₂ then 0 else 80)
    70 75
    (fun _ _ ↦ 2)
    (fun _ _ ↦ 3)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun k₁ k₂ ↦ by by_cases h : k₁ = k₂ <;> simp [h, eq_comm])
    (fun _ _ ↦ rfl)

/-- On `sampleUavNetwork`, removing `UAV_2` leaves the remaining 4-node network connected with
strictly positive reliability $\mathcal{R}_2 > 0$. -/
theorem sampleUavNetwork_reliability_uav2_pos :
    0 < nodeReliability sampleUavNetwork (Sum.inr 2) := by
  rw [nodeReliability_pos_iff_connected (by simp)]
  have : Nonempty {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2} := ⟨⟨Sum.inr 0, by decide⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have hwalk : ∀ x : {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2},
      (deleteVertexNetwork sampleUavNetwork (Sum.inr 2)).supportGraph.Reachable
        x ⟨Sum.inr 0, by decide⟩ := fun x ↦ by
    rcases x with ⟨v, hv⟩
    rcases v with m | k
    · fin_cases m
      · exact SimpleGraph.Adj.reachable (by simp [sampleUavNetwork]; norm_num)
      · have h1 : (deleteVertexNetwork sampleUavNetwork (Sum.inr 2)).supportGraph.Adj
            ⟨Sum.inl 1, hv⟩ ⟨Sum.inr 1, by decide⟩ := by
          simp [sampleUavNetwork]; norm_num
        have h2 : (deleteVertexNetwork sampleUavNetwork (Sum.inr 2)).supportGraph.Adj
            ⟨Sum.inr 1, by decide⟩ ⟨Sum.inr 0, by decide⟩ := by
          simp [sampleUavNetwork]; norm_num
        exact h1.reachable.trans h2.reachable
    · fin_cases k
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [sampleUavNetwork]; norm_num)
      · exact False.elim (hv rfl)
  exact (hwalk a).trans (hwalk b).symm

end Papers.arxiv_2606_11523
