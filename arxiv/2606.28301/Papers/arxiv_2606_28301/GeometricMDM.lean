module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MDMNeighborhoods
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Balanced Parallel MDM-VGB Markov Chains

Formalization of the clean geometric balanced MDM-VGB Markov chain (`λ ≥ 0`): symmetric
conductance weights (`bgMdmEdgeWeight`), Markov kernels (`bgMdmMoveKernel`,
`bgMdmMoveKernel_real_child`, `bgMdmMoveKernel_real_parent`, `bgMdmLazyKernel`),
stationarity and exact leaf-conditioned target law (`thm:bg_mdm_stationarity`,
`thm:main_exact_leaf_law`), exact directional masses (`prop:bg_mdm_directional_masses`), and
canonical depth anchor (`rem:bg_mdm_canonical_anchor`).

## Source correspondence

From `arXiv:2606.28301v1`:
- `appendix/balanced_parallel_mdms.tex`: `\label{def:bg_mdm_edge_weights}`,
  `\label{thm:bg_mdm_stationarity}`, `\label{prop:bg_mdm_directional_masses}`,
  `\label{rem:bg_mdm_canonical_anchor}`.
- `main/main_results.tex`: `\label{def:bg_aoar_edge_weights main}`,
  `\label{def:main_geometric_balanced_mdm}`, `\label{thm:main_exact_leaf_law}`.
-/

public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### Geometric Balanced MDM-VGB (`λ ≥ 0`) -/

section GeometricBalancedMDM

/-- Backward local weight `w_{BGM,bwd}(z → u)` for geometric balanced MDM-VGB. -/
noncomputable def bgMdmBwdWeight {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ) (lam : ℝ)
    (z u : MaskedState n V) : ℝ :=
  if isLeaf z then mdmLocalBwdWeight vHat z u else mdmLocalBwdWeight vHat z u * vHat u ^ lam

theorem bgMdmBwdWeight_def {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ) (lam : ℝ)
    (z u : MaskedState n V) :
    bgMdmBwdWeight vHat lam z u =
      if isLeaf z then mdmLocalBwdWeight vHat z u
      else mdmLocalBwdWeight vHat z u * vHat u ^ lam := by rfl

theorem bgMdmBwdWeight_nonneg {n : ℕ} {V : Type*} {vHat : MaskedState n V → ℝ}
    (hv : ∀ z, 0 ≤ vHat z) (lam : ℝ) (z u : MaskedState n V) :
    0 ≤ bgMdmBwdWeight vHat lam z u := by
  rw [bgMdmBwdWeight_def]
  split_ifs
  · exact mdmLocalBwdWeight_nonneg hv z u
  · exact mul_nonneg (mdmLocalBwdWeight_nonneg hv z u) (Real.rpow_nonneg (hv u) lam)

@[simp] theorem bgMdmBwdWeight_zero_eq_mdmLocalBwdWeight {n : ℕ} {V : Type*}
    (vHat : MaskedState n V → ℝ) : bgMdmBwdWeight vHat 0 = mdmLocalBwdWeight vHat := by
  ext z u; simp [bgMdmBwdWeight_def]

/-- Size-`r` backward local mass `B_{λ,r}(z)` for clean geometric balanced MDM-VGB. -/
noncomputable def bgMdmBwdMassOfSize {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (z : MaskedState n V) (r : ℕ) : ℝ :=
  ∑ A ∈ mdmBackwardBlocks z r, bgMdmBwdWeight vHat lam z (remaskBlock z A)

theorem bgMdmBwdMassOfSize_def {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ) (lam : ℝ)
    (z : MaskedState n V) (r : ℕ) :
    bgMdmBwdMassOfSize vHat lam z r =
      ∑ A ∈ mdmBackwardBlocks z r, bgMdmBwdWeight vHat lam z (remaskBlock z A) := by rfl

private lemma depth_eq_sub_of_isLeaf_of_mdmBlockEdge {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} (h : mdmBlockEdge blockSizes p c) (hc : isLeaf c) :
    depth p = n - (revealedSet c \ revealedSet p).card := by
  have hadd := depth_add_sdiff_of_mdmBlockEdge h
  rw [depth_eq_iff_isLeaf.mpr hc] at hadd; omega

section BgWeightedGraph

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric clean geometric balanced MDM edge weight `f_BGM(z, u)` (`ℝ≥0`-valued). -/
noncomputable def bgMdmEdgeWeight (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z u : MaskedState n V) : ℝ≥0 :=
  max
    (if mdmBlockEdge blockSizes z u ∧ z ∈ reachableStates piRef ∧ u ∈ reachableStates piRef
      then let r := (revealedSet u \ revealedSet z).card
        Real.toNNReal (if isLeaf u then sCoeff n (n - r) r * tiltedMass piRef tau u
          else sCoeff n (depth z) r * (refMass piRef u * vHat u) * vHat z ^ lam)
      else 0)
    (if mdmBlockEdge blockSizes u z ∧ u ∈ reachableStates piRef ∧ z ∈ reachableStates piRef
      then let r := (revealedSet z \ revealedSet u).card
        Real.toNNReal (if isLeaf z then sCoeff n (n - r) r * tiltedMass piRef tau z
          else sCoeff n (depth u) r * (refMass piRef z * vHat z) * vHat u ^ lam)
      else 0)

theorem bgMdmEdgeWeight_def (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z u : MaskedState n V) :
    bgMdmEdgeWeight piRef tau blockSizes vHat lam z u =
      max
        (if mdmBlockEdge blockSizes z u ∧ z ∈ reachableStates piRef ∧ u ∈ reachableStates piRef
          then let r := (revealedSet u \ revealedSet z).card
            Real.toNNReal (if isLeaf u then sCoeff n (n - r) r * tiltedMass piRef tau u
              else sCoeff n (depth z) r * (refMass piRef u * vHat u) * vHat z ^ lam)
          else 0)
        (if mdmBlockEdge blockSizes u z ∧ u ∈ reachableStates piRef ∧ z ∈ reachableStates piRef
          then let r := (revealedSet z \ revealedSet u).card
            Real.toNNReal (if isLeaf z then sCoeff n (n - r) r * tiltedMass piRef tau z
              else sCoeff n (depth u) r * (refMass piRef z * vHat z) * vHat u ^ lam)
          else 0) := by rfl

theorem isConductanceNetwork_bgMdmEdgeWeight (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) (lam : ℝ) :
    IsConductanceNetwork (bgMdmEdgeWeight piRef tau blockSizes vHat lam) := by
  rw [isConductanceNetwork_iff]
  intro z u
  rw [bgMdmEdgeWeight_def, bgMdmEdgeWeight_def, max_comm]

/-- Forward local weight `w_{BGM,fwd}(z → u)` for geometric balanced MDM-VGB. -/
noncomputable def bgMdmFwdWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (z u : MaskedState n V) : ℝ :=
  if isLeaf u then mdmLocalFwdWeight piRef vHat z u
  else vHat z ^ lam * mdmLocalFwdWeight piRef vHat z u

theorem bgMdmFwdWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (z u : MaskedState n V) :
    bgMdmFwdWeight piRef vHat lam z u =
      if isLeaf u then mdmLocalFwdWeight piRef vHat z u
      else vHat z ^ lam * mdmLocalFwdWeight piRef vHat z u := by rfl

theorem bgMdmFwdWeight_nonneg {piRef : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (hv : ∀ z, 0 ≤ vHat z) (lam : ℝ) (z u : MaskedState n V) :
    0 ≤ bgMdmFwdWeight piRef vHat lam z u := by
  rw [bgMdmFwdWeight_def]
  split_ifs
  · exact mdmLocalFwdWeight_nonneg hpi hv z u
  · exact mul_nonneg (Real.rpow_nonneg (hv z) lam) (mdmLocalFwdWeight_nonneg hpi hv z u)

@[simp] theorem bgMdmFwdWeight_zero_eq_mdmLocalFwdWeight (piRef : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) : bgMdmFwdWeight piRef vHat 0 = mdmLocalFwdWeight piRef vHat := by
  ext z u; simp [bgMdmFwdWeight_def]

/-- Combined local transition weight `w_BGM(z → u)` across `N_MDM(z)`. -/
noncomputable def bgMdmLocalWeight (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z u : MaskedState n V) : ℝ :=
  if u ∈ mdmChildren piRef blockSizes z then bgMdmFwdWeight piRef vHat lam z u
  else if u ∈ mdmParents blockSizes z then bgMdmBwdWeight vHat lam z u
  else 0

theorem bgMdmLocalWeight_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z u : MaskedState n V) :
    bgMdmLocalWeight piRef blockSizes vHat lam z u =
      if u ∈ mdmChildren piRef blockSizes z then bgMdmFwdWeight piRef vHat lam z u
      else if u ∈ mdmParents blockSizes z then bgMdmBwdWeight vHat lam z u
      else 0 := by rfl

/-- Total local normalizing weight `W_BGM(z) = F_BGM(z) + B_BGM(z)`. -/
noncomputable def bgMdmTotalWeight (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z : MaskedState n V) : ℝ :=
  (∑ u ∈ mdmChildren piRef blockSizes z, bgMdmFwdWeight piRef vHat lam z u) +
    ∑ u ∈ mdmParents blockSizes z, bgMdmBwdWeight vHat lam z u

theorem bgMdmTotalWeight_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgMdmTotalWeight piRef blockSizes vHat lam z =
      (∑ u ∈ mdmChildren piRef blockSizes z, bgMdmFwdWeight piRef vHat lam z u) +
        ∑ u ∈ mdmParents blockSizes z, bgMdmBwdWeight vHat lam z u := by rfl

theorem bgMdmTotalWeight_eq_sum_neighbors (piRef : LeafSeq n V → ℝ) {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (vHat : MaskedState n V → ℝ) (lam : ℝ)
    (z : MaskedState n V) :
    ∑ u ∈ mdmNeighbors piRef blockSizes z, bgMdmLocalWeight piRef blockSizes vHat lam z u =
      bgMdmTotalWeight piRef blockSizes vHat lam z := by
  rw [mdmNeighbors_def, Finset.sum_union (disjoint_mdmChildren_mdmParents piRef hpos z),
    bgMdmTotalWeight_def]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [bgMdmLocalWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hnot : u ∉ mdmChildren piRef blockSizes z :=
      Finset.disjoint_right.mp (disjoint_mdmChildren_mdmParents piRef hpos z) hu
    rw [bgMdmLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hu h]

/-- Size-`r` forward local mass `F_{λ,r}(z)` for clean geometric balanced MDM-VGB. -/
noncomputable def bgMdmFwdMassOfSize (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (z : MaskedState n V) (r : ℕ) : ℝ :=
  ∑ A ∈ mdmForwardBlocks z r, ∑ aA : A → V,
    if revealBlock z A aA ∈ reachableStates piRef then
      bgMdmFwdWeight piRef vHat lam z (revealBlock z A aA)
    else 0

theorem bgMdmFwdMassOfSize_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (z : MaskedState n V) (r : ℕ) :
    bgMdmFwdMassOfSize piRef vHat lam z r =
      ∑ A ∈ mdmForwardBlocks z r, ∑ aA : A → V,
        if revealBlock z A aA ∈ reachableStates piRef then
          bgMdmFwdWeight piRef vHat lam z (revealBlock z A aA)
        else 0 := by rfl

private lemma tiltedMass_eq_refMass_mul_of_isLeaf {piRef tau : LeafSeq n V → ℝ}
    {vHat : MaskedState n V → ℝ} (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    {c : MaskedState n V} (hc : isLeaf c) : tiltedMass piRef tau c = refMass piRef c * vHat c := by
  rcases exists_embedLeaf_of_isLeaf hc with ⟨y, rfl⟩
  rw [tiltedMass_embedLeaf, refMass_embedLeaf, hleaf y]

lemma bgMdmFwdTerm_nonneg {piRef tau : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hv : ∀ w, 0 ≤ vHat w) (lam : ℝ)
    (z u : MaskedState n V) (r : ℕ) :
    0 ≤ if isLeaf u then sCoeff n (n - r) r * tiltedMass piRef tau u
      else sCoeff n (depth z) r * (refMass piRef u * vHat u) * vHat z ^ lam := by
  split_ifs
  · exact mul_nonneg (sCoeff_nonneg _ _ _) (tiltedMass_nonneg hpi htau u)
  · exact mul_nonneg (mul_nonneg (sCoeff_nonneg _ _ _)
      (mul_nonneg (refMass_nonneg hpi u) (hv u))) (Real.rpow_nonneg (hv z) lam)

private lemma bgMdmEdgeWeight_eq_zero_of_not {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (vHat : MaskedState n V → ℝ) (lam : ℝ) {z u : MaskedState n V}
    (hf : ¬ (mdmBlockEdge blockSizes z u ∧
      z ∈ reachableStates piRef ∧ u ∈ reachableStates piRef))
    (hb : ¬ (mdmBlockEdge blockSizes u z ∧
      u ∈ reachableStates piRef ∧ z ∈ reachableStates piRef)) :
    (bgMdmEdgeWeight piRef tau blockSizes vHat lam z u : ℝ) = 0 := by
  rw [bgMdmEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hf,
    ite_eq_right_iff.mpr fun h ↦ absurd h hb, max_self, NNReal.coe_zero]

lemma bgMdmEdgeWeight_eq_zero_of_not_mem_neighbors {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (vHat : MaskedState n V → ℝ) (lam : ℝ) {z u : MaskedState n V}
    (hu : u ∉ mdmNeighbors piRef blockSizes z) :
    (bgMdmEdgeWeight piRef tau blockSizes vHat lam z u : ℝ) = 0 :=
  bgMdmEdgeWeight_eq_zero_of_not vHat lam
    (fun h ↦ hu (mem_mdmNeighbors_iff.mpr (Or.inl (mem_mdmChildren_iff.mpr ⟨h.2.2, h.1⟩))))
    (fun h ↦ hu (mem_mdmNeighbors_iff.mpr (Or.inr (mem_mdmParents_iff.mpr h.1))))

theorem bgMdmEdgeWeight_eq_refMass_mul_localWeight {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y) (lam : ℝ)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) (u : MaskedState n V) :
    (bgMdmEdgeWeight piRef tau blockSizes vHat lam z u : ℝ) =
      refMass piRef z * bgMdmLocalWeight piRef blockSizes vHat lam z u := by
  have hzpos : 0 < refMass piRef z := mem_reachableStates_iff.mp hz
  by_cases huc : u ∈ mdmChildren piRef blockSizes z
  · have hmem := mem_mdmChildren_iff.mp huc
    have hnotb : ¬ (mdmBlockEdge blockSizes u z ∧
        u ∈ reachableStates piRef ∧ z ∈ reachableStates piRef) := fun h ↦
      mdmBlockEdge_asymm hpos hmem.2 h.1
    rw [bgMdmEdgeWeight_def, bgMdmLocalWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd huc h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem.2, hz, hmem.1⟩ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnotb, max_eq_left zero_le,
      Real.coe_toNNReal _ (bgMdmFwdTerm_nonneg hpi htau hv lam z u _),
      bgMdmFwdWeight_def, mdmLocalFwdWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hzpos.ne']
    split_ifs with hlu
    · rw [tiltedMass_eq_refMass_mul_of_isLeaf hleaf hlu,
        depth_eq_sub_of_isLeaf_of_mdmBlockEdge hmem.2 hlu]
      field_simp [hzpos.ne']
    · field_simp [hzpos.ne']
  · by_cases hup : u ∈ mdmParents blockSizes z
    · have hedge := mem_mdmParents_iff.mp hup
      have hreachu := mem_reachableStates_of_mem_mdmParents hpi hz hup
      have hnotf : ¬ (mdmBlockEdge blockSizes z u ∧
          z ∈ reachableStates piRef ∧ u ∈ reachableStates piRef) := fun h ↦
        mdmBlockEdge_asymm hpos hedge h.1
      rw [bgMdmEdgeWeight_def, bgMdmLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h huc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnotf,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hedge, hreachu, hz⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hup h, max_eq_right zero_le,
        Real.coe_toNNReal _ (bgMdmFwdTerm_nonneg hpi htau hv lam u z _),
        bgMdmBwdWeight_def, mdmLocalBwdWeight_def]
      have hdepth : depth u = depth z - (revealedSet z \ revealedSet u).card := by
        have hadd := depth_add_sdiff_of_mdmBlockEdge hedge; omega
      split_ifs with hlz
      · rw [tiltedMass_eq_refMass_mul_of_isLeaf hleaf hlz, depth_eq_iff_isLeaf.mpr hlz]; ring
      · rw [hdepth]; ring
    · rw [bgMdmEdgeWeight_eq_zero_of_not vHat lam
          (fun h ↦ huc (mem_mdmChildren_iff.mpr ⟨h.2.2, h.1⟩))
          (fun h ↦ hup (mem_mdmParents_iff.mpr h.1)),
        bgMdmLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h huc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hup, mul_zero]

theorem vertexConductance_bgMdmEdgeWeight_of_notMem (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) (lam : ℝ) {z : MaskedState n V}
    (hz : z ∉ reachableStates piRef) :
    vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) z = 0 := by
  rw [vertexConductance_def]
  exact Finset.sum_eq_zero fun u _ ↦
    bgMdmEdgeWeight_eq_zero_of_not vHat lam (fun h ↦ hz h.2.1) (fun h ↦ hz h.2.2)

theorem vertexConductance_bgMdmEdgeWeight {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (htau : ∀ y, 0 ≤ tau y) (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (lam : ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef) :
    vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) z =
      refMass piRef z * bgMdmTotalWeight piRef blockSizes vHat lam z := by
  rw [vertexConductance_def, ← Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
    bgMdmEdgeWeight_eq_zero_of_not_mem_neighbors vHat lam hu]
  calc ∑ u ∈ mdmNeighbors piRef blockSizes z,
        (bgMdmEdgeWeight piRef tau blockSizes vHat lam z u : ℝ)
      = ∑ u ∈ mdmNeighbors piRef blockSizes z,
          refMass piRef z * bgMdmLocalWeight piRef blockSizes vHat lam z u :=
        Finset.sum_congr rfl fun u _ ↦
          bgMdmEdgeWeight_eq_refMass_mul_localWeight hpos hpi htau hv hleaf lam hz u
    _ = refMass piRef z * bgMdmTotalWeight piRef blockSizes vHat lam z := by
        rw [← Finset.mul_sum, bgMdmTotalWeight_eq_sum_neighbors piRef hpos]

theorem vertexConductance_bgMdmEdgeWeight_embedLeaf {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (y : LeafSeq n V) :
    vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) (embedLeaf y) =
      (piRef y * tau y) * mdmLeafMultiplier n blockSizes := by
  by_cases hy : embedLeaf y ∈ reachableStates piRef
  · have hsub : vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) (embedLeaf y) =
        ∑ u ∈ mdmParents blockSizes (embedLeaf y),
          (bgMdmEdgeWeight piRef tau blockSizes vHat lam (embedLeaf y) u : ℝ) := by
      rw [vertexConductance_def]
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
      refine bgMdmEdgeWeight_eq_zero_of_not vHat lam (fun h ↦ ?_)
        (fun h ↦ hu (mem_mdmParents_iff.mpr h.1))
      rcases mdmBlockEdge_iff_exists_revealBlock.mp h.1 with ⟨r, hr, A, hA, _, _⟩
      rw [mem_mdmForwardBlocks_iff, revealedSet_embedLeaf] at hA
      have hr1 := hpos r hr
      have hAe : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Finset.disjoint_left.mp hA.1 (Finset.mem_univ i) hi
      rw [hAe, Finset.card_empty] at hA; omega
    rw [hsub, sum_mdmParents]
    have hterm : ∀ r ∈ blockSizes, ∀ A ∈ mdmBackwardBlocks (embedLeaf y) r,
        (bgMdmEdgeWeight piRef tau blockSizes vHat lam (embedLeaf y)
          (remaskBlock (embedLeaf y) A) : ℝ) = sCoeff n (n - r) r * (piRef y * tau y) := by
      intro r hr A hA
      rw [mem_mdmBackwardBlocks_iff] at hA
      have hedge := mdmBlockEdge_remaskBlock hA.1 (hA.2 ▸ hr)
      have hnotf : ¬ (mdmBlockEdge blockSizes (embedLeaf y) (remaskBlock (embedLeaf y) A) ∧
          embedLeaf y ∈ reachableStates piRef ∧
          remaskBlock (embedLeaf y) A ∈ reachableStates piRef) := fun h ↦
        mdmBlockEdge_asymm hpos hedge h.1
      rw [bgMdmEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotf,
        ite_eq_left_iff.mpr fun h ↦
          absurd ⟨hedge, remaskBlock_mem_reachableStates hpi hy A, hy⟩ h,
        max_eq_right zero_le]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (isLeaf_embedLeaf y) h,
        sdiff_revealedSet_remaskBlock hA.1, hA.2, tiltedMass_embedLeaf,
        Real.coe_toNNReal _ (mul_nonneg (sCoeff_nonneg _ _ _) (mul_nonneg (hpi y) (htau y)))]
    calc ∑ r ∈ blockSizes, ∑ A ∈ mdmBackwardBlocks (embedLeaf y) r,
          (bgMdmEdgeWeight piRef tau blockSizes vHat lam (embedLeaf y)
            (remaskBlock (embedLeaf y) A) : ℝ)
        = ∑ r ∈ blockSizes, ∑ _A ∈ mdmBackwardBlocks (embedLeaf y) r,
            sCoeff n (n - r) r * (piRef y * tau y) :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun A hA ↦ hterm r hr A hA
      _ = ∑ r ∈ blockSizes, ((Nat.choose n r : ℝ) * sCoeff n (n - r) r) * (piRef y * tau y) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_const, card_mdmBackwardBlocks, depth_embedLeaf, nsmul_eq_mul]; ring
      _ = (piRef y * tau y) * mdmLeafMultiplier n blockSizes := by
          rw [← Finset.sum_mul, mdmLeafMultiplier_eq_sum_all, mul_comm]
  · rw [vertexConductance_bgMdmEdgeWeight_of_notMem piRef tau blockSizes vHat lam hy]
    have hpi0 : piRef y = 0 := by
      have hle : refMass piRef (embedLeaf y) ≤ 0 := by simpa [mem_reachableStates_iff] using hy
      rw [refMass_embedLeaf] at hle; exact le_antisymm hle (hpi y)
    simp [hpi0]

theorem totalConductance_bgMdmEdgeWeight_pos {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (hn : 0 < n) (h1 : 1 ∈ blockSizes)
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (vHat : MaskedState n V → ℝ) (lam : ℝ)
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau) :
    0 < totalConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) := by
  have hleaf_sum : ∑ y : LeafSeq n V,
      vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) (embedLeaf y) =
      normConst piRef tau * mdmLeafMultiplier n blockSizes := by
    simp_rw [vertexConductance_bgMdmEdgeWeight_embedLeaf hpos vHat lam hpi htau,
      ← Finset.sum_mul, ← normConst_def]
  have hsub : ∑ y : LeafSeq n V,
      vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) (embedLeaf y) ≤
      totalConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) := by
    rw [totalConductance_def, ← Finset.sum_image (f := fun z ↦
        vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) z)
      (fun _ _ _ _ h ↦ embedLeaf_injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦
      vertexConductance_nonneg _ z
  exact lt_of_lt_of_le (hleaf_sum ▸ mul_pos hZ (mdmLeafMultiplier_pos hn h1)) hsub

/-- Normalized stationary probability measure `μ_BGM` on `MaskedState n V`. -/
noncomputable def bgMdmStationary [MeasurableSpace (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ)
    (lam : ℝ) : Measure (MaskedState n V) :=
  (ENNReal.ofReal (totalConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam)))⁻¹ •
    conductanceMeasure (bgMdmEdgeWeight piRef tau blockSizes vHat lam)

theorem bgMdmStationary_def [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) (lam : ℝ) :
    bgMdmStationary piRef tau blockSizes vHat lam =
      (ENNReal.ofReal (totalConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam)))⁻¹ •
        conductanceMeasure (bgMdmEdgeWeight piRef tau blockSizes vHat lam) := by rfl

end BgWeightedGraph

section MeasureHelpers

private lemma isReversible_smul_measure {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {κ : Kernel S S} {μ : Measure S}
    (hrev : κ.IsReversible μ) (a : ℝ≥0∞) : κ.IsReversible (a • μ) := by
  rw [Kernel.isReversible_iff_singleton] at hrev ⊢
  intro x y; simp only [smul_apply, smul_eq_mul, mul_assoc, hrev x y]

variable {n : ℕ} {V : Type*} [Fintype V]
  [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]

private lemma measureReal_leafSet (μ : Measure (MaskedState n V)) [IsFiniteMeasure μ] :
    μ.real {z : MaskedState n V | isLeaf z} = ∑ y : LeafSeq n V, μ.real {embedLeaf y} := by
  have hset : {z : MaskedState n V | isLeaf z} =
      ⋃ y ∈ (Finset.univ : Finset (LeafSeq n V)), {embedLeaf y} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_singleton_iff,
      exists_prop, true_and]
    exact ⟨fun hz ↦ let ⟨y, hy⟩ := exists_embedLeaf_of_isLeaf hz; ⟨y, hy.symm⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ isLeaf_embedLeaf y⟩
  rw [Measure.real, hset, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ {embedLeaf y})]; rfl
  · intro y₁ _ y₂ _ hne; exact Set.disjoint_singleton.mpr fun heq ↦ hne (embedLeaf_injective heq)
  · intro y _; exact measurableSet_singleton (embedLeaf y)

private lemma conductance_exact_leaf_law (piRef tau : LeafSeq n V → ℝ)
    (c : MaskedState n V → MaskedState n V → ℝ≥0) (leafMult : ℝ)
    (hZ : 0 < normConst piRef tau) (hmult : 0 < leafMult)
    (hleaf : ∀ y : LeafSeq n V, vertexConductance c (embedLeaf y) = (piRef y * tau y) * leafMult)
    (htot : 0 < totalConductance c) :
    let μ := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    IsProbabilityMeasure μ ∧ 0 < μ.real {z : MaskedState n V | isLeaf z} ∧
      ∀ y : LeafSeq n V, μ.real {embedLeaf y} / μ.real {z : MaskedState n V | isLeaf z} =
        tiltedTarget piRef tau y := by
  intro μ
  have hprob := isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hreal_sing : ∀ z : MaskedState n V,
      μ.real {z} = vertexConductance c z / totalConductance c := fun z ↦ by
    rw [Measure.real, smul_apply, smul_eq_mul, conductanceMeasure_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (vertexConductance_nonneg c z),
      ENNReal.toReal_ofReal htot.le, div_eq_inv_mul]
  have hleaf_mass : μ.real {z : MaskedState n V | isLeaf z} =
      (normConst piRef tau * leafMult) / totalConductance c := by
    rw [measureReal_leafSet μ]
    simp_rw [hreal_sing, hleaf, ← Finset.sum_div, ← Finset.sum_mul, ← normConst_def]
  have hleaf_pos : 0 < μ.real {z : MaskedState n V | isLeaf z} := by
    rw [hleaf_mass]; exact div_pos (mul_pos hZ hmult) htot
  refine ⟨hprob, hleaf_pos, fun y ↦ ?_⟩
  rw [hreal_sing (embedLeaf y), hleaf y, hleaf_mass, tiltedTarget_eq_div hZ.ne']
  field_simp [htot.ne', hmult.ne', hZ.ne']

end MeasureHelpers

section BgKernels

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]

/-- Non-lazy geometric balanced MDM-VGB move kernel `K_BGM`. -/
noncomputable def bgMdmMoveKernel (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) : Kernel (MaskedState n V) (MaskedState n V) :=
  Kernel.ofFunOfCountable fun z ↦
    if z ∈ reachableStates piRef ∧ 0 < bgMdmTotalWeight piRef blockSizes vHat lam z then
      ∑ u ∈ mdmNeighbors piRef blockSizes z,
        ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z u /
          bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac u
    else Measure.dirac z

theorem bgMdmMoveKernel_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) :
    bgMdmMoveKernel piRef blockSizes vHat lam = Kernel.ofFunOfCountable fun z ↦
      if z ∈ reachableStates piRef ∧ 0 < bgMdmTotalWeight piRef blockSizes vHat lam z then
        ∑ u ∈ mdmNeighbors piRef blockSizes z,
          ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z u /
            bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac u
      else Measure.dirac z := by rfl

private lemma bgMdmMoveKernel_real_singleton {piRef : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} {vHat : MaskedState n V → ℝ} {lam : ℝ}
    {z u : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hW : 0 < bgMdmTotalWeight piRef blockSizes vHat lam z)
    (hwu : 0 ≤ bgMdmLocalWeight piRef blockSizes vHat lam z u)
    (hu : u ∈ mdmNeighbors piRef blockSizes z) :
    (bgMdmMoveKernel piRef blockSizes vHat lam z).real {u} =
      bgMdmLocalWeight piRef blockSizes vHat lam z u /
        bgMdmTotalWeight piRef blockSizes vHat lam z := by
  rw [bgMdmMoveKernel_def]
  change ((if z ∈ reachableStates piRef ∧ 0 < bgMdmTotalWeight piRef blockSizes vHat lam z then
      ∑ v ∈ mdmNeighbors piRef blockSizes z,
        ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z v /
          bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac v
    else Measure.dirac z) {u}).toReal = _
  simp only [hz, hW, and_self, ↓reduceIte, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton u)]
  have hterm : ∀ v ∈ mdmNeighbors piRef blockSizes z,
      ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z v /
          bgMdmTotalWeight piRef blockSizes vHat lam z) *
        ({u} : Set (MaskedState n V)).indicator 1 v =
      if v = u then ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z u /
        bgMdmTotalWeight piRef blockSizes vHat lam z) else 0 :=
    fun v _ ↦ by by_cases hvu : v = u <;> simp [hvu]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
    ENNReal.toReal_ofReal (div_nonneg hwu hW.le)]

/-- Single-step forward transition probability (`def:main_geometric_balanced_mdm`) of
`bgMdmMoveKernel` to a child `c ∈ mdmChildren piRef blockSizes z`:
`(K_BGM z).real {c} = w_{BGM,fwd}(z → c) / W_BGM(z)`. -/
theorem bgMdmMoveKernel_real_child {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    {vHat : MaskedState n V → ℝ} {lam : ℝ} {z c : MaskedState n V}
    (hpi : ∀ y, 0 ≤ piRef y) (hv : ∀ w, 0 ≤ vHat w) (hz : z ∈ reachableStates piRef)
    (hW : 0 < bgMdmTotalWeight piRef blockSizes vHat lam z)
    (hc : c ∈ mdmChildren piRef blockSizes z) :
    (bgMdmMoveKernel piRef blockSizes vHat lam z).real {c} =
      bgMdmFwdWeight piRef vHat lam z c / bgMdmTotalWeight piRef blockSizes vHat lam z := by
  have hw_eq : bgMdmLocalWeight piRef blockSizes vHat lam z c =
      bgMdmFwdWeight piRef vHat lam z c := by
    rw [bgMdmLocalWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  have hw_nn : 0 ≤ bgMdmLocalWeight piRef blockSizes vHat lam z c := by
    rw [hw_eq]; exact bgMdmFwdWeight_nonneg hpi hv lam z c
  rw [bgMdmMoveKernel_real_singleton hz hW hw_nn (mem_mdmNeighbors_iff.mpr (Or.inl hc)), hw_eq]

/-- Single-step backward transition probability (`def:main_geometric_balanced_mdm`) of
`bgMdmMoveKernel` to a parent `p ∈ mdmParents blockSizes z`:
`(K_BGM z).real {p} = w_{BGM,bwd}(z → p) / W_BGM(z)`. -/
theorem bgMdmMoveKernel_real_parent {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    {vHat : MaskedState n V → ℝ} {lam : ℝ} {z p : MaskedState n V}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (hv : ∀ w, 0 ≤ vHat w) (hz : z ∈ reachableStates piRef)
    (hW : 0 < bgMdmTotalWeight piRef blockSizes vHat lam z)
    (hp : p ∈ mdmParents blockSizes z) :
    (bgMdmMoveKernel piRef blockSizes vHat lam z).real {p} =
      bgMdmBwdWeight vHat lam z p / bgMdmTotalWeight piRef blockSizes vHat lam z := by
  have hnotc : p ∉ mdmChildren piRef blockSizes z :=
    Finset.disjoint_right.mp (disjoint_mdmChildren_mdmParents piRef hpos z) hp
  have hw_eq : bgMdmLocalWeight piRef blockSizes vHat lam z p =
      bgMdmBwdWeight vHat lam z p := by
    rw [bgMdmLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotc,
      ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hw_nn : 0 ≤ bgMdmLocalWeight piRef blockSizes vHat lam z p := by
    rw [hw_eq]; exact bgMdmBwdWeight_nonneg hv lam z p
  rw [bgMdmMoveKernel_real_singleton hz hW hw_nn (mem_mdmNeighbors_iff.mpr (Or.inr hp)), hw_eq]

/-- `γ`-held lazy geometric balanced MDM-VGB Markov kernel `P_BGM^{(γ)}`. -/
noncomputable def bgMdmLazyKernel (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam γ : ℝ) : Kernel (MaskedState n V) (MaskedState n V) :=
  (bgMdmMoveKernel piRef blockSizes vHat lam).lazyKernel (γ / (1 + γ))

theorem bgMdmLazyKernel_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam γ : ℝ) :
    bgMdmLazyKernel piRef blockSizes vHat lam γ =
      (bgMdmMoveKernel piRef blockSizes vHat lam).lazyKernel (γ / (1 + γ)) := by rfl

@[simp] theorem bgMdmLazyKernel_zero (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) :
    bgMdmLazyKernel piRef blockSizes vHat lam 0 = bgMdmMoveKernel piRef blockSizes vHat lam := by
  rw [bgMdmLazyKernel_def, zero_div, Kernel.lazyKernel_zero]

@[simp] theorem bgMdmLazyKernel_one (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) :
    bgMdmLazyKernel piRef blockSizes vHat lam 1 =
      (bgMdmMoveKernel piRef blockSizes vHat lam).stdLazyKernel := by
  rw [bgMdmLazyKernel_def, Kernel.stdLazyKernel_def]; norm_num

theorem bgMdmMoveKernel_eq_conductanceKernel {piRef tau : LeafSeq n V → ℝ}
    {blockSizes : Finset ℕ} (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hv : ∀ z, 0 ≤ vHat z)
    (hleaf : ∀ y, vHat (embedLeaf y) = tau y) (lam : ℝ) :
    bgMdmMoveKernel piRef blockSizes vHat lam =
      conductanceKernel (bgMdmEdgeWeight piRef tau blockSizes vHat lam) := by
  ext z s
  rw [bgMdmMoveKernel_def, conductanceKernel_apply]
  change (if z ∈ reachableStates piRef ∧ 0 < bgMdmTotalWeight piRef blockSizes vHat lam z then
      ∑ u ∈ mdmNeighbors piRef blockSizes z, ENNReal.ofReal
        (bgMdmLocalWeight piRef blockSizes vHat lam z u /
          bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac u
    else Measure.dirac z) s = _
  have hsum_eq :
      ∑ u ∈ mdmNeighbors piRef blockSizes z,
        ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z u /
          bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac u =
      ∑ u : MaskedState n V,
        ENNReal.ofReal (bgMdmLocalWeight piRef blockSizes vHat lam z u /
          bgMdmTotalWeight piRef blockSizes vHat lam z) • Measure.dirac u := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    have hnotc : u ∉ mdmChildren piRef blockSizes z :=
      fun h ↦ hu (mem_mdmNeighbors_iff.mpr (Or.inl h))
    have hnotp : u ∉ mdmParents blockSizes z :=
      fun h ↦ hu (mem_mdmNeighbors_iff.mpr (Or.inr h))
    simp [bgMdmLocalWeight_def, hnotc, hnotp]
  have hWnn : 0 ≤ bgMdmTotalWeight piRef blockSizes vHat lam z := add_nonneg
    (Finset.sum_nonneg fun u _ ↦ bgMdmFwdWeight_nonneg hpi hv lam z u)
    (Finset.sum_nonneg fun u _ ↦ bgMdmBwdWeight_nonneg hv lam z u)
  by_cases hz : z ∈ reachableStates piRef
  · have hzpos : 0 < refMass piRef z := mem_reachableStates_iff.mp hz
    by_cases hW : 0 < bgMdmTotalWeight piRef blockSizes vHat lam z
    · have hvc : 0 < vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) z := by
        rw [vertexConductance_bgMdmEdgeWeight hpos hpi htau hv hleaf lam hz]
        exact mul_pos hzpos hW
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hW⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hvc.ne', hsum_eq]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [bgMdmEdgeWeight_eq_refMass_mul_localWeight hpos hpi htau hv hleaf lam hz u,
        vertexConductance_bgMdmEdgeWeight hpos hpi htau hv hleaf lam hz,
        mul_div_mul_left _ _ hzpos.ne']
    · have hW0 := le_antisymm (not_lt.mp hW) hWnn
      have hvc0 : vertexConductance (bgMdmEdgeWeight piRef tau blockSizes vHat lam) z = 0 := by
        rw [vertexConductance_bgMdmEdgeWeight hpos hpi htau hv hleaf lam hz, hW0, mul_zero]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hW, ite_eq_left_iff.mpr fun h ↦ absurd hvc0 h]
  · have hvc0 := vertexConductance_bgMdmEdgeWeight_of_notMem piRef tau blockSizes vHat lam hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hz, ite_eq_left_iff.mpr fun h ↦ absurd hvc0 h]

theorem isMarkovKernel_bgMdmMoveKernel {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (hv : ∀ z, 0 ≤ vHat z) (lam : ℝ) :
    IsMarkovKernel (bgMdmMoveKernel piRef blockSizes vHat lam) := by
  rw [bgMdmMoveKernel_eq_conductanceKernel hpos hpi (fun y ↦ hv (embedLeaf y)) hv (fun _ ↦ rfl)]
  infer_instance

theorem isMarkovKernel_bgMdmLazyKernel {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (hv : ∀ z, 0 ≤ vHat z) (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMarkovKernel (bgMdmLazyKernel piRef blockSizes vHat lam γ) := by
  have := isMarkovKernel_bgMdmMoveKernel hpos hpi hv lam
  rw [bgMdmLazyKernel_def]
  exact Kernel.isMarkovKernel_lazyKernel (div_nonneg hγ (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))

/-- **Theorem (`thm:bg_mdm_stationarity`)**: the clean geometric balanced MDM-VGB network
`bgMdmEdgeWeight` defines a symmetric conductance network matching `bgMdmMoveKernel` under
terminal anchoring, whose `γ`-held lazy walk (including `γ = 1` `stdLazyKernel`) is reversible
and invariant with respect to `bgMdmStationary`, and whose leaf-conditioned stationary law equals
`tiltedTarget piRef tau`. -/
theorem bg_mdm_stationarity {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsConductanceNetwork (bgMdmEdgeWeight piRef tau blockSizes vHat lam) ∧
      bgMdmMoveKernel piRef blockSizes vHat lam =
        conductanceKernel (bgMdmEdgeWeight piRef tau blockSizes vHat lam) ∧
      IsMarkovKernel (bgMdmLazyKernel piRef blockSizes vHat lam γ) ∧
      IsProbabilityMeasure (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (bgMdmLazyKernel piRef blockSizes vHat lam γ).IsReversible
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (bgMdmLazyKernel piRef blockSizes vHat lam γ).Invariant
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      ((bgMdmMoveKernel piRef blockSizes vHat lam).stdLazyKernel).Invariant
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      0 < (bgMdmStationary piRef tau blockSizes vHat lam).real
        {z : MaskedState n V | isLeaf z} ∧
      ∀ y : LeafSeq n V,
        (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} /
          (bgMdmStationary piRef tau blockSizes vHat lam).real
            {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y := by
  let c := bgMdmEdgeWeight piRef tau blockSizes vHat lam
  have hc := isConductanceNetwork_bgMdmEdgeWeight piRef tau blockSizes vHat lam
  have hmove := bgMdmMoveKernel_eq_conductanceKernel hpos hpi htau hv hleaf lam
  have hmarkov := isMarkovKernel_bgMdmLazyKernel hpos hpi hv lam hγ
  have hrev_c : (conductanceKernel c).IsReversible
      (bgMdmStationary piRef tau blockSizes vHat lam) := by
    rw [bgMdmStationary_def]; exact isReversible_smul_measure (isReversible_conductanceKernel hc) _
  have hrev_lazy : (bgMdmLazyKernel piRef blockSizes vHat lam γ).IsReversible
      (bgMdmStationary piRef tau blockSizes vHat lam) := by
    rw [bgMdmLazyKernel_def, hmove]; exact hrev_c.lazyKernel (γ / (1 + γ))
  have hmarkov_move : IsMarkovKernel (bgMdmMoveKernel piRef blockSizes vHat lam) :=
    isMarkovKernel_bgMdmMoveKernel hpos hpi hv lam
  have hrev_std : ((bgMdmMoveKernel piRef blockSizes vHat lam).stdLazyKernel).IsReversible
      (bgMdmStationary piRef tau blockSizes vHat lam) := by
    rw [hmove]; exact hrev_c.stdLazyKernel
  have htot := totalConductance_bgMdmEdgeWeight_pos hn h1 hpos vHat lam hpi htau hZ
  have hleaf_deg : ∀ y : LeafSeq n V,
      vertexConductance c (embedLeaf y) = (piRef y * tau y) * mdmLeafMultiplier n blockSizes :=
    fun y ↦ vertexConductance_bgMdmEdgeWeight_embedLeaf hpos vHat lam hpi htau y
  rcases conductance_exact_leaf_law piRef tau c (mdmLeafMultiplier n blockSizes)
    hZ (mdmLeafMultiplier_pos hn h1) hleaf_deg htot with ⟨hprob, hleaf_pos, hleaf_law⟩
  exact ⟨hc, hmove, hmarkov, hprob, hrev_lazy, hrev_lazy.invariant, hrev_std.invariant,
    hleaf_pos, hleaf_law⟩

/-- **Theorem (`thm:main_exact_leaf_law`)**: under terminal anchoring, for any `lam` and `γ ≥ 0`,
the lazy geometric balanced MDM-VGB chain has stationary probability measure `bgMdmStationary`
(including the `γ = 1` standard lazy kernel), whose leaf-conditioned law equals
`tiltedTarget piRef tau`, assigning zero stationary mass to any leaf with zero reward. -/
theorem main_exact_leaf_law {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (bgMdmLazyKernel piRef blockSizes vHat lam γ).Invariant
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      ((bgMdmMoveKernel piRef blockSizes vHat lam).stdLazyKernel).Invariant
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (∀ y : LeafSeq n V,
        (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} /
          (bgMdmStationary piRef tau blockSizes vHat lam).real
            {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y) ∧
      (∀ y : LeafSeq n V, tau y = 0 →
        (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} = 0) := by
  rcases bg_mdm_stationarity hn h1 hpos hpi htau hv hleaf hZ lam hγ with
    ⟨_, _, _, hprob, _, hinv, hstd, _, hlaw⟩
  refine ⟨hprob, hinv, hstd, hlaw, fun y hy ↦ ?_⟩
  rw [bgMdmStationary_def, Measure.real, smul_apply, smul_eq_mul, conductanceMeasure_singleton,
    vertexConductance_bgMdmEdgeWeight_embedLeaf hpos vHat lam hpi htau y, hy, mul_zero, zero_mul,
    ENNReal.ofReal_zero, mul_zero, ENNReal.toReal_zero]

/-- Hard-constraint specialization of `main_exact_leaf_law`: when `tau y ∈ {0, 1}` for all
leaves `y`, every invalid configuration (`tau y = 0`) receives zero stationary probability and
zero leaf-conditioned probability. -/
theorem bg_mdm_hard_constraint {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (hbin : ∀ y, tau y = 0 ∨ tau y = 1)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {y : LeafSeq n V} (hy : tau y = 0) :
    (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} = 0 ∧
      (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} /
        (bgMdmStationary piRef tau blockSizes vHat lam).real
          {z : MaskedState n V | isLeaf z} = 0 := by
  have htau : ∀ y', 0 ≤ tau y' := fun y' ↦ by rcases hbin y' with h | h <;> simp [h]
  rcases main_exact_leaf_law hn h1 hpos hpi htau hv hleaf hZ lam hγ with ⟨_, _, _, hlaw, hzero⟩
  refine ⟨hzero y hy, ?_⟩
  rw [hlaw y, tiltedTarget_eq_div hZ.ne', hy, mul_zero, zero_div]

end BgKernels

section BgDirectional

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

lemma bgMdmFwdMassOfSize_zero_eq_of_values {piRef tau : LeafSeq n V → ℝ}
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) {r : ℕ}
    (hv_fwd : ∀ A ∈ mdmForwardBlocks z r, ∀ aA : A → V,
      revealBlock z A aA ∈ reachableStates piRef →
      vHat (revealBlock z A aA) = idealValue piRef tau (revealBlock z A aA)) :
    bgMdmFwdMassOfSize piRef vHat 0 z r =
      sCoeff n (depth z) r * (Nat.choose (n - depth z) r : ℝ) * idealValue piRef tau z := by
  rw [bgMdmFwdMassOfSize_def]
  have hA_eq : ∀ A ∈ mdmForwardBlocks z r, (∑ aA : A → V,
      if revealBlock z A aA ∈ reachableStates piRef then
        bgMdmFwdWeight piRef vHat 0 z (revealBlock z A aA)
      else 0) = sCoeff n (depth z) r * idealValue piRef tau z := fun A hA ↦ by
    have hA' := mem_mdmForwardBlocks_iff.mp hA
    have hsum_aA : ∀ aA : A → V,
        (if revealBlock z A aA ∈ reachableStates piRef then
          bgMdmFwdWeight piRef vHat 0 z (revealBlock z A aA)
        else 0) = sCoeff n (depth z) r *
          (condRefBlock piRef z A aA * idealValue piRef tau (revealBlock z A aA)) := fun aA ↦ by
      split_ifs with hrw
      · rw [bgMdmFwdWeight_zero_eq_mdmLocalFwdWeight,
          mdmLocalFwdWeight_revealBlock piRef vHat hA'.1 aA, hA'.2, hv_fwd A hA aA hrw, mul_assoc]
      · have hM0 : refMass piRef (revealBlock z A aA) = 0 := by
          have hle : refMass piRef (revealBlock z A aA) ≤ 0 := by
            simpa [mem_reachableStates_iff] using hrw
          exact le_antisymm hle (refMass_nonneg hpi _)
        rw [condRefBlock_eq_div hz, hM0, zero_div, zero_mul, mul_zero]
    simp_rw [hsum_aA, ← Finset.mul_sum, ← balanced_mdm_bellman hpi htau hz hA'.1]
  rw [Finset.sum_congr rfl hA_eq, Finset.sum_const, card_mdmForwardBlocks, nsmul_eq_mul]; ring

/-- **Proposition (`prop:bg_mdm_directional_masses`)**: assuming exact non-leaf verifier values,
for a reachable state `z` of depth `k` with `V*(x, z) > 0` and block size `r` satisfying
`r ≤ k` and `k + r < n`, the size-`r` forward and backward masses are
`s_{k,r} C(n - k, r) V*(x, z)^{1 + λ}` and
`s_{k-r, r} V*(x, z)^{1 + λ} ∑_{A ∈ B_r^-(z)} (V*(x, z^{-A}) / V*(x, z))^λ`. -/
theorem bg_mdm_directional_masses {piRef tau : LeafSeq n V → ℝ}
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hexact : ∀ w, ¬ isLeaf w → vHat w = idealValue piRef tau w)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hVz : 0 < idealValue piRef tau z) {r : ℕ} (_hrk : r ≤ depth z) (hkrn : depth z + r < n)
    (lam : ℝ) :
    bgMdmFwdMassOfSize piRef vHat lam z r =
        sCoeff n (depth z) r * (Nat.choose (n - depth z) r : ℝ) *
          idealValue piRef tau z ^ (1 + lam) ∧
      bgMdmBwdMassOfSize vHat lam z r =
        sCoeff n (depth z - r) r * idealValue piRef tau z ^ (1 + lam) *
          ∑ A ∈ mdmBackwardBlocks z r,
            (idealValue piRef tau (remaskBlock z A) / idealValue piRef tau z) ^ lam := by
  have hzk : ¬ isLeaf z := not_isLeaf_iff_depth_lt.mpr (by omega)
  have hvz : vHat z = idealValue piRef tau z := hexact z hzk
  have hrpow_z : idealValue piRef tau z ^ (1 + lam) =
      idealValue piRef tau z * idealValue piRef tau z ^ lam := by
    rw [Real.rpow_add hVz, Real.rpow_one]
  have hnl_fwd : ∀ A ∈ mdmForwardBlocks z r, ∀ aA : A → V, ¬ isLeaf (revealBlock z A aA) := by
    intro A hA aA; rw [mem_mdmForwardBlocks_iff] at hA
    rw [not_isLeaf_iff_depth_lt, depth_revealBlock_of_disjoint hA.1, hA.2]; exact hkrn
  have hfwd0 := bgMdmFwdMassOfSize_zero_eq_of_values hpi htau hz
    (fun A hA aA _ ↦ hexact _ (hnl_fwd A hA aA))
  have hfwd : bgMdmFwdMassOfSize piRef vHat lam z r =
      sCoeff n (depth z) r * (Nat.choose (n - depth z) r : ℝ) *
        idealValue piRef tau z ^ (1 + lam) := by
    have hmul : bgMdmFwdMassOfSize piRef vHat lam z r =
        vHat z ^ lam * bgMdmFwdMassOfSize piRef vHat 0 z r := by
      simp only [bgMdmFwdMassOfSize_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun aA _ ↦ ?_
      split_ifs
      · rw [bgMdmFwdWeight_def, bgMdmFwdWeight_zero_eq_mdmLocalFwdWeight,
          ite_eq_right_iff.mpr fun h ↦ absurd h (hnl_fwd A hA aA)]
      · rw [mul_zero]
    rw [hmul, hfwd0, hvz, hrpow_z]; ring
  have hbwd : bgMdmBwdMassOfSize vHat lam z r =
      sCoeff n (depth z - r) r * idealValue piRef tau z ^ (1 + lam) *
        ∑ A ∈ mdmBackwardBlocks z r,
          (idealValue piRef tau (remaskBlock z A) / idealValue piRef tau z) ^ lam := by
    rw [bgMdmBwdMassOfSize_def]
    have hVzlam_ne : idealValue piRef tau z ^ lam ≠ 0 := (Real.rpow_pos_of_pos hVz lam).ne'
    have hA_eq : ∀ A ∈ mdmBackwardBlocks z r,
        bgMdmBwdWeight vHat lam z (remaskBlock z A) =
          sCoeff n (depth z - r) r * idealValue piRef tau z ^ (1 + lam) *
            (idealValue piRef tau (remaskBlock z A) / idealValue piRef tau z) ^ lam := fun A hA ↦ by
      rw [mem_mdmBackwardBlocks_iff] at hA
      have hnl : ¬ isLeaf (remaskBlock z A) := by
        rw [not_isLeaf_iff_depth_lt]; have hsub := depth_remaskBlock_of_subset hA.1; omega
      rw [bgMdmBwdWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hzk,
        mdmLocalBwdWeight_remaskBlock vHat hA.1, hA.2, hvz, hexact _ hnl,
        Real.div_rpow (idealValue_nonneg hpi htau _) hVz.le lam, hrpow_z]
      field_simp [hVzlam_ne]
    rw [Finset.sum_congr rfl hA_eq, ← Finset.mul_sum]
  exact ⟨hfwd, hbwd⟩

/-- **Remark (`rem:bg_mdm_canonical_anchor`)**: for `λ ≥ 0`, the canonical MDM depth coefficient
`s_{k, r}` satisfies `C(n - k, r) s_{k, r} = C(k, r) s_{k - r, r}`; at `λ = 0` it yields exact
directional equality `F_{0,r}^*(z) = B_{0,r}^*(z)`, while for `λ > 0` the backward mass scales
by the average of `(V*(z^{-A}) / V*(z))^λ` over `B_r^-(z)`. -/
theorem bg_mdm_canonical_anchor {piRef tau : LeafSeq n V → ℝ}
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hexact : ∀ w, ¬ isLeaf w → vHat w = idealValue piRef tau w)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hVz : 0 < idealValue piRef tau z) {r : ℕ} (hrk : r ≤ depth z) (hkrn : depth z + r < n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Nat.choose (n - depth z) r : ℝ) * sCoeff n (depth z) r =
        (Nat.choose (depth z) r : ℝ) * sCoeff n (depth z - r) r ∧
      ((lam = 0 ∧
          bgMdmFwdMassOfSize piRef vHat lam z r = bgMdmBwdMassOfSize vHat lam z r) ∨
        (0 < lam ∧
          bgMdmBwdMassOfSize vHat lam z r =
            bgMdmFwdMassOfSize piRef vHat lam z r *
              ((Nat.choose (depth z) r : ℝ)⁻¹ * ∑ A ∈ mdmBackwardBlocks z r,
                (idealValue piRef tau (remaskBlock z A) / idealValue piRef tau z) ^ lam))) := by
  have hbinom := choose_mul_sCoeff_eq hrk (le_of_lt hkrn)
  have hchr : (Nat.choose (depth z) r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrk).ne'
  rcases bg_mdm_directional_masses hpi htau hexact hz hVz hrk hkrn lam with ⟨hfwd, hbwd⟩
  refine ⟨hbinom, ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · left; refine ⟨rfl, ?_⟩
    have hcard : ∑ _A ∈ mdmBackwardBlocks z r,
        (idealValue piRef tau (remaskBlock z _A) / idealValue piRef tau z) ^ (0 : ℝ) =
        (Nat.choose (depth z) r : ℝ) := by
      simp_rw [Real.rpow_zero]
      rw [Finset.sum_const, card_mdmBackwardBlocks, nsmul_eq_mul, mul_one]
    rw [hfwd, hbwd, hcard, mul_comm (sCoeff n (depth z) r), hbinom]; ring
  · right; refine ⟨hlam_pos, ?_⟩
    have hpre : sCoeff n (depth z - r) r = sCoeff n (depth z) r *
        (Nat.choose (n - depth z) r : ℝ) * (Nat.choose (depth z) r : ℝ)⁻¹ := by
      field_simp [hchr]; linarith [hbinom]
    rw [hfwd, hbwd, hpre]; ring

end BgDirectional

end GeometricBalancedMDM


end Papers.arxiv_2606_28301
