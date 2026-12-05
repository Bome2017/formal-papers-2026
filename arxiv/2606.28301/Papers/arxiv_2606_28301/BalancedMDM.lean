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

public import Papers.arxiv_2606_28301.GeometricMDM
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Parallel MDM-VGB Markov Chains (`λ = 0`) and Single-Site Specialization

Formalization of leaf-corrected balanced MDM-VGB (`def:balanced_mdm_edge_weights`,
`def:balanced_mdm_local_weights`), weighted-graph representation and exact leaf law
(`thm:balanced_mdm_weighted_graph`), exact directional balance
(`prop:balanced_mdm_directional_balance`), and single-site AOAR specialization (`blockSizes = {1}`).

## Source correspondence

From `appendix/balanced_parallel_mdms.tex` (`arXiv:2606.28301v1`):
- `\label{def:balanced_mdm_edge_weights}`, `\label{def:balanced_mdm_local_weights}`,
  `\label{thm:balanced_mdm_weighted_graph}`, `\label{prop:balanced_mdm_directional_balance}`.
-/

public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### Balanced MDM-VGB (`λ = 0`) Definitions, Stationarity, and Directional Balance -/

section BalancedMDM

/-- Size-`r` backward local mass `W_{bwd,r}(z)` for balanced MDM-VGB. -/
noncomputable def mdmBwdMassOfSize {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) (r : ℕ) : ℝ := bgMdmBwdMassOfSize vHat 0 z r

theorem mdmBwdMassOfSize_def {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) (r : ℕ) :
    mdmBwdMassOfSize vHat z r = bgMdmBwdMassOfSize vHat 0 z r := by rfl

section BalancedGraph

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric leaf-corrected balanced MDM edge weight `f_MDM(z, u)` (`ℝ≥0`-valued). -/
noncomputable def mdmEdgeWeight (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) : ℝ≥0 :=
  bgMdmEdgeWeight piRef tau blockSizes vHat 0 z u

theorem mdmEdgeWeight_def (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) :
    mdmEdgeWeight piRef tau blockSizes vHat z u =
      bgMdmEdgeWeight piRef tau blockSizes vHat 0 z u := by rfl

@[simp] theorem bgMdmEdgeWeight_zero_eq_mdmEdgeWeight (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) :
    bgMdmEdgeWeight piRef tau blockSizes vHat 0 = mdmEdgeWeight piRef tau blockSizes vHat := by
  rfl

/-- Combined local transition weight `w_MDM(z → u)` across `N_MDM(z)`. -/
noncomputable def mdmLocalWeight (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) : ℝ :=
  bgMdmLocalWeight piRef blockSizes vHat 0 z u

theorem mdmLocalWeight_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) :
    mdmLocalWeight piRef blockSizes vHat z u =
      bgMdmLocalWeight piRef blockSizes vHat 0 z u := by rfl

/-- Total local normalizing weight `W_MDM(z)` for balanced MDM-VGB. -/
noncomputable def mdmTotalWeight (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z : MaskedState n V) : ℝ :=
  bgMdmTotalWeight piRef blockSizes vHat 0 z

theorem mdmTotalWeight_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z : MaskedState n V) :
    mdmTotalWeight piRef blockSizes vHat z = bgMdmTotalWeight piRef blockSizes vHat 0 z := by rfl

/-- Weighted degree `D_MDM(z) = ∑_{u ∈ N_MDM(z)} f_MDM(z, u)`. -/
noncomputable def mdmWeightedDegree (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ mdmNeighbors piRef blockSizes z, (mdmEdgeWeight piRef tau blockSizes vHat z u : ℝ)

theorem mdmWeightedDegree_def (piRef tau : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (z : MaskedState n V) :
    mdmWeightedDegree piRef tau blockSizes vHat z =
      ∑ u ∈ mdmNeighbors piRef blockSizes z,
        (mdmEdgeWeight piRef tau blockSizes vHat z u : ℝ) := by rfl

theorem mdmWeightedDegree_eq_vertexConductance (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) (z : MaskedState n V) :
    mdmWeightedDegree piRef tau blockSizes vHat z =
      vertexConductance (mdmEdgeWeight piRef tau blockSizes vHat) z := by
  rw [mdmWeightedDegree_def, vertexConductance_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
    bgMdmEdgeWeight_eq_zero_of_not_mem_neighbors vHat 0 hu

/-- Size-`r` forward local mass `W_{fwd,r}(z)` for balanced MDM-VGB. -/
noncomputable def mdmFwdMassOfSize (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) (r : ℕ) : ℝ := bgMdmFwdMassOfSize piRef vHat 0 z r

theorem mdmFwdMassOfSize_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) (r : ℕ) :
    mdmFwdMassOfSize piRef vHat z r = bgMdmFwdMassOfSize piRef vHat 0 z r := by rfl

/-- Normalized stationary probability measure `μ_MDM` on `MaskedState n V`. -/
noncomputable def mdmStationary [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) : Measure (MaskedState n V) :=
  bgMdmStationary piRef tau blockSizes vHat 0

theorem mdmStationary_def [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (vHat : MaskedState n V → ℝ) :
    mdmStationary piRef tau blockSizes vHat = bgMdmStationary piRef tau blockSizes vHat 0 := by rfl

end BalancedGraph

section BalancedKernels

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]

/-- Non-lazy balanced MDM-VGB move kernel `K_MDM`. -/
noncomputable def mdmMoveKernel (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) : Kernel (MaskedState n V) (MaskedState n V) :=
  bgMdmMoveKernel piRef blockSizes vHat 0

theorem mdmMoveKernel_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) :
    mdmMoveKernel piRef blockSizes vHat = bgMdmMoveKernel piRef blockSizes vHat 0 := by rfl

/-- `γ`-held lazy balanced MDM-VGB Markov kernel `P_MDM^{(γ)}`. -/
noncomputable def mdmLazyKernel (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (γ : ℝ) : Kernel (MaskedState n V) (MaskedState n V) :=
  bgMdmLazyKernel piRef blockSizes vHat 0 γ

theorem mdmLazyKernel_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) (γ : ℝ) :
    mdmLazyKernel piRef blockSizes vHat γ = bgMdmLazyKernel piRef blockSizes vHat 0 γ := by rfl

@[simp] theorem mdmLazyKernel_zero (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) :
    mdmLazyKernel piRef blockSizes vHat 0 = mdmMoveKernel piRef blockSizes vHat :=
  bgMdmLazyKernel_zero piRef blockSizes vHat 0

@[simp] theorem mdmLazyKernel_one (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (vHat : MaskedState n V → ℝ) :
    mdmLazyKernel piRef blockSizes vHat 1 = (mdmMoveKernel piRef blockSizes vHat).stdLazyKernel :=
  bgMdmLazyKernel_one piRef blockSizes vHat 0

/-- **Theorem (`thm:balanced_mdm_weighted_graph`)**: under terminal anchoring, the balanced
MDM-VGB local kernel coincides with the conductance random walk on `mdmEdgeWeight`, its `γ`-held
lazy walk is reversible and invariant with respect to the probability measure `mdmStationary`, and
the leaf-conditioned stationary law equals `tiltedTarget piRef tau`. -/
theorem balanced_mdm_weighted_graph {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsConductanceNetwork (mdmEdgeWeight piRef tau blockSizes vHat) ∧
      mdmMoveKernel piRef blockSizes vHat =
        conductanceKernel (mdmEdgeWeight piRef tau blockSizes vHat) ∧
      IsMarkovKernel (mdmLazyKernel piRef blockSizes vHat γ) ∧
      IsProbabilityMeasure (mdmStationary piRef tau blockSizes vHat) ∧
      (mdmLazyKernel piRef blockSizes vHat γ).IsReversible
        (mdmStationary piRef tau blockSizes vHat) ∧
      (mdmLazyKernel piRef blockSizes vHat γ).Invariant
        (mdmStationary piRef tau blockSizes vHat) ∧
      0 < (mdmStationary piRef tau blockSizes vHat).real {z : MaskedState n V | isLeaf z} ∧
      ∀ y : LeafSeq n V,
        (mdmStationary piRef tau blockSizes vHat).real {embedLeaf y} /
          (mdmStationary piRef tau blockSizes vHat).real {z : MaskedState n V | isLeaf z} =
          tiltedTarget piRef tau y := by
  rcases bg_mdm_stationarity hn h1 hpos hpi htau hv hleaf hZ 0 hγ with
    ⟨hc, hmove, hmarkov, hprob, hrev, hinv, _, hleaf_pos, hleaf_law⟩
  exact ⟨hc, hmove, hmarkov, hprob, hrev, hinv, hleaf_pos, hleaf_law⟩

private lemma mdm_paired_move_probs {piRef tau : LeafSeq n V → ℝ} (paired : Finset ℕ)
    (hpos_p : ∀ r ∈ paired, 1 ≤ r) {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hv_all : ∀ w, 0 ≤ vHat w)
    (hleaf : ∀ y, vHat (embedLeaf y) = tau y) {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef)
    (hF_eq_B : (∑ u ∈ mdmChildren piRef paired z, bgMdmFwdWeight piRef vHat 0 z u) =
      ∑ u ∈ mdmParents paired z, bgMdmBwdWeight vHat 0 z u)
    (hF_pos : 0 < ∑ u ∈ mdmChildren piRef paired z, bgMdmFwdWeight piRef vHat 0 z u)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < mdmTotalWeight piRef paired vHat z ∧
      (∑ u ∈ mdmChildren piRef paired z, (mdmMoveKernel piRef paired vHat z).real {u}) = 1 / 2 ∧
      (∑ u ∈ mdmParents paired z, (mdmMoveKernel piRef paired vHat z).real {u}) = 1 / 2 ∧
      (∑ u ∈ mdmChildren piRef paired z, (mdmLazyKernel piRef paired vHat γ z).real {u}) /
        (1 - (mdmLazyKernel piRef paired vHat γ z).real {z}) = 1 / 2 ∧
      (∑ u ∈ mdmParents paired z, (mdmLazyKernel piRef paired vHat γ z).real {u}) /
        (1 - (mdmLazyKernel piRef paired vHat γ z).real {z}) = 1 / 2 := by
  have hW_pos : 0 < mdmTotalWeight piRef paired vHat z := by
    rw [mdmTotalWeight_def, bgMdmTotalWeight_def, ← hF_eq_B]; linarith
  have hmove_eq := bgMdmMoveKernel_eq_conductanceKernel (tau := tau) hpos_p hpi htau hv_all hleaf 0
  have hvc_pos : 0 < vertexConductance (bgMdmEdgeWeight piRef tau paired vHat 0) z := by
    rw [vertexConductance_bgMdmEdgeWeight hpos_p hpi htau hv_all hleaf 0 hz]
    exact mul_pos (mem_reachableStates_iff.mp hz) hW_pos
  have hmove_sing : ∀ u, (mdmMoveKernel piRef paired vHat z).real {u} =
      mdmLocalWeight piRef paired vHat z u / mdmTotalWeight piRef paired vHat z := fun u ↦ by
    rw [mdmMoveKernel_def, hmove_eq, conductanceKernel_real_singleton_of_pos hvc_pos u,
      bgMdmEdgeWeight_eq_refMass_mul_localWeight hpos_p hpi htau hv_all hleaf 0 hz u,
      vertexConductance_bgMdmEdgeWeight hpos_p hpi htau hv_all hleaf 0 hz,
      mul_div_mul_left _ _ (mem_reachableStates_iff.mp hz).ne',
      mdmLocalWeight_def, mdmTotalWeight_def]
  have hsum_child :
      ∑ u ∈ mdmChildren piRef paired z, (mdmMoveKernel piRef paired vHat z).real {u} = 1 / 2 := by
    have hrew : ∀ u ∈ mdmChildren piRef paired z, (mdmMoveKernel piRef paired vHat z).real {u} =
        bgMdmFwdWeight piRef vHat 0 z u / mdmTotalWeight piRef paired vHat z := fun u hu ↦ by
      rw [hmove_sing u, mdmLocalWeight_def, bgMdmLocalWeight_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, mdmTotalWeight_def, bgMdmTotalWeight_def,
      ← hF_eq_B]
    field_simp [hF_pos.ne']; ring
  have hsum_parent :
      ∑ u ∈ mdmParents paired z, (mdmMoveKernel piRef paired vHat z).real {u} = 1 / 2 := by
    have hrew : ∀ u ∈ mdmParents paired z, (mdmMoveKernel piRef paired vHat z).real {u} =
        bgMdmBwdWeight vHat 0 z u / mdmTotalWeight piRef paired vHat z := fun u hu ↦ by
      have hnotc : u ∉ mdmChildren piRef paired z :=
        Finset.disjoint_right.mp (disjoint_mdmChildren_mdmParents piRef hpos_p z) hu
      rw [hmove_sing u, mdmLocalWeight_def, bgMdmLocalWeight_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnotc, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, mdmTotalWeight_def, bgMdmTotalWeight_def,
      ← hF_eq_B]
    field_simp [hF_pos.ne']; ring
  have h1γ : 0 < 1 + γ := by linarith
  have hα0 : 0 ≤ γ / (1 + γ) := div_nonneg hγ h1γ.le
  have hα1 : 0 ≤ 1 - γ / (1 + γ) := sub_nonneg.mpr ((div_le_one h1γ).mpr (by linarith))
  have h1sub : 1 - γ / (1 + γ) = 1 / (1 + γ) := by field_simp [h1γ.ne']; ring
  have hmove_self : (mdmMoveKernel piRef paired vHat z).real {z} = 0 := by
    rw [hmove_sing z, mdmLocalWeight_def, bgMdmLocalWeight_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_mem_mdmChildren_self hpos_p z),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_mem_mdmParents_self hpos_p z), zero_div]
  have hlazy_self : (mdmLazyKernel piRef paired vHat γ z).real {z} = γ / (1 + γ) := by
    have : IsMarkovKernel (bgMdmMoveKernel piRef paired vHat 0) :=
      isMarkovKernel_bgMdmMoveKernel hpos_p hpi hv_all 0
    have hms : (bgMdmMoveKernel piRef paired vHat 0 z) {z} = 0 := by
      rw [mdmMoveKernel_def, Measure.real, ENNReal.toReal_eq_zero_iff] at hmove_self
      exact hmove_self.resolve_right (measure_ne_top _ _)
    rw [mdmLazyKernel_def, bgMdmLazyKernel_def, Measure.real,
      Kernel.lazyKernel_apply_singleton_self, hms, mul_zero, add_zero, ENNReal.toReal_ofReal hα0]
  have hlazy_ne : ∀ u ≠ z, (mdmLazyKernel piRef paired vHat γ z).real {u} =
      (1 / (1 + γ)) * (mdmMoveKernel piRef paired vHat z).real {u} := fun u huz ↦ by
    rw [mdmLazyKernel_def, bgMdmLazyKernel_def, ← mdmMoveKernel_def, Measure.real,
      Kernel.lazyKernel_apply_singleton_of_ne _ _ huz.symm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hα1, h1sub, Measure.real]
  have hlazy_child :
      ∑ u ∈ mdmChildren piRef paired z, (mdmLazyKernel piRef paired vHat γ z).real {u} =
        (1 / (1 + γ)) * (1 / 2) := by
    rw [← hsum_child, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦
      hlazy_ne u fun heq ↦ not_mem_mdmChildren_self hpos_p z (heq ▸ hu)
  have hlazy_parent :
      ∑ u ∈ mdmParents paired z, (mdmLazyKernel piRef paired vHat γ z).real {u} =
        (1 / (1 + γ)) * (1 / 2) := by
    rw [← hsum_parent, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦
      hlazy_ne u fun heq ↦ not_mem_mdmParents_self hpos_p z (heq ▸ hu)
  refine ⟨hW_pos, hsum_child, hsum_parent, ?_, ?_⟩
  · rw [hlazy_child, hlazy_self, h1sub]; field_simp [h1γ.ne']
  · rw [hlazy_parent, hlazy_self, h1sub]; field_simp [h1γ.ne']

/-- **Proposition (`prop:balanced_mdm_directional_balance`)**: under exact non-leaf values and
terminal leaf anchoring, size-`r` forward and backward masses coincide for every paired size
`r ≤ min k (n - k)`. When restricting transitions to paired sizes at a positive-value interior
state, move-conditioned forward and backward probabilities are both `1 / 2` for every `γ ≥ 0`. -/
theorem balanced_mdm_directional_balance
    {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hexact : ∀ z, ¬ isLeaf z → vHat z = idealValue piRef tau z)
    (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hk1 : 1 ≤ depth z) (hkn : depth z ≤ n - 1) (hVz : 0 < idealValue piRef tau z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let paired := blockSizes.filter fun r ↦ r ≤ min (depth z) (n - depth z)
    (∀ r, r ≤ min (depth z) (n - depth z) →
      mdmFwdMassOfSize piRef vHat z r =
        (Nat.choose (n - depth z) r : ℝ) * sCoeff n (depth z) r * idealValue piRef tau z ∧
      mdmBwdMassOfSize vHat z r =
        (Nat.choose (depth z) r : ℝ) * sCoeff n (depth z - r) r * idealValue piRef tau z ∧
      mdmFwdMassOfSize piRef vHat z r = mdmBwdMassOfSize vHat z r) ∧
      (0 < mdmTotalWeight piRef paired vHat z ∧
        (∑ u ∈ mdmChildren piRef paired z, (mdmMoveKernel piRef paired vHat z).real {u}) =
          1 / 2 ∧
        (∑ u ∈ mdmParents paired z, (mdmMoveKernel piRef paired vHat z).real {u}) = 1 / 2 ∧
        (∑ u ∈ mdmChildren piRef paired z, (mdmLazyKernel piRef paired vHat γ z).real {u}) /
          (1 - (mdmLazyKernel piRef paired vHat γ z).real {z}) = 1 / 2 ∧
        (∑ u ∈ mdmParents paired z, (mdmLazyKernel piRef paired vHat γ z).real {u}) /
          (1 - (mdmLazyKernel piRef paired vHat γ z).real {z}) = 1 / 2) := by
  intro paired
  have hv_reach : ∀ w ∈ reachableStates piRef, vHat w = idealValue piRef tau w := fun w hw ↦ by
    by_cases hlw : isLeaf w
    · rcases exists_embedLeaf_of_isLeaf hlw with ⟨y, rfl⟩
      have hypos : 0 < piRef y := by simpa [mem_reachableStates_iff] using hw
      rw [hleaf y, idealValue_embedLeaf_of_pos hypos]
    · exact hexact w hlw
  have hvz := hexact z (not_isLeaf_iff_depth_lt.mpr (by omega))
  have hmasses : ∀ r, r ≤ min (depth z) (n - depth z) →
      mdmFwdMassOfSize piRef vHat z r =
        (Nat.choose (n - depth z) r : ℝ) * sCoeff n (depth z) r * idealValue piRef tau z ∧
      mdmBwdMassOfSize vHat z r =
        (Nat.choose (depth z) r : ℝ) * sCoeff n (depth z - r) r * idealValue piRef tau z ∧
      mdmFwdMassOfSize piRef vHat z r = mdmBwdMassOfSize vHat z r := fun r hr ↦ by
    have hfwd : mdmFwdMassOfSize piRef vHat z r =
        (Nat.choose (n - depth z) r : ℝ) * sCoeff n (depth z) r * idealValue piRef tau z := by
      rw [mdmFwdMassOfSize_def,
        bgMdmFwdMassOfSize_zero_eq_of_values hpi htau hz fun _ _ _ hw ↦ hv_reach _ hw]; ring
    have hbwd : mdmBwdMassOfSize vHat z r =
        (Nat.choose (depth z) r : ℝ) * sCoeff n (depth z - r) r * idealValue piRef tau z := by
      rw [mdmBwdMassOfSize_def, bgMdmBwdMassOfSize_def]
      have hA_eq : ∀ A ∈ mdmBackwardBlocks z r,
          bgMdmBwdWeight vHat 0 z (remaskBlock z A) =
            sCoeff n (depth z - r) r * idealValue piRef tau z := fun A hA ↦ by
        rw [mem_mdmBackwardBlocks_iff] at hA
        rw [bgMdmBwdWeight_zero_eq_mdmLocalBwdWeight,
          mdmLocalBwdWeight_remaskBlock vHat hA.1, hA.2, hvz]
      rw [Finset.sum_congr rfl hA_eq, Finset.sum_const, card_mdmBackwardBlocks, nsmul_eq_mul,
        mul_assoc]
    exact ⟨hfwd, hbwd, by
      rw [hfwd, hbwd, choose_mul_sCoeff_eq (le_trans hr (min_le_left _ _)) (by omega)]⟩
  have hpos_p : ∀ r ∈ paired, 1 ≤ r := fun r hr ↦ hpos r (Finset.mem_filter.mp hr).1
  have hF_sum : (∑ u ∈ mdmChildren piRef paired z, bgMdmFwdWeight piRef vHat 0 z u) =
      ∑ r ∈ paired, mdmFwdMassOfSize piRef vHat z r := by
    rw [sum_mdmChildren]; simp_rw [mdmFwdMassOfSize_def, bgMdmFwdMassOfSize_def]
  have hB_sum : (∑ u ∈ mdmParents paired z, bgMdmBwdWeight vHat 0 z u) =
      ∑ r ∈ paired, mdmBwdMassOfSize vHat z r := by
    rw [sum_mdmParents]; simp_rw [mdmBwdMassOfSize_def, bgMdmBwdMassOfSize_def]
  have hF_eq_B : (∑ u ∈ mdmChildren piRef paired z, bgMdmFwdWeight piRef vHat 0 z u) =
      ∑ u ∈ mdmParents paired z, bgMdmBwdWeight vHat 0 z u := by
    rw [hF_sum, hB_sum]
    exact Finset.sum_congr rfl fun r hr ↦ (hmasses r (Finset.mem_filter.mp hr).2).2.2
  have h1p : 1 ∈ paired := Finset.mem_filter.mpr ⟨h1, le_min hk1 (by omega)⟩
  have hF_pos : 0 < ∑ u ∈ mdmChildren piRef paired z, bgMdmFwdWeight piRef vHat 0 z u := by
    rw [hF_sum]
    have hnn : ∀ r ∈ paired, 0 ≤ mdmFwdMassOfSize piRef vHat z r := fun r hr ↦ by
      rw [(hmasses r (Finset.mem_filter.mp hr).2).1]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sCoeff_nonneg _ _ _)) hVz.le
    have h1_pos : 0 < mdmFwdMassOfSize piRef vHat z 1 := by
      rw [(hmasses 1 (Finset.mem_filter.mp h1p).2).1]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (sCoeff_pos (by omega))) hVz
    exact lt_of_lt_of_le h1_pos (Finset.single_le_sum hnn h1p)
  have hv_all : ∀ w, 0 ≤ vHat w := fun w ↦ by
    by_cases hlw : isLeaf w
    · rcases exists_embedLeaf_of_isLeaf hlw with ⟨y, rfl⟩; rw [hleaf y]; exact htau y
    · rw [hexact w hlw]; exact idealValue_nonneg hpi htau w
  exact ⟨hmasses, mdm_paired_move_probs paired hpos_p hpi htau hv_all hleaf hz hF_eq_B hF_pos hγ⟩

end BalancedKernels

end BalancedMDM

/-! ### Single-Site AOAR Specialization (`blockSizes = {1}`) -/

section SingletonSpecialization

theorem mdmBlockEdge_singleton_iff {n : ℕ} {V : Type*} {p c : MaskedState n V} :
    mdmBlockEdge {1} p c ↔ ∃ j ∉ revealedSet p, ∃ a : V, revealSite p j a = c := by
  rw [mdmBlockEdge_iff_exists_revealBlock]
  constructor
  · rintro ⟨r, hr, A, hA, aA, rfl⟩
    rw [Finset.mem_singleton] at hr; subst hr
    rw [mem_mdmForwardBlocks_iff, Finset.card_eq_one] at hA
    rcases hA.2 with ⟨j, rfl⟩
    refine ⟨j, Finset.disjoint_right.mp hA.1 (Finset.mem_singleton_self j),
      aA ⟨j, Finset.mem_singleton_self j⟩, (revealBlock_singleton p j aA).symm⟩
  · rintro ⟨j, hj, a, rfl⟩
    refine ⟨1, Finset.mem_singleton_self 1, {j},
      mem_mdmForwardBlocks_iff.mpr ⟨Finset.disjoint_singleton_right.mpr hj, rfl⟩,
      fun _ ↦ a, revealBlock_singleton p j (fun _ ↦ a)⟩

theorem mem_mdmChildren_singleton_iff {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {z u : MaskedState n V} :
    u ∈ mdmChildren piRef {1} z ↔
      u ∈ reachableStates piRef ∧ ∃ j ∉ revealedSet z, ∃ a : V, revealSite z j a = u := by
  rw [mem_mdmChildren_iff, mdmBlockEdge_singleton_iff]

theorem mem_mdmParents_singleton_iff {n : ℕ} {V : Type*} [DecidableEq V] {z u : MaskedState n V} :
    u ∈ mdmParents {1} z ↔ ∃ i ∈ revealedSet z, remaskSite z i = u := by
  rw [mem_mdmParents_iff, mdmBlockEdge_iff_exists_remaskBlock]
  constructor
  · rintro ⟨r, hr, A, hA, rfl⟩
    rw [Finset.mem_singleton] at hr; subst hr
    rw [mem_mdmBackwardBlocks_iff, Finset.card_eq_one] at hA
    rcases hA.2 with ⟨i, rfl⟩
    exact ⟨i, hA.1 (Finset.mem_singleton_self i), (remaskBlock_singleton z i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨1, Finset.mem_singleton_self 1, {i},
      mem_mdmBackwardBlocks_iff.mpr ⟨Finset.singleton_subset_iff.mpr hi, rfl⟩,
      remaskBlock_singleton z i⟩

theorem bgMdmFwdWeight_revealSite {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (lam : ℝ)
    {z : MaskedState n V} {j : Fin n} (hj : j ∉ revealedSet z) (a : V) :
    bgMdmFwdWeight piRef vHat lam z (revealSite z j a) =
      if isLeaf (revealSite z j a) then
        sCoeff n (depth z) 1 * condRefSingle piRef z j a * vHat (revealSite z j a)
      else vHat z ^ lam * (sCoeff n (depth z) 1 * condRefSingle piRef z j a *
        vHat (revealSite z j a)) := by
  have hsdiff : revealedSet (revealSite z j a) \ revealedSet z = {j} := by
    rw [revealedSet_revealSite, Finset.insert_sdiff_of_notMem _ hj, Finset.sdiff_self]; rfl
  rw [bgMdmFwdWeight_def, mdmLocalFwdWeight_def, hsdiff, Finset.card_singleton, condRefSingle_def]

theorem bgMdmBwdWeight_remaskSite {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ) (lam : ℝ)
    {z : MaskedState n V} {i : Fin n} (hi : i ∈ revealedSet z) :
    bgMdmBwdWeight vHat lam z (remaskSite z i) =
      if isLeaf z then sCoeff n (depth z - 1) 1 * vHat z
      else sCoeff n (depth z - 1) 1 * vHat z * vHat (remaskSite z i) ^ lam := by
  have hsdiff : revealedSet z \ revealedSet (remaskSite z i) = {i} := by
    rw [← remaskBlock_singleton, sdiff_revealedSet_remaskBlock (Finset.singleton_subset_iff.mpr hi)]
  rw [bgMdmBwdWeight_def, mdmLocalBwdWeight_def, hsdiff, Finset.card_singleton]

theorem bgMdmTotalWeight_singleton {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgMdmTotalWeight piRef {1} vHat lam z =
      (∑ j ∈ Finset.univ \ revealedSet z, ∑ a : V,
        if revealSite z j a ∈ reachableStates piRef then
          bgMdmFwdWeight piRef vHat lam z (revealSite z j a) else 0) +
      (∑ i ∈ revealedSet z, bgMdmBwdWeight vHat lam z (remaskSite z i)) := by
  rw [bgMdmTotalWeight_def, sum_mdmChildren, sum_mdmParents,
    Finset.sum_singleton, Finset.sum_singleton]
  congr 1
  · rw [mdmForwardBlocks_def, Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let e : (({j} : Finset (Fin n)) → V) ≃ V :=
      { toFun := fun a ↦ a ⟨j, Finset.mem_singleton_self j⟩, invFun := fun a _ ↦ a
        left_inv := fun a ↦ funext fun ⟨x, hx⟩ ↦ by
          have hxj := Finset.mem_singleton.mp hx; subst hxj; rfl
        right_inv := fun _ ↦ rfl }
    refine Finset.sum_equiv e (by intro _; simp) fun aA _ ↦ ?_
    change (if revealBlock z {j} aA ∈ reachableStates piRef then
        bgMdmFwdWeight piRef vHat lam z (revealBlock z {j} aA) else 0) =
      if revealSite z j (e aA) ∈ reachableStates piRef then
        bgMdmFwdWeight piRef vHat lam z (revealSite z j (e aA)) else 0
    rw [revealBlock_singleton z j aA]; rfl
  · rw [mdmBackwardBlocks_def, Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change bgMdmBwdWeight vHat lam z (remaskBlock z {i}) =
      bgMdmBwdWeight vHat lam z (remaskSite z i)
    rw [remaskBlock_singleton]

theorem bgMdmEdgeWeight_singleton_revealSite {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hv : ∀ w, 0 ≤ vHat w) (lam : ℝ)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) {j : Fin n} (hj : j ∉ revealedSet z)
    {a : V} (hchild : revealSite z j a ∈ reachableStates piRef) :
    (bgMdmEdgeWeight piRef tau {1} vHat lam z (revealSite z j a) : ℝ) =
      if isLeaf (revealSite z j a) then
        sCoeff n (n - 1) 1 * tiltedMass piRef tau (revealSite z j a)
      else sCoeff n (depth z) 1 * (refMass piRef (revealSite z j a) *
        vHat (revealSite z j a)) * vHat z ^ lam := by
  have hedge := mdmBlockEdge_singleton_iff.mpr ⟨j, hj, a, rfl⟩
  have hsdiff : revealedSet (revealSite z j a) \ revealedSet z = {j} := by
    rw [revealedSet_revealSite, Finset.insert_sdiff_of_notMem _ hj, Finset.sdiff_self]; rfl
  have hnotb : ¬ (mdmBlockEdge {1} (revealSite z j a) z ∧
      revealSite z j a ∈ reachableStates piRef ∧ z ∈ reachableStates piRef) := fun h ↦
    mdmBlockEdge_asymm (by simp) hedge h.1
  rw [bgMdmEdgeWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hedge, hz, hchild⟩ h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnotb, max_eq_left zero_le]
  dsimp only
  rw [hsdiff, Finset.card_singleton,
    Real.coe_toNNReal _ (bgMdmFwdTerm_nonneg hpi htau hv lam z _ 1)]

end SingletonSpecialization

end Papers.arxiv_2606_28301

