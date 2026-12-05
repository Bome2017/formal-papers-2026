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

public import Papers.arxiv_2606_28301.AOARGraph
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive AOAR-VGB Markov Chain

Formalization of primitive AOAR-VGB (`def:primitive_aoar_weights`), its weighted-graph
representation (`thm:primitive_weighted_graph`), exact stationary distribution
(`cor:primitive_exact_stationary`), and exponential `2^{-n}` leaf dilution
(`prop:primitive_leaf_dilution`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- `\label{def:primitive_aoar_weights}`, `\label{thm:primitive_weighted_graph}`,
  `\label{cor:primitive_exact_stationary}`, `\label{prop:primitive_leaf_dilution}`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 2. Primitive AOAR-VGB -/

section PrimitiveAOAR

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric edge weight `f_PM(u, v)` of the primitive AOAR-VGB conductance network. -/
noncomputable def primEdgeWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (u v : MaskedState n V) : ℝ≥0 :=
  if aoarAdj piRef u v then
    if depth u < depth v then Real.toNNReal (pluggedTiltedMass piRef vHat v)
    else Real.toNNReal (pluggedTiltedMass piRef vHat u)
  else 0

theorem primEdgeWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (u v : MaskedState n V) :
    primEdgeWeight piRef vHat u v =
      if aoarAdj piRef u v then
        if depth u < depth v then Real.toNNReal (pluggedTiltedMass piRef vHat v)
        else Real.toNNReal (pluggedTiltedMass piRef vHat u)
      else 0 := by rfl

theorem isConductanceNetwork_primEdgeWeight (piRef : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) :
    ProbabilityTheory.IsConductanceNetwork (primEdgeWeight piRef vHat) :=
  aoar_isConductanceNetwork (fun _ _ ↦ rfl)

/-- Primitive AOAR-VGB local transition weights `w_PM(z → u)`. -/
noncomputable def primLocalWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z u : MaskedState n V) : ℝ :=
  if z ∈ reachableStates piRef then
    if u ∈ aoarChildren piRef z then (refMass piRef u / refMass piRef z) * vHat u
    else if u ∈ aoarParents z then vHat z
    else 0
  else 0

theorem primLocalWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z u : MaskedState n V) :
    primLocalWeight piRef vHat z u =
      if z ∈ reachableStates piRef then
        if u ∈ aoarChildren piRef z then (refMass piRef u / refMass piRef z) * vHat u
        else if u ∈ aoarParents z then vHat z
        else 0
      else 0 := by rfl

theorem primLocalWeight_revealSite {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (vHat : MaskedState n V → ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    {j : Fin n} (hj : j ∉ revealedSet z) (a : V) :
    primLocalWeight piRef vHat z (revealSite z j a) =
      condRefSingle piRef z j a * vHat (revealSite z j a) := by
  by_cases hcr : revealSite z j a ∈ reachableStates piRef
  · have hmem : revealSite z j a ∈ aoarChildren piRef z :=
      mem_aoarChildren_iff.mpr ⟨hz, hcr, j, hj, a, rfl⟩
    simp only [primLocalWeight_def, hz, hmem, ↓reduceIte, condRefSingle_eq_div hz]
  · have hnotc : revealSite z j a ∉ aoarChildren piRef z :=
      fun h ↦ hcr (mem_aoarChildren_iff.mp h).2.1
    have hnotp : revealSite z j a ∉ aoarParents z := fun h ↦ by
      have := depth_revealSite_of_notMem hj a; have := depth_mem_aoarParents h; omega
    have href0 : refMass piRef (revealSite z j a) = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hcr (mem_reachableStates_iff.mpr hlt)) (refMass_nonneg hpi _)
    simp only [primLocalWeight_def, hz, hnotc, hnotp, ↓reduceIte, condRefSingle_eq_div hz,
      href0, zero_div, zero_mul]

theorem primLocalWeight_remaskSite (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) {i : Fin n}
    (hi : i ∈ revealedSet z) :
    primLocalWeight piRef vHat z (remaskSite z i) = vHat z := by
  have hmem : remaskSite z i ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
  have hnotc : remaskSite z i ∉ aoarChildren piRef z :=
    Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hmem
  simp only [primLocalWeight_def, hz, hnotc, hmem, ↓reduceIte]

theorem refMass_mul_primLocalWeight {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (z u : MaskedState n V) :
    refMass piRef z * primLocalWeight piRef vHat z u = (primEdgeWeight piRef vHat z u : ℝ) := by
  by_cases hz : z ∈ reachableStates piRef
  · have hzpos : 0 < refMass piRef z := mem_reachableStates_iff.mp hz
    by_cases huc : u ∈ aoarChildren piRef z
    · have hadj : aoarAdj piRef z u := (mem_aoarNeighbors_iff hpi).mp
        (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_left _ huc)
      have hlt : depth z < depth u := by have := depth_mem_aoarChildren huc; omega
      have hnn := pluggedTiltedMass_nonneg hpi (hv u (mem_aoarChildren_iff.mp huc).2.1)
      simp only [primLocalWeight_def, hz, huc, ↓reduceIte, primEdgeWeight_def, hadj, hlt]
      rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_def]; field_simp [hzpos.ne']
    · by_cases hup : u ∈ aoarParents z
      · have hadj : aoarAdj piRef z u := (mem_aoarNeighbors_iff hpi).mp
          (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_right _ hup)
        have hlt : ¬ depth z < depth u := by have := depth_mem_aoarParents hup; omega
        simp only [primLocalWeight_def, hz, huc, hup, ↓reduceIte, primEdgeWeight_def, hadj, hlt]
        rw [Real.coe_toNNReal _ (pluggedTiltedMass_nonneg hpi (hv z hz)), pluggedTiltedMass_def]
      · have hnadj : ¬ aoarAdj piRef z u := fun h ↦ by
          have := (mem_aoarNeighbors_iff hpi).mpr h
          rw [aoarNeighbors_eq_union hz, Finset.mem_union] at this; tauto
        simp [primLocalWeight_def, hz, huc, hup, primEdgeWeight_def, hnadj]
  · simp [primLocalWeight_def, hz, primEdgeWeight_def,
      show ¬ aoarAdj piRef z u from fun h ↦ hz ((aoarAdj_def _ _ _).mp h).1]

/-- Total local primitive AOAR-VGB normalizing weight `W_PM(z)`. -/
noncomputable def primTotalWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarNeighbors piRef z, primLocalWeight piRef vHat z u

theorem primTotalWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) :
    primTotalWeight piRef vHat z =
      ∑ u ∈ aoarNeighbors piRef z, primLocalWeight piRef vHat z u := by rfl

/-- Weighted vertex degree `D_PM(z)` in the primitive AOAR-VGB network. -/
noncomputable def primWeightedDegree (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) : ℝ :=
  ProbabilityTheory.vertexConductance (primEdgeWeight piRef vHat) z

theorem primWeightedDegree_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (z : MaskedState n V) :
    primWeightedDegree piRef vHat z =
      ProbabilityTheory.vertexConductance (primEdgeWeight piRef vHat) z := by rfl

theorem primWeightedDegree_eq_refMass_mul_primTotalWeight {piRef : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) {vHat : MaskedState n V → ℝ}
    (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z) (z : MaskedState n V) :
    primWeightedDegree piRef vHat z = refMass piRef z * primTotalWeight piRef vHat z := by
  rw [primWeightedDegree_def, ProbabilityTheory.vertexConductance_def, primTotalWeight_def,
    Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z))]
  · exact Finset.sum_congr rfl fun u _ ↦ (refMass_mul_primLocalWeight hpi hv z u).symm
  · intro u _ hu
    have hnadj : ¬ aoarAdj piRef z u := fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h)
    simp [primEdgeWeight_def, hnadj]

/-- Non-self primitive AOAR-VGB move kernel `K_PM`. -/
noncomputable def primMoveKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
    if primTotalWeight piRef vHat z = 0 then Measure.dirac z
    else ∑ u ∈ aoarNeighbors piRef z,
      ENNReal.ofReal (primLocalWeight piRef vHat z u / primTotalWeight piRef vHat z) •
        Measure.dirac u

theorem primMoveKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) :
    primMoveKernel piRef vHat = ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
      if primTotalWeight piRef vHat z = 0 then Measure.dirac z
      else ∑ u ∈ aoarNeighbors piRef z,
        ENNReal.ofReal (primLocalWeight piRef vHat z u / primTotalWeight piRef vHat z) •
          Measure.dirac u := by rfl

theorem primMoveKernel_apply
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (z : MaskedState n V) :
    primMoveKernel piRef vHat z =
      if primTotalWeight piRef vHat z = 0 then Measure.dirac z
      else ∑ u ∈ aoarNeighbors piRef z,
        ENNReal.ofReal (primLocalWeight piRef vHat z u / primTotalWeight piRef vHat z) •
          Measure.dirac u := by rfl

/-- `γ`-held primitive AOAR-VGB Markov kernel `P_PM^{(γ)}`. -/
noncomputable def primLazyKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (γ : ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  (primMoveKernel piRef vHat).lazyKernel (γ / (1 + γ))

theorem primLazyKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (γ : ℝ) :
    primLazyKernel piRef vHat γ =
      (primMoveKernel piRef vHat).lazyKernel (γ / (1 + γ)) := by rfl

/-- Normalized stationary distribution `μ_PM` of the primitive AOAR-VGB conductance network. -/
noncomputable def primStationary
    [MeasurableSpace (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) : Measure (MaskedState n V) :=
  (ENNReal.ofReal (ProbabilityTheory.totalConductance (primEdgeWeight piRef vHat)))⁻¹ •
    ProbabilityTheory.conductanceMeasure (primEdgeWeight piRef vHat)

theorem primStationary_def
    [MeasurableSpace (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) :
    primStationary piRef vHat =
      (ENNReal.ofReal (ProbabilityTheory.totalConductance (primEdgeWeight piRef vHat)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (primEdgeWeight piRef vHat) := by rfl

theorem primStationary_real_singleton
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (htot : 0 < ProbabilityTheory.totalConductance (primEdgeWeight piRef vHat))
    (z : MaskedState n V) :
    (primStationary piRef vHat).real {z} =
      primWeightedDegree piRef vHat z /
        ProbabilityTheory.totalConductance (primEdgeWeight piRef vHat) := by
  rw [primStationary_def, primWeightedDegree_def]
  exact aoar_stationary_real_singleton htot z

theorem primMoveKernel_eq_conductanceKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z) :
    primMoveKernel piRef vHat =
      ProbabilityTheory.conductanceKernel (primEdgeWeight piRef vHat) := by
  rw [primMoveKernel_def]
  exact aoar_moveKernel_eq_conductanceKernel hpi
    (fun z u hnadj ↦ by rw [primEdgeWeight_def]; simp [hnadj])
    (fun z _ u _ ↦ (refMass_mul_primLocalWeight hpi hv z u).symm)
    (fun z hz ↦ mem_reachableStates_iff.mp hz)
    (fun z hnot ↦ by simp [aoarNeighbors_of_notMem hnot])

theorem primLazyKernel_eq_conductanceKernel_lazy
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z) (γ : ℝ) :
    primLazyKernel piRef vHat γ =
      (ProbabilityTheory.conductanceKernel (primEdgeWeight piRef vHat)).lazyKernel
        (γ / (1 + γ)) := by
  rw [primLazyKernel_def, primMoveKernel_eq_conductanceKernel hpi hv]

theorem primMoveKernel_isMarkovKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z) :
    ProbabilityTheory.IsMarkovKernel (primMoveKernel piRef vHat) := by
  rw [primMoveKernel_eq_conductanceKernel hpi hv]; infer_instance

theorem primLazyKernel_isMarkovKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ProbabilityTheory.IsMarkovKernel (primLazyKernel piRef vHat γ) := by
  have := primMoveKernel_isMarkovKernel hpi hv
  rw [primLazyKernel_def]
  exact ProbabilityTheory.Kernel.isMarkovKernel_lazyKernel
    (div_nonneg hγ (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))

theorem primLazyKernel_real_singleton_self
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {γ : ℝ} (hγ : 0 ≤ γ) {z : MaskedState n V}
    (hW : 0 < primTotalWeight piRef vHat z) :
    (primLazyKernel piRef vHat γ z).real {z} = γ / (1 + γ) := by
  have hz : z ∈ reachableStates piRef := by
    by_contra hnot
    have h0 : primTotalWeight piRef vHat z = 0 := by
      simp [primTotalWeight_def, aoarNeighbors_of_notMem hnot]
    linarith
  have hdeg : 0 < ProbabilityTheory.vertexConductance (primEdgeWeight piRef vHat) z := by
    rw [← primWeightedDegree_def, primWeightedDegree_eq_refMass_mul_primTotalWeight hpi hv z]
    exact mul_pos (mem_reachableStates_iff.mp hz) hW
  have hself : primEdgeWeight piRef vHat z z = 0 := by simp [primEdgeWeight_def, aoarAdj_irrefl]
  rw [primLazyKernel_eq_conductanceKernel_lazy hpi hv γ, Measure.real_def,
    ProbabilityTheory.Kernel.lazyKernel_apply_singleton_self,
    ProbabilityTheory.conductanceKernel_apply_singleton_of_pos hdeg z, hself, NNReal.coe_zero,
    zero_div, ENNReal.ofReal_zero, mul_zero, add_zero,
    ENNReal.toReal_ofReal (div_nonneg hγ (by linarith))]

theorem primLazyKernel_real_singleton_of_ne
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {z u : MaskedState n V} (hzu : z ≠ u) :
    (primLazyKernel piRef vHat γ z).real {u} =
      (1 / (1 + γ)) * (primMoveKernel piRef vHat z).real {u} := by
  have h1 : 1 - γ / (1 + γ) = 1 / (1 + γ) := by
    field_simp [show (1 + γ : ℝ) ≠ 0 by linarith]; ring
  rw [primLazyKernel_def, Measure.real_def,
    ProbabilityTheory.Kernel.lazyKernel_apply_singleton_of_ne _ _ hzu,
    ENNReal.toReal_mul, h1, ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)),
    Measure.real_def]

theorem isReversible_primLazyKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z) (γ : ℝ) :
    (primLazyKernel piRef vHat γ).IsReversible (primStationary piRef vHat) := by
  rw [primStationary_def]
  exact aoar_reversible_lazyKernel (isConductanceNetwork_primEdgeWeight piRef vHat) rfl γ
    (primLazyKernel_eq_conductanceKernel_lazy hpi hv γ)

theorem invariant_primLazyKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (primLazyKernel piRef vHat γ).Invariant (primStationary piRef vHat) := by
  rw [primStationary_def]
  exact aoar_invariant_lazyKernel (isConductanceNetwork_primEdgeWeight piRef vHat) rfl hγ
    (primLazyKernel_eq_conductanceKernel_lazy hpi hv γ)

theorem primWeightedDegree_embedLeaf {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {tau : LeafSeq n V → ℝ} (hanc : isTerminalAnchored vHat tau) (y : LeafSeq n V) :
    primWeightedDegree piRef vHat (embedLeaf y) = (n : ℝ) * (piRef y * tau y) := by
  rw [primWeightedDegree_def]
  simpa using aoar_weightedDegree_embedLeaf hpi tau (primEdgeWeight piRef vHat) 1
    (fun z u hnadj ↦ by rw [primEdgeWeight_def]; simp [hnadj])
    (fun y' hy' p hp ↦ by
      have hadj : aoarAdj piRef (embedLeaf y') p := (mem_aoarNeighbors_iff hpi).mp
        (by rw [aoarNeighbors_eq_union hy', aoarChildren_embedLeaf, Finset.empty_union]; exact hp)
      have hdp : ¬ depth (embedLeaf y') < depth p := by
        have := depth_mem_aoarParents hp; omega
      have hnn : 0 ≤ piRef y' * tau y' :=
        mul_nonneg (hpi y') ((isTerminalAnchored_def _ _).mp hanc y' ▸ hv _ hy')
      rw [primEdgeWeight_def]; simp only [hadj, hdp, ↓reduceIte]
      rw [Real.coe_toNNReal _ (by rw [pluggedTiltedMass_embedLeaf piRef hanc y']; exact hnn),
        pluggedTiltedMass_embedLeaf piRef hanc y', one_mul])
    (fun y' h0 ↦ by simp [h0]) y

theorem totalConductance_primEdgeWeight_pos {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau) :
    0 < ProbabilityTheory.totalConductance (primEdgeWeight piRef vHat) :=
  aoar_totalConductance_pos_of_leaf hn hZ one_pos fun y ↦ by
    rw [mul_one, ← primWeightedDegree_def, primWeightedDegree_embedLeaf hpi hv hanc y]

/-- **Theorem (`thm:primitive_weighted_graph`)**: primitive AOAR-VGB coincides with the `γ`-held
conductance random walk for `primEdgeWeight`, is reversible and stationary with respect to
`primStationary`, and under terminal anchoring its leaf-conditioned stationary law equals
`tiltedTarget`. -/
theorem primitive_weighted_graph
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (_htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    primMoveKernel piRef vHat =
        ProbabilityTheory.conductanceKernel (primEdgeWeight piRef vHat) ∧
      primLazyKernel piRef vHat γ =
        (ProbabilityTheory.conductanceKernel (primEdgeWeight piRef vHat)).lazyKernel
          (γ / (1 + γ)) ∧
      IsProbabilityMeasure (primStationary piRef vHat) ∧
      (primLazyKernel piRef vHat γ).IsReversible (primStationary piRef vHat) ∧
      (primLazyKernel piRef vHat γ).Invariant (primStationary piRef vHat) ∧
      ∀ y : LeafSeq n V,
        (primStationary piRef vHat).real {embedLeaf y} /
            (∑ y' : LeafSeq n V, (primStationary piRef vHat).real {embedLeaf y'}) =
          tiltedTarget piRef tau y := by
  have htot := totalConductance_primEdgeWeight_pos hpi hv hanc hn hZ
  refine ⟨primMoveKernel_eq_conductanceKernel hpi hv,
    primLazyKernel_eq_conductanceKernel_lazy hpi hv γ, ?_,
    isReversible_primLazyKernel hpi hv γ, invariant_primLazyKernel hpi hv hγ, fun y ↦ ?_⟩
  · rw [primStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  · exact aoar_leaf_cond_eq_tiltedTarget hZ htot (Nat.cast_ne_zero.mpr hn.ne')
      (fun y' ↦ primWeightedDegree_embedLeaf hpi hv hanc y') y

/-- **Corollary (`cor:primitive_exact_stationary`)**: under exact values `V̂ = V*`, the primitive
weighted degree satisfies `D_PM(z) = n * U*(x, z)` and the stationary law satisfies
`μ_PM*(z) = U*(x, z) / (2^n Z(x))`. -/
theorem primitive_exact_stationary
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hn : 0 < n) (hZ : 0 < normConst piRef tau) :
    (∀ z : MaskedState n V,
      primWeightedDegree piRef (idealValue piRef tau) z = (n : ℝ) * tiltedMass piRef tau z) ∧
    ProbabilityTheory.totalConductance (primEdgeWeight piRef (idealValue piRef tau)) =
      (n : ℝ) * (2 : ℝ) ^ n * normConst piRef tau ∧
    ∀ z : MaskedState n V,
      (primStationary piRef (idealValue piRef tau)).real {z} =
        tiltedMass piRef tau z / ((2 : ℝ) ^ n * normConst piRef tau) := by
  have hdeg : ∀ z : MaskedState n V,
      primWeightedDegree piRef (idealValue piRef tau) z = (n : ℝ) * tiltedMass piRef tau z :=
    fun z ↦ by
      by_cases hz : z ∈ reachableStates piRef
      · rw [primWeightedDegree_def, ProbabilityTheory.vertexConductance_def,
          ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z)),
          aoarNeighbors_eq_union hz, Finset.sum_union (aoarChildren_disjoint_aoarParents piRef z)]
        · have hf : ∀ c ∈ aoarChildren piRef z,
              (primEdgeWeight piRef (idealValue piRef tau) z c : ℝ) =
                tiltedMass piRef tau c := fun c hc ↦ by
            have hadj := (mem_aoarNeighbors_iff hpi).mp
              (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_left _ hc)
            have hlt : depth z < depth c := by have := depth_mem_aoarChildren hc; omega
            have hnn : 0 ≤ pluggedTiltedMass piRef (idealValue piRef tau) c := by
              rw [pluggedTiltedMass_idealValue hpi htau]; exact tiltedMass_nonneg hpi htau c
            rw [primEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte]
            rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_idealValue hpi htau]
          have hb : ∀ p ∈ aoarParents z,
              (primEdgeWeight piRef (idealValue piRef tau) z p : ℝ) =
                tiltedMass piRef tau z := fun p hp ↦ by
            have hadj := (mem_aoarNeighbors_iff hpi).mp
              (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_right _ hp)
            have hlt : ¬ depth z < depth p := by have := depth_mem_aoarParents hp; omega
            have hnn : 0 ≤ pluggedTiltedMass piRef (idealValue piRef tau) z := by
              rw [pluggedTiltedMass_idealValue hpi htau]; exact tiltedMass_nonneg hpi htau z
            rw [primEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte]
            rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_idealValue hpi htau]
          rw [Finset.sum_congr rfl hf, Finset.sum_congr rfl hb,
            aoar_sum_children_tiltedMass hpi htau hz, Finset.sum_const, card_aoarParents,
            nsmul_eq_mul, ← add_mul]
          congr 1; exact_mod_cast Nat.sub_add_cancel (depth_le z)
        · intro u _ hu
          have hnadj : ¬ aoarAdj piRef z u := fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h)
          simp [primEdgeWeight_def, hnadj]
      · have hM0 : refMass piRef z = 0 :=
          le_antisymm (not_lt.mp fun hlt ↦ hz (mem_reachableStates_iff.mpr hlt))
            (refMass_nonneg hpi _)
        have hU0 : tiltedMass piRef tau z = 0 := by
          rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul]
        simp [primWeightedDegree_def, ProbabilityTheory.vertexConductance_def, primEdgeWeight_def,
          show ∀ u, ¬ aoarAdj piRef z u from fun _ h ↦ hz ((aoarAdj_def _ _ _).mp h).1, hU0]
  have htot_eq : ProbabilityTheory.totalConductance (primEdgeWeight piRef (idealValue piRef tau)) =
      (n : ℝ) * (2 : ℝ) ^ n * normConst piRef tau := by
    rw [ProbabilityTheory.totalConductance_def]
    simp_rw [← primWeightedDegree_def, hdeg, ← Finset.mul_sum, sum_tiltedMass_univ]; ring
  have htot_pos :
      0 < ProbabilityTheory.totalConductance (primEdgeWeight piRef (idealValue piRef tau)) := by
    rw [htot_eq]; exact mul_pos (mul_pos (Nat.cast_pos.mpr hn) (pow_pos two_pos n)) hZ
  refine ⟨hdeg, htot_eq, fun z ↦ ?_⟩
  rw [primStationary_real_singleton htot_pos z, hdeg z, htot_eq]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- **Proposition (`prop:primitive_leaf_dilution`)**: under exact values `V̂ = V*`, the primitive
stationary distribution assigns mass `C(n, k) / 2^n` to depth `k` and `2^{-n}` to leaves. -/
theorem primitive_leaf_dilution
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hn : 0 < n) (hZ : 0 < normConst piRef tau) :
    (∀ k : ℕ,
      ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = k),
        (primStationary piRef (idealValue piRef tau)).real {z} =
          (Nat.choose n k : ℝ) / (2 : ℝ) ^ n) ∧
    (∑ y : LeafSeq n V,
      (primStationary piRef (idealValue piRef tau)).real {embedLeaf y} = (2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨_, _, hstat⟩ := primitive_exact_stationary hpi htau hn hZ
  constructor
  · intro k; simp_rw [hstat, ← Finset.sum_div, sum_depth_eq_tiltedMass]; field_simp [hZ.ne']
  · rw [aoar_sum_embedLeaf_eq_sum_depth_n (fun z ↦
      (primStationary piRef (idealValue piRef tau)).real {z})]
    simp_rw [hstat, ← Finset.sum_div, sum_depth_eq_tiltedMass, Nat.choose_self, Nat.cast_one,
      one_mul, inv_pow]
    field_simp [hZ.ne']

end PrimitiveAOAR


end Papers.arxiv_2606_28301
