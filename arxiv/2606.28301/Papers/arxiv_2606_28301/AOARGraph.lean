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

public import Papers.arxiv_2606_28301.MaskedStates
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AOAR Graph Neighborhoods, Terminal Anchoring, and Conductance Bridges

Single-site AOAR graph neighborhoods (`aoarChildren`, `aoarParents`, `aoarNeighbors`, `aoarAdj`),
terminal anchoring, plug-in tilted mass, and conductance-kernel bridge lemmas used across the
primitive, balanced, and geometric balanced AOAR-VGB chains.

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 1. AOAR Graph Neighborhoods and Terminal Anchoring -/

section AOARGraph

/-- Terminal anchoring condition `V̂(x, y) = τ(x, y)` on all fully revealed leaves `y ∈ V^n`. -/
def isTerminalAnchored {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (tau : LeafSeq n V → ℝ) : Prop :=
  ∀ y : LeafSeq n V, vHat (embedLeaf y) = tau y

theorem isTerminalAnchored_def {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (tau : LeafSeq n V → ℝ) :
    isTerminalAnchored vHat tau ↔ ∀ y : LeafSeq n V, vHat (embedLeaf y) = tau y := by rfl

theorem isTerminalAnchored_idealValue {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 < piRef y) :
    isTerminalAnchored (idealValue piRef tau) tau :=
  fun y ↦ idealValue_embedLeaf_of_pos (hpi y)

/-- Plug-in tilted mass `Û(x, z) = M_ref(x, z) * V̂(x, z)`. -/
def pluggedTiltedMass {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (z : MaskedState n V) : ℝ :=
  refMass piRef z * vHat z

theorem pluggedTiltedMass_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (z : MaskedState n V) :
    pluggedTiltedMass piRef vHat z = refMass piRef z * vHat z := by rfl

theorem pluggedTiltedMass_idealValue {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (z : MaskedState n V) :
    pluggedTiltedMass piRef (idealValue piRef tau) z = tiltedMass piRef tau z :=
  refMass_mul_idealValue hpi htau z

theorem pluggedTiltedMass_nonneg {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) {z : MaskedState n V} (hv : 0 ≤ vHat z) :
    0 ≤ pluggedTiltedMass piRef vHat z :=
  mul_nonneg (refMass_nonneg hpi z) hv

theorem pluggedTiltedMass_embedLeaf {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) {vHat : MaskedState n V → ℝ} {tau : LeafSeq n V → ℝ}
    (hanc : isTerminalAnchored vHat tau) (y : LeafSeq n V) :
    pluggedTiltedMass piRef vHat (embedLeaf y) = piRef y * tau y := by
  rw [pluggedTiltedMass_def, refMass_embedLeaf, hanc y]

section Adjacency

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric single-site AOAR adjacency on `reachableStates piRef`. -/
def aoarAdj (piRef : LeafSeq n V → ℝ) (u v : MaskedState n V) : Prop :=
  u ∈ reachableStates piRef ∧ v ∈ reachableStates piRef ∧
    ((∃ j ∉ revealedSet u, ∃ a : V, v = revealSite u j a) ∨
      (∃ j ∉ revealedSet v, ∃ a : V, u = revealSite v j a))

theorem aoarAdj_def (piRef : LeafSeq n V → ℝ) (u v : MaskedState n V) :
    aoarAdj piRef u v ↔
      u ∈ reachableStates piRef ∧ v ∈ reachableStates piRef ∧
        ((∃ j ∉ revealedSet u, ∃ a : V, v = revealSite u j a) ∨
          (∃ j ∉ revealedSet v, ∃ a : V, u = revealSite v j a)) := by rfl

theorem aoarAdj_symm {piRef : LeafSeq n V → ℝ} {u v : MaskedState n V} :
    aoarAdj piRef u v ↔ aoarAdj piRef v u := by
  constructor <;> rintro ⟨h1, h2, h | h⟩
  · exact ⟨h2, h1, Or.inr h⟩
  · exact ⟨h2, h1, Or.inl h⟩
  · exact ⟨h2, h1, Or.inr h⟩
  · exact ⟨h2, h1, Or.inl h⟩

theorem aoarAdj_irrefl (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) :
    ¬ aoarAdj piRef z z := by
  rintro ⟨_, _, ⟨j, hj, a, heq⟩ | ⟨j, hj, a, heq⟩⟩ <;>
    exact absurd (congrArg depth heq) (by rw [depth_revealSite_of_notMem hj a]; omega)

theorem aoarAdj_depth_cases {piRef : LeafSeq n V → ℝ} {u v : MaskedState n V}
    (h : aoarAdj piRef u v) :
    depth v = depth u + 1 ∨ depth u = depth v + 1 := by
  rcases h with ⟨_, _, ⟨j, hj, a, rfl⟩ | ⟨j, hj, a, rfl⟩⟩
  · exact Or.inl (depth_revealSite_of_notMem hj a)
  · exact Or.inr (depth_revealSite_of_notMem hj a)

/-- Reachable one-step forward AOAR children `C_AOAR(z)`. -/
noncomputable def aoarChildren (piRef : LeafSeq n V → ℝ)
    (z : MaskedState n V) : Finset (MaskedState n V) :=
  Finset.univ.filter fun c ↦
    z ∈ reachableStates piRef ∧ c ∈ reachableStates piRef ∧
      ∃ j ∉ revealedSet z, ∃ a : V, c = revealSite z j a

theorem aoarChildren_def (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) :
    aoarChildren piRef z =
      Finset.univ.filter fun c ↦
        z ∈ reachableStates piRef ∧ c ∈ reachableStates piRef ∧
          ∃ j ∉ revealedSet z, ∃ a : V, c = revealSite z j a := by rfl

@[simp] theorem mem_aoarChildren_iff {piRef : LeafSeq n V → ℝ} {z c : MaskedState n V} :
    c ∈ aoarChildren piRef z ↔
      z ∈ reachableStates piRef ∧ c ∈ reachableStates piRef ∧
        ∃ j ∉ revealedSet z, ∃ a : V, c = revealSite z j a := by simp [aoarChildren_def]

theorem depth_mem_aoarChildren {piRef : LeafSeq n V → ℝ} {z c : MaskedState n V}
    (hc : c ∈ aoarChildren piRef z) : depth c = depth z + 1 := by
  rcases mem_aoarChildren_iff.mp hc with ⟨_, _, j, hj, a, rfl⟩
  exact depth_revealSite_of_notMem hj a

end Adjacency

section Parents

variable {n : ℕ} {V : Type*} [DecidableEq V]

/-- Single-site AOAR parents `P_AOAR(z) = {z^{-i} | i ∈ R(z)}`. -/
def aoarParents (z : MaskedState n V) : Finset (MaskedState n V) :=
  (revealedSet z).image (remaskSite z)

theorem aoarParents_def (z : MaskedState n V) :
    aoarParents z = (revealedSet z).image (remaskSite z) := by rfl

@[simp] theorem mem_aoarParents_iff {z p : MaskedState n V} :
    p ∈ aoarParents z ↔ ∃ i ∈ revealedSet z, remaskSite z i = p := by simp [aoarParents_def]

theorem depth_mem_aoarParents {z p : MaskedState n V} (hp : p ∈ aoarParents z) :
    depth p + 1 = depth z := by
  rcases mem_aoarParents_iff.mp hp with ⟨i, hi, rfl⟩
  exact depth_remaskSite_of_mem hi

@[simp] theorem card_aoarParents (z : MaskedState n V) : (aoarParents z).card = depth z := by
  rw [aoarParents_def,
    Finset.card_image_of_injOn (fun _ hi _ _ heq ↦ remaskSite_inj_of_mem hi heq), depth_def]

theorem existsUnique_remaskSite_of_mem_aoarParents {z p : MaskedState n V}
    (hp : p ∈ aoarParents z) :
    ∃! i : Fin n, i ∈ revealedSet z ∧ remaskSite z i = p := by
  rcases mem_aoarParents_iff.mp hp with ⟨i, hi, rfl⟩
  exact ⟨i, ⟨hi, rfl⟩, fun _ ⟨hi', heq⟩ ↦ remaskSite_inj_of_mem hi' heq⟩

theorem aoarParents_rootState : aoarParents (rootState n V) = ∅ := by simp [aoarParents_def]

theorem sum_aoarParents {M : Type*} [AddCommMonoid M] (z : MaskedState n V)
    (f : MaskedState n V → M) :
    ∑ p ∈ aoarParents z, f p = ∑ i ∈ revealedSet z, f (remaskSite z i) :=
  aoarParents_def z ▸ Finset.sum_image (fun _ hi _ _ heq ↦ remaskSite_inj_of_mem hi heq)

end Parents

section Neighborhoods

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Full single-site AOAR neighborhood `N_AOAR(z) = C_AOAR(z) ∪ P_AOAR(z)` for reachable `z`. -/
noncomputable def aoarNeighbors (piRef : LeafSeq n V → ℝ)
    (z : MaskedState n V) : Finset (MaskedState n V) :=
  if z ∈ reachableStates piRef then aoarChildren piRef z ∪ aoarParents z else ∅

theorem aoarNeighbors_def (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) :
    aoarNeighbors piRef z =
      if z ∈ reachableStates piRef then aoarChildren piRef z ∪ aoarParents z else ∅ := by rfl

theorem aoarChildren_disjoint_aoarParents (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) :
    Disjoint (aoarChildren piRef z) (aoarParents z) :=
  Finset.disjoint_left.mpr fun _ huc hup ↦ by
    have := depth_mem_aoarChildren huc; have := depth_mem_aoarParents hup; omega

theorem aoarNeighbors_eq_union {piRef : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) :
    aoarNeighbors piRef z = aoarChildren piRef z ∪ aoarParents z := by
  simp only [aoarNeighbors_def, hz, ↓reduceIte]

theorem aoarNeighbors_of_notMem {piRef : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : z ∉ reachableStates piRef) :
    aoarNeighbors piRef z = ∅ := by simp only [aoarNeighbors_def, hz, ↓reduceIte]

theorem mem_aoarNeighbors_iff {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {z u : MaskedState n V} :
    u ∈ aoarNeighbors piRef z ↔ aoarAdj piRef z u := by
  by_cases hz : z ∈ reachableStates piRef
  · rw [aoarNeighbors_eq_union hz, Finset.mem_union]
    constructor
    · rintro (hc | hp)
      · rcases mem_aoarChildren_iff.mp hc with ⟨_, hcr, j, hj, a, rfl⟩
        exact ⟨hz, hcr, Or.inl ⟨j, hj, a, rfl⟩⟩
      · rcases mem_aoarParents_iff.mp hp with ⟨i, hi, rfl⟩
        obtain ⟨a, _, ha⟩ := revealSite_remaskSite_of_mem hi
        exact ⟨hz, remaskSite_mem_reachableStates hpi hz i, Or.inr ⟨i, by simp, a, ha.symm⟩⟩
    · rintro ⟨_, hur, ⟨j, hj, a, rfl⟩ | ⟨j, hj, a, hzu⟩⟩
      · exact Or.inl (mem_aoarChildren_iff.mpr ⟨hz, hur, j, hj, a, rfl⟩)
      · exact Or.inr (mem_aoarParents_iff.mpr ⟨j, by rw [hzu, revealedSet_revealSite]; simp,
          by rw [hzu, remaskSite_revealSite_of_notMem hj a]⟩)
  · simp [aoarNeighbors_of_notMem hz, show ¬ aoarAdj piRef z u from fun h ↦ hz h.1]

theorem existsUnique_revealSite_of_mem_aoarChildren {piRef : LeafSeq n V → ℝ}
    {z c : MaskedState n V} (hc : c ∈ aoarChildren piRef z) :
    ∃! p : Fin n × V, p.1 ∉ revealedSet z ∧ c = revealSite z p.1 p.2 := by
  rcases mem_aoarChildren_iff.mp hc with ⟨_, _, j, hj, a, rfl⟩
  refine ⟨(j, a), ⟨hj, rfl⟩, fun ⟨j', a'⟩ ⟨_, heq⟩ ↦ ?_⟩
  obtain ⟨hjj, haa⟩ := revealSite_inj_of_notMem hj heq
  exact Prod.ext hjj.symm haa.symm

theorem aoarChildren_embedLeaf (piRef : LeafSeq n V → ℝ) (y : LeafSeq n V) :
    aoarChildren piRef (embedLeaf y) = ∅ := by ext c; simp

theorem sum_aoarChildren {M : Type*} [AddCommMonoid M] {piRef : LeafSeq n V → ℝ}
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) (f : MaskedState n V → M) :
    ∑ c ∈ aoarChildren piRef z, f c =
      ∑ j ∈ Finset.univ \ revealedSet z, ∑ a : V,
        if revealSite z j a ∈ reachableStates piRef then f (revealSite z j a) else 0 := by
  let S : Finset (Fin n × V) :=
    ((Finset.univ \ revealedSet z) ×ˢ (Finset.univ : Finset V)).filter fun p ↦
      revealSite z p.1 p.2 ∈ reachableStates piRef
  have hbij : ∑ c ∈ aoarChildren piRef z, f c = ∑ p ∈ S, f (revealSite z p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ revealSite z p.1 p.2)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp12, hcr⟩
        exact mem_aoarChildren_iff.mpr ⟨hz, hcr, p.1,
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp12).1).2, p.2, rfl⟩)
      (fun p₁ hp₁ _ _ heq ↦ by
        have hnj := (Finset.mem_sdiff.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hp₁).1).1).2
        obtain ⟨hj, ha⟩ := revealSite_inj_of_notMem hnj heq; exact Prod.ext hj ha)
      (fun c hc ↦ by
        rcases mem_aoarChildren_iff.mp hc with ⟨_, hcr, j, hj, a, rfl⟩
        exact ⟨(j, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, Finset.mem_univ a⟩, hcr⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_filter, Finset.sum_product]

theorem sum_aoarChildren_eq {piRef : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) {f : MaskedState n V → ℝ}
    (hzero : ∀ j ∉ revealedSet z, ∀ a : V,
      revealSite z j a ∉ reachableStates piRef → f (revealSite z j a) = 0) :
    ∑ c ∈ aoarChildren piRef z, f c =
      ∑ j ∈ Finset.univ \ revealedSet z, ∑ a : V, f (revealSite z j a) := by
  rw [sum_aoarChildren hz f]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hcr : revealSite z j a ∈ reachableStates piRef <;>
    simp [hcr, hzero j (Finset.mem_sdiff.mp hj).2 a]

end Neighborhoods

end AOARGraph

/-- Decidability of single-site AOAR adjacency `aoarAdj piRef`. -/
noncomputable scoped instance instDecidableRelAoarAdj {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (piRef : LeafSeq n V → ℝ) :
    DecidableRel (aoarAdj piRef) :=
  fun u v ↦ decidable_of_iff' _ (aoarAdj_def piRef u v)

/-! ### Private Bridge Lemmas for Conductance Kernels, Sums, and Leaf Conditioning -/

section AOARBridges

variable {n : ℕ} {V : Type*}

lemma aoar_isConductanceNetwork [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {c : MaskedState n V → MaskedState n V → ℝ≥0}
    {E : MaskedState n V → MaskedState n V → ℝ≥0}
    (hdef : ∀ u v, c u v =
      if aoarAdj piRef u v then if depth u < depth v then E u v else E v u else 0) :
    ProbabilityTheory.IsConductanceNetwork c := by
  rw [ProbabilityTheory.isConductanceNetwork_iff]
  intro u v
  by_cases hadj : aoarAdj piRef u v
  · have hadj' : aoarAdj piRef v u := aoarAdj_symm.mp hadj
    rw [hdef u v, hdef v u]; simp only [hadj, hadj', ↓reduceIte]
    rcases aoarAdj_depth_cases hadj with h | h
    · have h1 : depth u < depth v := by omega
      have h2 : ¬ depth v < depth u := by omega
      simp [h1, h2]
    · have h1 : ¬ depth u < depth v := by omega
      have h2 : depth v < depth u := by omega
      simp [h1, h2]
  · have hadj' : ¬ aoarAdj piRef v u := fun h ↦ hadj (aoarAdj_symm.mpr h)
    rw [hdef u v, hdef v u]; simp [hadj, hadj']

lemma aoar_moveKernel_eq_conductanceKernel [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    {w : MaskedState n V → MaskedState n V → ℝ} {C : MaskedState n V → ℝ}
    (hc0 : ∀ z u, ¬ aoarAdj piRef z u → c z u = 0)
    (hedge : ∀ z ∈ reachableStates piRef, ∀ u ∈ aoarNeighbors piRef z,
      (c z u : ℝ) = C z * w z u)
    (hCpos : ∀ z ∈ reachableStates piRef, 0 < C z)
    (hw0 : ∀ z, z ∉ reachableStates piRef → ∑ u ∈ aoarNeighbors piRef z, w z u = 0) :
    ProbabilityTheory.Kernel.ofFunOfCountable (fun z ↦
      if (∑ u ∈ aoarNeighbors piRef z, w z u) = 0 then Measure.dirac z
      else ∑ u ∈ aoarNeighbors piRef z,
        ENNReal.ofReal (w z u / (∑ v ∈ aoarNeighbors piRef z, w z v)) • Measure.dirac u) =
      ProbabilityTheory.conductanceKernel c := by
  ext z s hs
  rw [ProbabilityTheory.conductanceKernel_apply]
  change (if (∑ u ∈ aoarNeighbors piRef z, w z u) = 0 then Measure.dirac z
    else ∑ u ∈ aoarNeighbors piRef z,
      ENNReal.ofReal (w z u / (∑ v ∈ aoarNeighbors piRef z, w z v)) • Measure.dirac u) s = _
  have hvc_sum : ∀ z ∈ reachableStates piRef,
      ProbabilityTheory.vertexConductance c z = C z * ∑ u ∈ aoarNeighbors piRef z, w z u :=
    fun z hz ↦ by
      rw [ProbabilityTheory.vertexConductance_def,
        ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z)), Finset.mul_sum]
      · exact Finset.sum_congr rfl fun u hu ↦ hedge z hz u hu
      · intro u _ hu; simp [hc0 z u (fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h))]
  by_cases hW : (∑ u ∈ aoarNeighbors piRef z, w z u) = 0
  · have hvc : ProbabilityTheory.vertexConductance c z = 0 := by
      by_cases hz : z ∈ reachableStates piRef
      · rw [hvc_sum z hz, hW, mul_zero]
      · simp [ProbabilityTheory.vertexConductance_def, fun u ↦ hc0 z u (fun h ↦ hz h.1)]
    simp only [hW, hvc, ↓reduceIte]
  · have hz : z ∈ reachableStates piRef := by by_contra hnot; exact hW (hw0 z hnot)
    have hC := hCpos z hz
    have hdeg := hvc_sum z hz
    have hvc : ProbabilityTheory.vertexConductance c z ≠ 0 := by
      rw [hdeg]; exact mul_ne_zero hC.ne' hW
    simp only [hW, hvc, ↓reduceIte, sum_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z))]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hdeg, hedge z hz u hu, show C z * w z u / (C z * ∑ v ∈ aoarNeighbors piRef z, w z v) =
        w z u / ∑ v ∈ aoarNeighbors piRef z, w z v from by field_simp [hC.ne']]
    · intro u _ hu; simp [hc0 z u (fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h))]

lemma aoar_reversible_lazyKernel [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    {K L : ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V)}
    (hK : K = ProbabilityTheory.conductanceKernel c) (γ : ℝ)
    (hL : L = K.lazyKernel (γ / (1 + γ))) :
    L.IsReversible
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) := by
  rw [hL, hK]
  have hrev := ProbabilityTheory.isReversible_conductanceKernel hc
  have hrev_norm : (ProbabilityTheory.conductanceKernel c).IsReversible
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) := by
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at hrev ⊢
    intro u v; simp only [smul_apply, smul_eq_mul, mul_assoc, hrev u v]
  exact hrev_norm.lazyKernel _

lemma aoar_invariant_lazyKernel [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (hc : ProbabilityTheory.IsConductanceNetwork c)
    {K L : ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V)}
    (hK : K = ProbabilityTheory.conductanceKernel c) {γ : ℝ} (hγ : 0 ≤ γ)
    (hL : L = K.lazyKernel (γ / (1 + γ))) :
    L.Invariant
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) := by
  rw [hL, hK]
  exact (ProbabilityTheory.invariant_conductanceKernel_normalized hc).lazyKernel
    (div_nonneg hγ (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))

lemma aoar_stationary_real_singleton [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c) (z : MaskedState n V) :
    (((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
      ProbabilityTheory.conductanceMeasure c).real {z}) =
      ProbabilityTheory.vertexConductance c z / ProbabilityTheory.totalConductance c := by
  rw [Measure.real_def, smul_apply, smul_eq_mul, ProbabilityTheory.conductanceMeasure_singleton,
    ← ENNReal.ofReal_inv_of_pos htot, ← ENNReal.ofReal_mul (inv_nonneg.mpr htot.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr htot.le)
      (ProbabilityTheory.vertexConductance_nonneg _ z)), inv_mul_eq_div]

lemma aoar_leaf_cond_eq_tiltedTarget [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hZ : 0 < normConst piRef tau)
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c) {κ : ℝ} (hκ : κ ≠ 0)
    (hleaf : ∀ y : LeafSeq n V,
      ProbabilityTheory.vertexConductance c (embedLeaf y) = κ * (piRef y * tau y))
    (y : LeafSeq n V) :
    let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
      ProbabilityTheory.conductanceMeasure c
    μ.real {embedLeaf y} / (∑ y' : LeafSeq n V, μ.real {embedLeaf y'}) =
      tiltedTarget piRef tau y := by
  intro μ
  have hpt : ∀ y' : LeafSeq n V,
      μ.real {embedLeaf y'} = κ * (piRef y' * tau y') / ProbabilityTheory.totalConductance c :=
    fun y' ↦ by rw [aoar_stationary_real_singleton htot (embedLeaf y'), hleaf y']
  simp_rw [hpt, ← Finset.sum_div, ← Finset.mul_sum, ← normConst_def]
  rw [tiltedTarget_eq_div hZ.ne']
  field_simp [htot.ne', hZ.ne', hκ]

lemma aoar_totalConductance_pos_of_leaf [Fintype V]
    {piRef tau : LeafSeq n V → ℝ} (hn : 0 < n) (hZ : 0 < normConst piRef tau)
    {c : MaskedState n V → MaskedState n V → ℝ≥0} {κ : ℝ} (hκ : 0 < κ)
    (hleaf : ∀ y : LeafSeq n V,
      ProbabilityTheory.vertexConductance c (embedLeaf y) = (n : ℝ) * κ * (piRef y * tau y)) :
    0 < ProbabilityTheory.totalConductance c := by
  obtain ⟨y, _, hypos⟩ : ∃ y ∈ (Finset.univ : Finset (LeafSeq n V)), 0 < piRef y * tau y := by
    by_contra hnone; push Not at hnone
    have : normConst piRef tau ≤ 0 := normConst_def piRef tau ▸ Finset.sum_nonpos hnone
    linarith
  exact lt_of_lt_of_le (by rw [hleaf y]; exact mul_pos (mul_pos (Nat.cast_pos.mpr hn) hκ) hypos)
    (ProbabilityTheory.vertexConductance_le_totalConductance c _)

lemma aoar_weightedDegree_embedLeaf [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (tau : LeafSeq n V → ℝ)
    (c : MaskedState n V → MaskedState n V → ℝ≥0) (κ : ℝ)
    (hc0 : ∀ z u, ¬ aoarAdj piRef z u → c z u = 0)
    (hc_leaf : ∀ y : LeafSeq n V, embedLeaf y ∈ reachableStates piRef →
      ∀ p ∈ aoarParents (embedLeaf y), (c (embedLeaf y) p : ℝ) = κ * (piRef y * tau y))
    (htau_pi0 : ∀ y : LeafSeq n V, piRef y = 0 → κ * (piRef y * tau y) = 0)
    (y : LeafSeq n V) :
    ProbabilityTheory.vertexConductance c (embedLeaf y) = (n : ℝ) * (κ * (piRef y * tau y)) := by
  by_cases hy : embedLeaf y ∈ reachableStates piRef
  · rw [ProbabilityTheory.vertexConductance_def,
      ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef (embedLeaf y))),
      aoarNeighbors_eq_union hy, aoarChildren_embedLeaf, Finset.empty_union,
      Finset.sum_congr rfl (hc_leaf y hy), Finset.sum_const, card_aoarParents, depth_embedLeaf,
      nsmul_eq_mul]
    intro u _ hu; simp [hc0 (embedLeaf y) u (fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h))]
  · have hpiy : piRef y = 0 := by
      have hle : refMass piRef (embedLeaf y) ≤ 0 :=
        not_lt.mp fun hlt ↦ hy (mem_reachableStates_iff.mpr hlt)
      rw [refMass_embedLeaf] at hle; exact le_antisymm hle (hpi y)
    simp [ProbabilityTheory.vertexConductance_def,
      fun u ↦ hc0 (embedLeaf y) u (fun h ↦ hy h.1), htau_pi0 y hpiy]

lemma aoar_real_singleton_of_moveKernel [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} {w : MaskedState n V → MaskedState n V → ℝ}
    {z u : MaskedState n V}
    (hW : 0 < ∑ v ∈ aoarNeighbors piRef z, w z v) (hwu : 0 ≤ w z u)
    (hu : u ∈ aoarNeighbors piRef z) :
    let K := ProbabilityTheory.Kernel.ofFunOfCountable fun z' ↦
      if (∑ v ∈ aoarNeighbors piRef z', w z' v) = 0 then Measure.dirac z'
      else ∑ v ∈ aoarNeighbors piRef z',
        ENNReal.ofReal (w z' v / (∑ t ∈ aoarNeighbors piRef z', w z' t)) • Measure.dirac v
    (K z).real {u} = w z u / ∑ v ∈ aoarNeighbors piRef z, w z v := by
  intro K
  change ((if (∑ v ∈ aoarNeighbors piRef z, w z v) = 0 then Measure.dirac z
    else ∑ v ∈ aoarNeighbors piRef z,
      ENNReal.ofReal (w z v / (∑ t ∈ aoarNeighbors piRef z, w z t)) •
        Measure.dirac v) {u}).toReal = _
  simp only [hW.ne', ↓reduceIte, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton u)]
  have hterm : ∀ v ∈ aoarNeighbors piRef z,
      ENNReal.ofReal (w z v / ∑ t ∈ aoarNeighbors piRef z, w z t) *
        ({u} : Set (MaskedState n V)).indicator 1 v =
      if v = u then ENNReal.ofReal (w z u / ∑ t ∈ aoarNeighbors piRef z, w z t) else 0 :=
    fun v _ ↦ by by_cases hvu : v = u <;> simp [hvu]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
    ENNReal.toReal_ofReal (div_nonneg hwu hW.le)]

lemma aoar_dir_probs_of_moveKernel [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} {w : MaskedState n V → MaskedState n V → ℝ}
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hw_nn : ∀ u ∈ aoarNeighbors piRef z, 0 ≤ w z u)
    (hW : 0 < (∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) :
    let K := ProbabilityTheory.Kernel.ofFunOfCountable fun z' ↦
      if (∑ v ∈ aoarNeighbors piRef z', w z' v) = 0 then Measure.dirac z'
      else ∑ v ∈ aoarNeighbors piRef z',
        ENNReal.ofReal (w z' v / (∑ t ∈ aoarNeighbors piRef z', w z' t)) • Measure.dirac v
    (∑ c ∈ aoarChildren piRef z, (K z).real {c}) =
      (∑ c ∈ aoarChildren piRef z, w z c) /
        ((∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) ∧
    (∑ p ∈ aoarParents z, (K z).real {p}) =
      (∑ p ∈ aoarParents z, w z p) /
        ((∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) := by
  intro K
  have hsum : ∑ v ∈ aoarNeighbors piRef z, w z v =
      (∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p := by
    rw [aoarNeighbors_eq_union hz, Finset.sum_union (aoarChildren_disjoint_aoarParents piRef z)]
  have hW' : 0 < ∑ v ∈ aoarNeighbors piRef z, w z v := hsum.symm ▸ hW
  have hpt : ∀ u ∈ aoarNeighbors piRef z, (K z).real {u} =
      w z u / ((∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) :=
    fun u hu ↦ (aoar_real_singleton_of_moveKernel hW' (hw_nn u hu) hu).trans (by rw [hsum])
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun c hc ↦ hpt c (by
      rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_left _ hc)), ← Finset.sum_div]
  · rw [Finset.sum_congr rfl (fun p hp ↦ hpt p (by
      rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_right _ hp)), ← Finset.sum_div]

lemma aoar_sum_embedLeaf_eq_sum_depth_n [Fintype V]
    (f : MaskedState n V → ℝ) :
    ∑ y : LeafSeq n V, f (embedLeaf y) =
      ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = n), f z := by
  classical
  refine Finset.sum_bij (fun y _ ↦ embedLeaf y)
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, depth_embedLeaf y⟩)
    (fun _ _ _ _ heq ↦ embedLeaf_injective heq)
    (fun z hz ↦ by
      rw [Finset.mem_filter, depth_eq_iff_isLeaf] at hz
      obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hz.2
      exact ⟨y, Finset.mem_univ y, rfl⟩)
    (fun _ _ ↦ rfl)

lemma aoar_sum_children_tiltedMass [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) :
    ∑ c ∈ aoarChildren piRef z, tiltedMass piRef tau c =
      ((n - depth z : ℕ) : ℝ) * tiltedMass piRef tau z := by
  rw [sum_aoarChildren_eq hz (fun j _ a hnot ↦ by
    have hM0 : refMass piRef (revealSite z j a) = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_reachableStates_iff.mpr hlt))
        (refMass_nonneg hpi _)
    rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul])]
  rw [Finset.sum_congr rfl fun j hj ↦
    aoar_partition_tiltedMass piRef tau (Finset.mem_sdiff.mp hj).2]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, ← depth_def]

lemma aoar_sum_children_idealValue [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) :
    ∑ c ∈ aoarChildren piRef z,
        (refMass piRef c / refMass piRef z) * idealValue piRef tau c =
      ((n - depth z : ℕ) : ℝ) * idealValue piRef tau z := by
  simp_rw [div_mul_eq_mul_div, refMass_mul_idealValue hpi htau, ← Finset.sum_div,
    aoar_sum_children_tiltedMass hpi htau hz, mul_div_assoc,
    ← idealValue_eq_div (mem_reachableStates_iff.mp hz).ne']

end AOARBridges

/-- Double-counting identity for tilted completion masses across depth `k` states:
`∑_{k(z)=k} U*(x, z) = C(n, k) * Z(x)`. -/
theorem sum_depth_eq_tiltedMass {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef tau : LeafSeq n V → ℝ) (k : ℕ) :
    ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = k),
        tiltedMass piRef tau z =
      (Nat.choose n k : ℝ) * normConst piRef tau := by
  let F : Finset (MaskedState n V) := Finset.univ.filter fun z ↦ depth z = k
  have hstep : ∑ z ∈ F, tiltedMass piRef tau z =
      ∑ z ∈ F, ∑ y : LeafSeq n V,
        if y ∈ compatCompletions z then piRef y * tau y else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [tiltedMass_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ y : LeafSeq n V,
      (∑ z ∈ F, if y ∈ compatCompletions z then piRef y * tau y else 0) =
        (Nat.choose n k : ℝ) * (piRef y * tau y) := fun y ↦ by
    rw [← Finset.sum_filter, show F.filter (fun z ↦ y ∈ compatCompletions z) =
        Finset.univ.filter (fun z : MaskedState n V ↦ depth z = k ∧ y ∈ compatCompletions z)
      from by ext z; simp [F], Finset.sum_const, nsmul_eq_mul,
      card_depth_eq_and_mem_compatCompletions]
  simp_rw [hinner, ← Finset.mul_sum, ← normConst_def]

/-- Total tilted completion mass across all masked states:
`∑_{z ∈ Z} U*(x, z) = 2^n * Z(x)`. -/
theorem sum_tiltedMass_univ {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef tau : LeafSeq n V → ℝ) :
    ∑ z : MaskedState n V, tiltedMass piRef tau z = (2 : ℝ) ^ n * normConst piRef tau := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (depth_le z)))]
  simp_rw [sum_depth_eq_tiltedMass, ← Finset.sum_mul]
  rw [show (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n from by
    exact_mod_cast Nat.sum_range_choose n]

end Papers.arxiv_2606_28301
