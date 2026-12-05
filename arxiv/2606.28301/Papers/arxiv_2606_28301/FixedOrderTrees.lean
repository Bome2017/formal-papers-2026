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

public import Papers.arxiv_2606_28301.GeometricAOAR
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.MarkovChain.Conductance
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Order VGB Prefix Trees, Conductance, and Sum-of-Trees Decomposition

Formalization of uniform multiplicative verifier accuracy (`ass:aoar_kappa_accuracy`),
fixed-order prefix trees `Z_ω`, fixed-order edge weights `f_ω`, leaf mass and bottleneck
conductance bounds (`lem:fixed_order_conductance`, including the root-avoiding cut conductance
bound), the sum-of-trees decomposition of canonical balanced AOAR-VGB
(`prop:canonical_as_sum_of_trees`), and positive target-support closure
(`lem:bg_positive_support_closure`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- `\label{ass:aoar_kappa_accuracy}`: `isKappaAccurate`.
- `\label{lem:fixed_order_conductance}`: `fixedOrder_conductanceRatio_ge_of_root_notMem`,
  `fixedOrderStationary_leaf_mass_ge`, `fixedOrder_bottleneckRatio_ge`,
  `fixed_order_conductance`.
- `\label{prop:canonical_as_sum_of_trees}`: `canonical_as_sum_of_trees`.
- `\label{lem:bg_positive_support_closure}`: `bg_positive_support_closure`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 1. Uniform Multiplicative Verifier Accuracy -/

section KappaAccuracy

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform `κ`-multiplicative verifier accuracy (`ass:aoar_kappa_accuracy`): `κ ≥ 1`,
`κ⁻¹ V*(x, z) ≤ V̂(x, z) ≤ κ V*(x, z)` on reachable non-leaf states, and terminal anchoring
`V̂(x, y) = τ(x, y)` at all leaves `y ∈ V^n`. -/
def isKappaAccurate (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (kappa : ℝ) : Prop :=
  1 ≤ kappa ∧
    (∀ z ∈ reachableStates piRef, ¬ isLeaf z →
      kappa⁻¹ * idealValue piRef tau z ≤ vHat z ∧ vHat z ≤ kappa * idealValue piRef tau z) ∧
    isTerminalAnchored vHat tau

theorem isKappaAccurate_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (kappa : ℝ) :
    isKappaAccurate piRef tau vHat kappa ↔
      1 ≤ kappa ∧
        (∀ z ∈ reachableStates piRef, ¬ isLeaf z →
          kappa⁻¹ * idealValue piRef tau z ≤ vHat z ∧ vHat z ≤ kappa * idealValue piRef tau z) ∧
        isTerminalAnchored vHat tau := by rfl

theorem isKappaAccurate_nonneg {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa) :
    ∀ z ∈ reachableStates piRef, 0 ≤ vHat z := by
  intro z hz
  by_cases hleaf : isLeaf z
  · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
    rw [(isTerminalAnchored_def _ _).mp hacc.2.2 y]
    exact htau y
  · have hinv : 0 ≤ kappa⁻¹ := inv_nonneg.mpr (by linarith [hacc.1])
    exact le_trans (mul_nonneg hinv (idealValue_nonneg hpi htau z)) (hacc.2.1 z hz hleaf).1

theorem isKappaAccurate_pluggedTiltedMass_embedLeaf (piRef : LeafSeq n V → ℝ)
    {tau : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (y : LeafSeq n V) :
    pluggedTiltedMass piRef vHat (embedLeaf y) = tiltedMass piRef tau (embedLeaf y) := by
  rw [pluggedTiltedMass_embedLeaf piRef hacc.2.2 y, tiltedMass_embedLeaf]

theorem isKappaAccurate_pluggedTiltedMass {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (z : MaskedState n V) :
    kappa⁻¹ * tiltedMass piRef tau z ≤ pluggedTiltedMass piRef vHat z ∧
      pluggedTiltedMass piRef vHat z ≤ kappa * tiltedMass piRef tau z := by
  by_cases hz : z ∈ reachableStates piRef
  · by_cases hleaf : isLeaf z
    · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
      rw [isKappaAccurate_pluggedTiltedMass_embedLeaf piRef hacc y]
      have hU := tiltedMass_nonneg hpi htau (embedLeaf y)
      have hk1 : kappa⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hacc.1
      exact ⟨by nlinarith, by nlinarith [hacc.1]⟩
    · have hM := refMass_nonneg hpi z
      have hbd := hacc.2.1 z hz hleaf
      have hU := refMass_mul_idealValue hpi htau z
      rw [pluggedTiltedMass_def]
      refine ⟨?_, ?_⟩
      · calc kappa⁻¹ * tiltedMass piRef tau z
            = refMass piRef z * (kappa⁻¹ * idealValue piRef tau z) := by rw [← hU]; ring
          _ ≤ refMass piRef z * vHat z := mul_le_mul_of_nonneg_left hbd.1 hM
      · calc refMass piRef z * vHat z
            ≤ refMass piRef z * (kappa * idealValue piRef tau z) :=
              mul_le_mul_of_nonneg_left hbd.2 hM
          _ = kappa * tiltedMass piRef tau z := by rw [← hU]; ring
  · have hM0 : refMass piRef z = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hz (mem_reachableStates_iff.mpr h)) (refMass_nonneg hpi z)
    have hM0' : ∑ y ∈ compatCompletions z, piRef y = 0 := by rwa [← refMass_def]
    have hzero : ∀ y ∈ compatCompletions z, piRef y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hpi y).mp hM0'
    have hU0 : tiltedMass piRef tau z = 0 := by
      rw [tiltedMass_def]; exact Finset.sum_eq_zero fun y hy ↦ by simp [hzero y hy]
    have hP0 : pluggedTiltedMass piRef vHat z = 0 := by
      rw [pluggedTiltedMass_def, hM0, zero_mul]
    rw [hU0, hP0, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩

end KappaAccuracy

/-! ### 2. Fixed-Order Prefix Trees and Edge Weights -/

section FixedOrderPrefix

/-- Prefix coordinate set `{ω₁, ..., ω_k}` induced by a permutation `ω : Equiv.Perm (Fin n)`. -/
def prefixFinset {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.1 < k).image ω

theorem prefixFinset_def {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    prefixFinset ω k = (Finset.univ.filter fun i : Fin n ↦ i.1 < k).image ω := by rfl

@[simp] theorem mem_prefixFinset_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :
    j ∈ prefixFinset ω k ↔ (ω.symm j).1 < k := by
  rw [prefixFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using (Finset.mem_filter.mp hi).2
  · intro hlt
    exact ⟨ω.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ω.apply_symm_apply j⟩

@[simp] theorem prefixFinset_zero {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    prefixFinset ω 0 = ∅ := by
  ext j; simp

theorem prefixFinset_eq_univ {n : ℕ} (ω : Equiv.Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    prefixFinset ω k = Finset.univ := by
  ext j; simp only [mem_prefixFinset_iff, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le (ω.symm j).2 hk

@[simp] theorem card_prefixFinset {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    (prefixFinset ω k).card = min k n := by
  rw [prefixFinset_def, Finset.card_image_of_injective _ ω.injective]
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.2))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    have hm' := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hm' (min_le_right k n)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hm' (min_le_left k n)⟩, rfl⟩
  rw [hbij, Finset.card_range]

theorem prefixFinset_succ {n : ℕ} (ω : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    prefixFinset ω (k + 1) = insert (ω ⟨k, hk⟩) (prefixFinset ω k) := by
  ext j; simp only [mem_prefixFinset_iff, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr h
    · left; exact (ω.eq_symm_apply.mp (Fin.ext h).symm).symm
  · rintro (rfl | hlt)
    · simp
    · omega

theorem apply_notMem_prefixFinset {n : ℕ} (ω : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    ω ⟨k, hk⟩ ∉ prefixFinset ω k := by simp

/-- Fixed-order tree state predicate `z ∈ Z_ω`: `z` is reachable and its revealed coordinate set
is the prefix `{ω₁, ..., ω_{k(z)}}`. -/
def inFixedOrderTree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) : Prop :=
  z ∈ reachableStates piRef ∧ revealedSet z = prefixFinset ω (depth z)

theorem inFixedOrderTree_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) :
    inFixedOrderTree piRef ω z ↔
      z ∈ reachableStates piRef ∧ revealedSet z = prefixFinset ω (depth z) := by rfl

/-- Classical decidability of fixed-order prefix tree membership `inFixedOrderTree`. -/
noncomputable scoped instance instDecidablePredInFixedOrderTree {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (piRef : LeafSeq n V → ℝ) (ω : Equiv.Perm (Fin n)) :
    DecidablePred (inFixedOrderTree piRef ω) :=
  fun z ↦ decidable_of_iff' _ (inFixedOrderTree_def piRef ω z)

theorem rootState_mem_reachableStates_of_normConst {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (hZ : 0 < normConst piRef tau) :
    rootState n V ∈ reachableStates piRef := by
  rw [mem_reachableStates_iff, refMass_rootState]
  by_contra hle
  have hle0 : ∑ y : LeafSeq n V, piRef y ≤ 0 := not_lt.mp hle
  have h0 : ∀ y : LeafSeq n V, piRef y = 0 := fun y ↦
    le_antisymm ((Finset.single_le_sum (fun y' _ ↦ hpi y') (Finset.mem_univ y)).trans hle0) (hpi y)
  have hZ0 : normConst piRef tau = 0 := by
    rw [normConst_def]; exact Finset.sum_eq_zero fun y _ ↦ by simp [h0 y]
  linarith

theorem rootState_mem_inFixedOrderTree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} (hroot : rootState n V ∈ reachableStates piRef)
    (ω : Equiv.Perm (Fin n)) :
    inFixedOrderTree piRef ω (rootState n V) := by
  rw [inFixedOrderTree_def]; exact ⟨hroot, by simp⟩

theorem embedLeaf_mem_inFixedOrderTree_iff {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (ω : Equiv.Perm (Fin n)) (y : LeafSeq n V) :
    inFixedOrderTree piRef ω (embedLeaf y) ↔ embedLeaf y ∈ reachableStates piRef := by
  rw [inFixedOrderTree_def, revealedSet_embedLeaf, depth_embedLeaf, prefixFinset_eq_univ ω le_rfl]
  simp

theorem revealSite_mem_inFixedOrderTree_iff {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {ω : Equiv.Perm (Fin n)} {z : MaskedState n V}
    (hz : inFixedOrderTree piRef ω z) {j : Fin n} (hj : j ∉ revealedSet z)
    (hk : depth z < n) (a : V) :
    inFixedOrderTree piRef ω (revealSite z j a) ↔
      revealSite z j a ∈ reachableStates piRef ∧ j = ω ⟨depth z, hk⟩ := by
  simp only [inFixedOrderTree_def] at hz ⊢
  rw [revealedSet_revealSite, depth_revealSite_of_notMem hj a, prefixFinset_succ ω hk, hz.2]
  constructor
  · rintro ⟨hreach, heq⟩
    refine ⟨hreach, ?_⟩
    have hmem : j ∈ insert (ω ⟨depth z, hk⟩) (prefixFinset ω (depth z)) := by
      rw [← heq]; exact Finset.mem_insert_self j _
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · rfl
    · exact absurd (hz.2 ▸ hmem') hj
  · rintro ⟨hreach, rfl⟩; exact ⟨hreach, rfl⟩

theorem revealSite_mem_inFixedOrderTree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {ω : Equiv.Perm (Fin n)} {z : MaskedState n V}
    (hz : inFixedOrderTree piRef ω z) (hk : depth z < n) (a : V)
    (hreach : revealSite z (ω ⟨depth z, hk⟩) a ∈ reachableStates piRef) :
    inFixedOrderTree piRef ω (revealSite z (ω ⟨depth z, hk⟩) a) := by
  have hj : ω ⟨depth z, hk⟩ ∉ revealedSet z := by
    rw [((inFixedOrderTree_def _ _ _).mp hz).2]
    exact apply_notMem_prefixFinset ω hk
  exact (revealSite_mem_inFixedOrderTree_iff hz hj hk a).mpr ⟨hreach, rfl⟩

/-- Symmetric edge weight `f_ω(u, v)` on the fixed-order prefix tree `Z_ω`. -/
noncomputable def fixedOrderEdgeWeight {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) (u v : MaskedState n V) : ℝ≥0 :=
  if inFixedOrderTree piRef ω u ∧ inFixedOrderTree piRef ω v ∧ aoarAdj piRef u v then
    if depth u < depth v then Real.toNNReal (pluggedTiltedMass piRef vHat v)
    else Real.toNNReal (pluggedTiltedMass piRef vHat u)
  else 0

theorem fixedOrderEdgeWeight_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) (u v : MaskedState n V) :
    fixedOrderEdgeWeight piRef vHat ω u v =
      if inFixedOrderTree piRef ω u ∧ inFixedOrderTree piRef ω v ∧ aoarAdj piRef u v then
        if depth u < depth v then Real.toNNReal (pluggedTiltedMass piRef vHat v)
        else Real.toNNReal (pluggedTiltedMass piRef vHat u)
      else 0 := by rfl

theorem isConductanceNetwork_fixedOrderEdgeWeight {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (ω : Equiv.Perm (Fin n)) :
    ProbabilityTheory.IsConductanceNetwork (fixedOrderEdgeWeight piRef vHat ω) := by
  rw [ProbabilityTheory.isConductanceNetwork_iff]
  intro u v
  rw [fixedOrderEdgeWeight_def, fixedOrderEdgeWeight_def]
  by_cases h : inFixedOrderTree piRef ω u ∧ inFixedOrderTree piRef ω v ∧ aoarAdj piRef u v
  · have h' : inFixedOrderTree piRef ω v ∧ inFixedOrderTree piRef ω u ∧ aoarAdj piRef v u :=
      ⟨h.2.1, h.1, aoarAdj_symm.mp h.2.2⟩
    simp only [h, h']
    rcases aoarAdj_depth_cases h.2.2 with hd | hd
    · simp [show depth u < depth v by omega, show ¬ depth v < depth u by omega]
    · simp [show ¬ depth u < depth v by omega, show depth v < depth u by omega]
  · have h' : ¬ (inFixedOrderTree piRef ω v ∧ inFixedOrderTree piRef ω u ∧
        aoarAdj piRef v u) := fun hv ↦ h ⟨hv.2.1, hv.1, aoarAdj_symm.mp hv.2.2⟩
    simp [h, h']

/-- Weighted vertex degree `D_ω(z)` in the fixed-order prefix tree `Z_ω`. -/
noncomputable def fixedOrderWeightedDegree {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) : ℝ :=
  ProbabilityTheory.vertexConductance (fixedOrderEdgeWeight piRef vHat ω) z

theorem fixedOrderWeightedDegree_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) :
    fixedOrderWeightedDegree piRef vHat ω z =
      ProbabilityTheory.vertexConductance (fixedOrderEdgeWeight piRef vHat ω) z := by rfl

/-- Normalized stationary measure `μ_ω` on the fixed-order prefix tree `Z_ω`. -/
noncomputable def fixedOrderStationary {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) : Measure (MaskedState n V) :=
  (ENNReal.ofReal
      (ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω)))⁻¹ •
    ProbabilityTheory.conductanceMeasure (fixedOrderEdgeWeight piRef vHat ω)

theorem fixedOrderStationary_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (ω : Equiv.Perm (Fin n)) :
    fixedOrderStationary piRef vHat ω =
      (ENNReal.ofReal
          (ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (fixedOrderEdgeWeight piRef vHat ω) := by rfl

end FixedOrderPrefix

/-! ### 3. Fixed-Order Tree Conductance (`lem:fixed_order_conductance`) -/

section FixedOrderConductance

section PrefixRestrict

variable {n : ℕ} {V : Type*}

/-- Restriction of a leaf sequence `y` to the first `k` coordinates under `ω`. -/
def restrictToPrefix (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) (k : ℕ) : MaskedState n V :=
  fun i ↦ if i ∈ prefixFinset ω k then some (y i) else none

theorem restrictToPrefix_def (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    restrictToPrefix y ω k = fun i ↦ if i ∈ prefixFinset ω k then some (y i) else none := by rfl

@[simp] theorem restrictToPrefix_apply (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) (k : ℕ)
    (i : Fin n) :
    restrictToPrefix y ω k i = if i ∈ prefixFinset ω k then some (y i) else none := by rfl

private lemma revealedSet_restrictToPrefix (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    revealedSet (restrictToPrefix y ω k) = prefixFinset ω k := by
  ext i
  rw [mem_revealedSet_iff, restrictToPrefix_def]
  by_cases hi : i ∈ prefixFinset ω k
  · simp only [hi, ↓reduceIte, Option.isSome_some]
  · simp only [hi, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

private lemma depth_restrictToPrefix (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k ≤ n) : depth (restrictToPrefix y ω k) = k := by
  rw [depth_def, revealedSet_restrictToPrefix, card_prefixFinset, Nat.min_eq_left hk]

private lemma mem_compatCompletions_restrictToPrefix [Fintype V] [DecidableEq V]
    (y : LeafSeq n V) (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    y ∈ compatCompletions (restrictToPrefix y ω k) := by
  rw [mem_compatCompletions_iff_revealedSet, revealedSet_restrictToPrefix]
  intro i hi; simp [hi]

private lemma eq_restrictToPrefix_of_mem [Fintype V] [DecidableEq V]
    {z : MaskedState n V} {ω : Equiv.Perm (Fin n)} {k : ℕ}
    (hR : revealedSet z = prefixFinset ω k) {y : LeafSeq n V} (hy : y ∈ compatCompletions z) :
    z = restrictToPrefix y ω k := by
  ext i
  by_cases hi : i ∈ prefixFinset ω k
  · have hi' : i ∈ revealedSet z := hR ▸ hi
    rw [mem_compatCompletions_iff_revealedSet.mp hy i hi', restrictToPrefix_def]
    simp [hi]
  · have hi' : i ∉ revealedSet z := hR ▸ hi
    rw [notMem_revealedSet_iff.mp hi', restrictToPrefix_def]
    simp [hi]

private def isPrefixExt (v u : MaskedState n V) : Prop :=
  ∀ i ∈ revealedSet v, u i = v i

private lemma isPrefixExt_refl (v : MaskedState n V) : isPrefixExt v v := fun _ _ ↦ rfl

private lemma isPrefixExt_trans {w v u : MaskedState n V} (hwv : isPrefixExt w v)
    (hvu : isPrefixExt v u) : isPrefixExt w u := fun i hiw ↦ by
  have hiv : i ∈ revealedSet v := by
    rw [mem_revealedSet_iff, hwv i hiw]; exact mem_revealedSet_iff.mp hiw
  exact (hvu i hiv).trans (hwv i hiw)

private lemma isPrefixExt_rootState (u : MaskedState n V) : isPrefixExt (rootState n V) u := by
  intro i hi; simp at hi

private lemma isPrefixExt_remaskSite (z : MaskedState n V) (i : Fin n) :
    isPrefixExt (remaskSite z i) z := fun l hl ↦ by
  rw [revealedSet_remaskSite, Finset.mem_erase] at hl
  exact (remaskSite_apply_of_ne z hl.1).symm

private lemma depth_le_of_isPrefixExt {v u : MaskedState n V} (h : isPrefixExt v u) :
    depth v ≤ depth u := by
  rw [depth_def, depth_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [mem_revealedSet_iff, h i hi]; exact mem_revealedSet_iff.mp hi

end PrefixRestrict

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private scoped instance instDecidableRelIsPrefixExt :
    DecidableRel (isPrefixExt (n := n) (V := V)) :=
  fun v u ↦ decidable_of_iff' (∀ i ∈ revealedSet v, u i = v i) Iff.rfl

private lemma sum_descendants_depth_tiltedMass {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (ω : Equiv.Perm (Fin n)) {v : MaskedState n V}
    (hvR : revealedSet v = prefixFinset ω (depth v)) {k : ℕ} (hvk : depth v ≤ k) (hkn : k ≤ n) :
    ∑ u ∈ Finset.univ.filter
        (fun u : MaskedState n V ↦ inFixedOrderTree piRef ω u ∧ depth u = k ∧ isPrefixExt v u),
        tiltedMass piRef tau u =
      tiltedMass piRef tau v := by
  let F := Finset.univ.filter
    (fun u : MaskedState n V ↦ inFixedOrderTree piRef ω u ∧ depth u = k ∧ isPrefixExt v u)
  have hstep : ∑ u ∈ F, tiltedMass piRef tau u =
      ∑ u ∈ F, ∑ y : LeafSeq n V,
        if y ∈ compatCompletions u then piRef y * tau y else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [tiltedMass_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ y : LeafSeq n V,
      (∑ u ∈ F, if y ∈ compatCompletions u then piRef y * tau y else 0) =
        if y ∈ compatCompletions v then piRef y * tau y else 0 := fun y ↦ by
    by_cases hyv : y ∈ compatCompletions v
    · simp only [hyv, ↓reduceIte]
      by_cases hpi0 : piRef y = 0
      · simp [hpi0]
      · have hpi_pos : 0 < piRef y := lt_of_le_of_ne (hpi y) (Ne.symm hpi0)
        let u₀ := restrictToPrefix y ω k
        have hu₀_reach : u₀ ∈ reachableStates piRef := by
          rw [mem_reachableStates_iff, refMass_def]
          exact lt_of_lt_of_le hpi_pos
            (Finset.single_le_sum (fun y' _ ↦ hpi y')
              (mem_compatCompletions_restrictToPrefix y ω k))
        have hu₀_F : u₀ ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, depth_restrictToPrefix y ω hkn, ?_⟩
          · rw [inFixedOrderTree_def, revealedSet_restrictToPrefix, depth_restrictToPrefix y ω hkn]
            exact ⟨hu₀_reach, rfl⟩
          · intro i hi_v
            have hi_k : i ∈ prefixFinset ω k := by
              rw [hvR, mem_prefixFinset_iff] at hi_v
              rw [mem_prefixFinset_iff]; exact lt_of_lt_of_le hi_v hvk
            dsimp only [u₀]
            rw [mem_compatCompletions_iff_revealedSet.mp hyv i hi_v, restrictToPrefix_def]
            simp [hi_k]
        have hu₀_mem : y ∈ compatCompletions u₀ := mem_compatCompletions_restrictToPrefix y ω k
        rw [Finset.sum_eq_single u₀]
        · simp only [hu₀_mem, ↓reduceIte]
        · intro u hu hne
          have hu_tree := (Finset.mem_filter.mp hu).2.1
          have hu_d := (Finset.mem_filter.mp hu).2.2.1
          have huR : revealedSet u = prefixFinset ω k := by
            rw [← hu_d]; exact ((inFixedOrderTree_def _ _ _).mp hu_tree).2
          by_cases hyu : y ∈ compatCompletions u
          · exact absurd (eq_restrictToPrefix_of_mem huR hyu) hne
          · simp [hyu]
        · intro hnot; exact absurd hu₀_F hnot
    · simp only [hyv, ↓reduceIte]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hvu := (Finset.mem_filter.mp hu).2.2.2
      have hsub : compatCompletions u ⊆ compatCompletions v :=
        compatCompletions_subset_of_le fun i a ha ↦ by
          have hi : i ∈ revealedSet v := mem_revealedSet_iff.mpr (by simp [ha])
          rwa [hvu i hi]
      have hnot : y ∉ compatCompletions u := fun h ↦ hyv (hsub h)
      simp [hnot]
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, tiltedMass_def]

/-- Level sum identity on a fixed-order tree: for any `k ≤ n`,
`∑_{z ∈ Z_ω, depth z = k} U*(x, z) = Z(x)`. -/
theorem sum_fixedOrderTree_depth_tiltedMass {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (ω : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦
        inFixedOrderTree piRef ω z ∧ depth z = k),
        tiltedMass piRef tau z =
      normConst piRef tau := by
  have h := sum_descendants_depth_tiltedMass (piRef := piRef) (tau := tau) hpi ω
    (v := rootState n V) (by simp) (by simp) hk
  rw [tiltedMass_rootState] at h
  rw [← h]
  refine Finset.sum_congr (by ext z; simp [isPrefixExt_rootState]) fun _ _ ↦ rfl

private noncomputable def treeParent (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) :
    MaskedState n V :=
  if h : 0 < depth z then
    remaskSite z (ω ⟨depth z - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one) (depth_le z)⟩)
  else z

private lemma treeParent_mem_inFixedOrderTree {piRef : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (ω : Equiv.Perm (Fin n)) {z : MaskedState n V}
    (hz : inFixedOrderTree piRef ω z) (h0 : 0 < depth z) :
    inFixedOrderTree piRef ω (treeParent ω z) ∧
      depth (treeParent ω z) + 1 = depth z ∧
      aoarAdj piRef z (treeParent ω z) ∧
      isPrefixExt (treeParent ω z) z ∧
      treeParent ω z ∈ aoarParents z := by
  have hzr : z ∈ reachableStates piRef := ((inFixedOrderTree_def _ _ _).mp hz).1
  have hzR : revealedSet z = prefixFinset ω (depth z) := ((inFixedOrderTree_def _ _ _).mp hz).2
  have hk_lt : depth z - 1 < n := Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.zero_lt_one) (depth_le z)
  let i₀ : Fin n := ω ⟨depth z - 1, hk_lt⟩
  have htp : treeParent ω z = remaskSite z i₀ := by simp only [treeParent, h0, ↓reduceDIte, i₀]
  have hsucc : prefixFinset ω (depth z) = insert i₀ (prefixFinset ω (depth z - 1)) := by
    conv_lhs => rw [show depth z = (depth z - 1) + 1 by omega]
    exact prefixFinset_succ ω hk_lt
  have hi₀_mem : i₀ ∈ revealedSet z := by
    rw [hzR, hsucc]; exact Finset.mem_insert_self _ _
  have hdp : depth (treeParent ω z) + 1 = depth z := by
    rw [htp]; exact depth_remaskSite_of_mem hi₀_mem
  have hpR : revealedSet (treeParent ω z) = prefixFinset ω (depth (treeParent ω z)) := by
    rw [show depth (treeParent ω z) = depth z - 1 by omega, htp, revealedSet_remaskSite, hzR,
      hsucc, Finset.erase_insert (apply_notMem_prefixFinset ω hk_lt)]
  have hpr : treeParent ω z ∈ reachableStates piRef := by
    rw [htp]; exact remaskSite_mem_reachableStates hpi hzr i₀
  have hp_par : treeParent ω z ∈ aoarParents z := by
    rw [htp]; exact mem_aoarParents_iff.mpr ⟨i₀, hi₀_mem, rfl⟩
  have hadj : aoarAdj piRef z (treeParent ω z) := by
    rw [← mem_aoarNeighbors_iff hpi, aoarNeighbors_eq_union hzr]
    exact Finset.mem_union_right _ hp_par
  have hext : isPrefixExt (treeParent ω z) z := by
    rw [htp]; exact isPrefixExt_remaskSite z i₀
  exact ⟨(inFixedOrderTree_def _ _ _).mpr ⟨hpr, hpR⟩, hdp, hadj, hext, hp_par⟩

theorem fixedOrderWeightedDegree_eq_zero_of_notMem (piRef : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (ω : Equiv.Perm (Fin n)) {z : MaskedState n V}
    (hz : ¬ inFixedOrderTree piRef ω z) :
    fixedOrderWeightedDegree piRef vHat ω z = 0 := by
  rw [fixedOrderWeightedDegree_def, ProbabilityTheory.vertexConductance_def]
  exact Finset.sum_eq_zero fun u _ ↦ by simp [fixedOrderEdgeWeight_def, hz]

theorem fixedOrderWeightedDegree_inFixedOrderTree_eq {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (ω : Equiv.Perm (Fin n)) {z : MaskedState n V} (hz : inFixedOrderTree piRef ω z) :
    fixedOrderWeightedDegree piRef vHat ω z =
      (if 0 < depth z then pluggedTiltedMass piRef vHat z else 0) +
        (if hk : depth z < n then
          ∑ a : V, pluggedTiltedMass piRef vHat (revealSite z (ω ⟨depth z, hk⟩) a) else 0) := by
  have hzr : z ∈ reachableStates piRef := ((inFixedOrderTree_def _ _ _).mp hz).1
  have hzR : revealedSet z = prefixFinset ω (depth z) := ((inFixedOrderTree_def _ _ _).mp hz).2
  have hv_nn : ∀ u, 0 ≤ pluggedTiltedMass piRef vHat u := fun u ↦ by
    by_cases hu : u ∈ reachableStates piRef
    · exact pluggedTiltedMass_nonneg hpi (isKappaAccurate_nonneg hpi htau hacc u hu)
    · have hM0 : refMass piRef u = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hu (mem_reachableStates_iff.mpr h)) (refMass_nonneg hpi u)
      rw [pluggedTiltedMass_def, hM0, zero_mul]
  rw [fixedOrderWeightedDegree_def, ProbabilityTheory.vertexConductance_def,
    ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z)),
    aoarNeighbors_eq_union hzr, Finset.sum_union (aoarChildren_disjoint_aoarParents piRef z)]
  · have hbwd : ∑ p ∈ aoarParents z, (fixedOrderEdgeWeight piRef vHat ω z p : ℝ) =
        if 0 < depth z then pluggedTiltedMass piRef vHat z else 0 := by
      by_cases h0 : 0 < depth z
      · simp only [h0, ↓reduceIte]
        obtain ⟨hp_tree, hdp, hadj, _, hp_par⟩ := treeParent_mem_inFixedOrderTree hpi ω hz h0
        have hlt : ¬ depth z < depth (treeParent ω z) := by omega
        rw [Finset.sum_eq_single (treeParent ω z)]
        · rw [fixedOrderEdgeWeight_def]
          simp only [hz, hp_tree, hadj, hlt, and_self, ↓reduceIte,
            Real.coe_toNNReal _ (hv_nn z)]
        · intro p hp hne
          have hnp : ¬ inFixedOrderTree piRef ω p := fun hpt ↦ by
            have hdp' := depth_mem_aoarParents hp
            have hpR' : revealedSet p = prefixFinset ω (depth z - 1) := by
              rw [show depth z - 1 = depth p by omega]
              exact ((inFixedOrderTree_def _ _ _).mp hpt).2
            rcases mem_aoarParents_iff.mp hp with ⟨i, hi, rfl⟩
            have hi₀_lt : depth z - 1 < n := by have := depth_le z; omega
            let i₀ := ω ⟨depth z - 1, hi₀_lt⟩
            have htp : treeParent ω z = remaskSite z i₀ := by
              simp only [treeParent, h0, ↓reduceDIte, i₀]
            have hne_i : i ≠ i₀ := fun h ↦ hne (by rw [htp, h])
            have hi₀_mem : i₀ ∈ revealedSet z := by
              rw [hzR, show depth z = (depth z - 1) + 1 by omega, prefixFinset_succ ω hi₀_lt]
              exact Finset.mem_insert_self _ _
            have hi₀_p : i₀ ∈ revealedSet (remaskSite z i) := by
              rw [revealedSet_remaskSite]; exact Finset.mem_erase.mpr ⟨hne_i.symm, hi₀_mem⟩
            rw [hpR'] at hi₀_p
            exact apply_notMem_prefixFinset ω hi₀_lt hi₀_p
          simp [fixedOrderEdgeWeight_def, hnp]
        · intro hnot; exact absurd hp_par hnot
      · have hp_empty : aoarParents z = ∅ := by
          rw [← Finset.card_eq_zero, card_aoarParents]; omega
        simp [h0, hp_empty]
    have hfwd : ∑ c ∈ aoarChildren piRef z, (fixedOrderEdgeWeight piRef vHat ω z c : ℝ) =
        if hk : depth z < n then
          ∑ a : V, pluggedTiltedMass piRef vHat (revealSite z (ω ⟨depth z, hk⟩) a) else 0 := by
      by_cases hk : depth z < n
      · simp only [hk, ↓reduceDIte]
        rw [sum_aoarChildren hzr]
        let j₀ : Fin n := ω ⟨depth z, hk⟩
        have hj₀_notMem : j₀ ∉ revealedSet z := by
          rw [hzR]; exact apply_notMem_prefixFinset ω hk
        rw [Finset.sum_eq_single j₀]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases har : revealSite z j₀ a ∈ reachableStates piRef
          · have hct : inFixedOrderTree piRef ω (revealSite z j₀ a) :=
              revealSite_mem_inFixedOrderTree hz hk a har
            have hadj : aoarAdj piRef z (revealSite z j₀ a) :=
              (aoarAdj_def _ _ _).mpr ⟨hzr, har, Or.inl ⟨j₀, hj₀_notMem, a, rfl⟩⟩
            have hlt : depth z < depth (revealSite z j₀ a) := by
              rw [depth_revealSite_of_notMem hj₀_notMem a]; omega
            simp only [har, ↓reduceIte]
            rw [fixedOrderEdgeWeight_def]
            simp only [hz, hct, hadj, hlt, ↓reduceIte]
            exact Real.coe_toNNReal _ (hv_nn _)
          · simp only [har, ↓reduceIte]
            have hM0 : refMass piRef (revealSite z j₀ a) = 0 :=
              le_antisymm (not_lt.mp fun h ↦ har (mem_reachableStates_iff.mpr h))
                (refMass_nonneg hpi _)
            rw [pluggedTiltedMass_def, hM0, zero_mul]
        · intro j hj hne
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases har : revealSite z j a ∈ reachableStates piRef
          · have hj_notMem : j ∉ revealedSet z := (Finset.mem_sdiff.mp hj).2
            have hnt : ¬ inFixedOrderTree piRef ω (revealSite z j a) := fun ht ↦
              hne ((revealSite_mem_inFixedOrderTree_iff hz hj_notMem hk a).mp ht).2
            simp [har, fixedOrderEdgeWeight_def, hnt]
          · simp [har]
        · intro hnot; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₀_notMem⟩) hnot
      · have hleaf : isLeaf z := depth_eq_iff_isLeaf.mp (le_antisymm (depth_le z) (not_lt.mp hk))
        obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
        rw [aoarChildren_embedLeaf]
        simp
    rw [hbwd, hfwd, add_comm]
  · intro u _ hu
    have hnadj : ¬ aoarAdj piRef z u := fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h)
    simp [fixedOrderEdgeWeight_def, hnadj]

/-- Pointwise degree bound: `D_ω(z) ≤ 2 κ U*(x, z)` for all `z`. -/
theorem fixedOrderWeightedDegree_le {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (ω : Equiv.Perm (Fin n)) (z : MaskedState n V) :
    fixedOrderWeightedDegree piRef vHat ω z ≤ 2 * kappa * tiltedMass piRef tau z := by
  have hk_nn : 0 ≤ kappa := by linarith [hacc.1]
  by_cases hz : inFixedOrderTree piRef ω z
  · rw [fixedOrderWeightedDegree_inFixedOrderTree_eq hpi htau hacc ω hz]
    have hbwd : (if 0 < depth z then pluggedTiltedMass piRef vHat z else 0) ≤
        kappa * tiltedMass piRef tau z := by
      split_ifs
      · exact (isKappaAccurate_pluggedTiltedMass hpi htau hacc z).2
      · exact mul_nonneg hk_nn (tiltedMass_nonneg hpi htau z)
    have hfwd : (if hk : depth z < n then
          ∑ a : V, pluggedTiltedMass piRef vHat (revealSite z (ω ⟨depth z, hk⟩) a) else 0) ≤
        kappa * tiltedMass piRef tau z := by
      split_ifs with hk
      · have hj : ω ⟨depth z, hk⟩ ∉ revealedSet z := by
          rw [((inFixedOrderTree_def _ _ _).mp hz).2]
          exact apply_notMem_prefixFinset ω hk
        calc ∑ a : V, pluggedTiltedMass piRef vHat (revealSite z (ω ⟨depth z, hk⟩) a)
            ≤ ∑ a : V, kappa * tiltedMass piRef tau (revealSite z (ω ⟨depth z, hk⟩) a) :=
              Finset.sum_le_sum fun a _ ↦ (isKappaAccurate_pluggedTiltedMass hpi htau hacc _).2
          _ = kappa * ∑ a : V, tiltedMass piRef tau (revealSite z (ω ⟨depth z, hk⟩) a) := by
              rw [← Finset.mul_sum]
          _ = kappa * tiltedMass piRef tau z := by rw [aoar_partition_tiltedMass piRef tau hj]
      · exact mul_nonneg hk_nn (tiltedMass_nonneg hpi htau z)
    linarith
  · rw [fixedOrderWeightedDegree_eq_zero_of_notMem piRef vHat ω hz]
    exact mul_nonneg (mul_nonneg two_pos.le hk_nn) (tiltedMass_nonneg hpi htau z)

theorem fixedOrderWeightedDegree_embedLeaf {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hn : 0 < n) (ω : Equiv.Perm (Fin n)) (y : LeafSeq n V) :
    fixedOrderWeightedDegree piRef vHat ω (embedLeaf y) = piRef y * tau y := by
  by_cases hy : embedLeaf y ∈ reachableStates piRef
  · have htree := (embedLeaf_mem_inFixedOrderTree_iff piRef ω y).mpr hy
    rw [fixedOrderWeightedDegree_inFixedOrderTree_eq hpi htau hacc ω htree, depth_embedLeaf]
    simp only [hn, ↓reduceIte, lt_self_iff_false, dite_false, add_zero]
    exact pluggedTiltedMass_embedLeaf piRef hacc.2.2 y
  · have hnt : ¬ inFixedOrderTree piRef ω (embedLeaf y) := by
      rwa [embedLeaf_mem_inFixedOrderTree_iff]
    rw [fixedOrderWeightedDegree_eq_zero_of_notMem piRef vHat ω hnt]
    have hM0 : refMass piRef (embedLeaf y) = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hy (mem_reachableStates_iff.mpr h)) (refMass_nonneg hpi _)
    rw [refMass_embedLeaf] at hM0
    simp [hM0]

theorem fixedOrderWeightedDegree_rootState_ge {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    kappa⁻¹ * normConst piRef tau ≤ fixedOrderWeightedDegree piRef vHat ω (rootState n V) := by
  have hroot := rootState_mem_inFixedOrderTree (rootState_mem_reachableStates_of_normConst hpi hZ) ω
  rw [fixedOrderWeightedDegree_inFixedOrderTree_eq hpi htau hacc ω hroot, depth_rootState]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, hn, dite_true]
  calc kappa⁻¹ * normConst piRef tau
      = kappa⁻¹ * tiltedMass piRef tau (rootState n V) := by rw [tiltedMass_rootState]
    _ = kappa⁻¹ * ∑ a : V, tiltedMass piRef tau (revealSite (rootState n V) (ω ⟨0, hn⟩) a) := by
        rw [aoar_partition_tiltedMass piRef tau (by simp)]
    _ = ∑ a : V, kappa⁻¹ * tiltedMass piRef tau (revealSite (rootState n V) (ω ⟨0, hn⟩) a) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ a : V, pluggedTiltedMass piRef vHat (revealSite (rootState n V) (ω ⟨0, hn⟩) a) :=
        Finset.sum_le_sum fun a _ ↦ (isKappaAccurate_pluggedTiltedMass hpi htau hacc _).1

theorem totalConductance_fixedOrderEdgeWeight_pos {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    0 < ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) := by
  have hk_pos : 0 < kappa := by linarith [hacc.1]
  have hle : fixedOrderWeightedDegree piRef vHat ω (rootState n V) ≤
      ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) := by
    rw [fixedOrderWeightedDegree_def]
    exact ProbabilityTheory.vertexConductance_le_totalConductance _ _
  exact lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hZ)
    (fixedOrderWeightedDegree_rootState_ge hpi htau hZ hacc hn ω)) hle

theorem totalConductance_fixedOrderEdgeWeight_le {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (ω : Equiv.Perm (Fin n)) :
    ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) ≤
      2 * kappa * ((n + 1 : ℕ) : ℝ) * normConst piRef tau := by
  let T := Finset.univ.filter fun z : MaskedState n V ↦ inFixedOrderTree piRef ω z
  have hsub : ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) =
      ∑ z ∈ T, fixedOrderWeightedDegree piRef vHat ω z := by
    rw [ProbabilityTheory.totalConductance_def, ← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun z _ ↦ (fixedOrderWeightedDegree_def _ _ _ _).symm
    · intro z _ hz
      have hnt : ¬ inFixedOrderTree piRef ω z := by simpa [T] using hz
      rw [← fixedOrderWeightedDegree_def, fixedOrderWeightedDegree_eq_zero_of_notMem _ _ _ hnt]
  calc ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω)
      = ∑ z ∈ T, fixedOrderWeightedDegree piRef vHat ω z := hsub
    _ ≤ ∑ z ∈ T, 2 * kappa * tiltedMass piRef tau z :=
        Finset.sum_le_sum fun z _ ↦ fixedOrderWeightedDegree_le hpi htau hacc ω z
    _ = 2 * kappa * ∑ z ∈ T, tiltedMass piRef tau z := by rw [← Finset.mul_sum]
    _ = 2 * kappa * ∑ k ∈ Finset.range (n + 1),
          ∑ z ∈ T.filter (fun z ↦ depth z = k), tiltedMass piRef tau z := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (depth_le z)))]
    _ = 2 * kappa * ∑ k ∈ Finset.range (n + 1), normConst piRef tau := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfilt : T.filter (fun z ↦ depth z = k) =
            Finset.univ.filter
              (fun z : MaskedState n V ↦ inFixedOrderTree piRef ω z ∧ depth z = k) := by
          ext z; simp [T]
        rw [hfilt, sum_fixedOrderTree_depth_tiltedMass hpi ω hkn]
    _ = 2 * kappa * ((n + 1 : ℕ) : ℝ) * normConst piRef tau := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma fixedOrderStationary_real_eq
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} (vHat : MaskedState n V → ℝ) (ω : Equiv.Perm (Fin n))
    (htot : 0 < ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω))
    (A : Set (MaskedState n V)) [DecidablePred (· ∈ A)] :
    (fixedOrderStationary piRef vHat ω).real A =
      (∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z) /
        ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) := by
  have hprob : IsProbabilityMeasure (fixedOrderStationary piRef vHat ω) := by
    rw [fixedOrderStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hA_eq : A = ↑(Finset.univ.filter (· ∈ A)) := by ext z; simp
  conv_lhs => rw [hA_eq]
  rw [← MeasureTheory.sum_measureReal_singleton]
  have hpt : ∀ z, (fixedOrderStationary piRef vHat ω).real {z} =
      fixedOrderWeightedDegree piRef vHat ω z /
        ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω) := fun z ↦ by
    rw [fixedOrderStationary_def, aoar_stationary_real_singleton htot z,
      fixedOrderWeightedDegree_def]
  simp_rw [hpt, ← Finset.sum_div]

/-- Stationary leaf mass bound: `μ_ω(Y) ≥ 1 / (4 κ n)` when `n ≥ 1` and `Z(x) > 0`. -/
theorem fixedOrderStationary_leaf_mass_ge [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)] {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    1 / (4 * kappa * (n : ℝ)) ≤
      (fixedOrderStationary piRef vHat ω).real {z : MaskedState n V | isLeaf z} := by
  let c := fixedOrderEdgeWeight piRef vHat ω
  have htot_pos : 0 < ProbabilityTheory.totalConductance c :=
    totalConductance_fixedOrderEdgeWeight_pos hpi htau hZ hacc hn ω
  have hprob : IsProbabilityMeasure (fixedOrderStationary piRef vHat ω) := by
    rw [fixedOrderStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure
      htot_pos
  have htot_le := totalConductance_fixedOrderEdgeWeight_le hpi htau hacc ω
  have hset : ({z : MaskedState n V | isLeaf z} : Set (MaskedState n V)) =
      ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) := by
    ext z; simp [depth_eq_iff_isLeaf]
  have hleaf_sum :
      (∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = n),
        (fixedOrderStationary piRef vHat ω).real {z}) =
      normConst piRef tau / ProbabilityTheory.totalConductance c := by
    rw [← aoar_sum_embedLeaf_eq_sum_depth_n]
    have hpt : ∀ y : LeafSeq n V,
        (fixedOrderStationary piRef vHat ω).real {embedLeaf y} =
          (piRef y * tau y) / ProbabilityTheory.totalConductance c := fun y ↦ by
      rw [fixedOrderStationary_def, aoar_stationary_real_singleton htot_pos (embedLeaf y),
        ← fixedOrderWeightedDegree_def, fixedOrderWeightedDegree_embedLeaf hpi htau hacc hn ω y]
    simp_rw [hpt, ← Finset.sum_div, ← normConst_def]
  rw [hset, ← MeasureTheory.sum_measureReal_singleton, hleaf_sum]
  have hk_pos : 0 < kappa := by linarith [hacc.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_le : ProbabilityTheory.totalConductance c ≤
      4 * kappa * (n : ℝ) * normConst piRef tau := by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    calc ProbabilityTheory.totalConductance c
        ≤ 2 * kappa * ((n + 1 : ℕ) : ℝ) * normConst piRef tau := htot_le
      _ ≤ 2 * kappa * (2 * (n : ℝ)) * normConst piRef tau := by gcongr
      _ = 4 * kappa * (n : ℝ) * normConst piRef tau := by ring
  calc 1 / (4 * kappa * (n : ℝ))
      = normConst piRef tau / (4 * kappa * (n : ℝ) * normConst piRef tau) := by
        field_simp [hk_pos.ne', hn_pos.ne', hZ.ne']
    _ ≤ normConst piRef tau / ProbabilityTheory.totalConductance c :=
        div_le_div_of_nonneg_left hZ.le htot_pos hden_le

private lemma fixedOrder_conductanceRatio_eq {piRef : LeafSeq n V → ℝ}
    (vHat : MaskedState n V → ℝ) (ω : Equiv.Perm (Fin n))
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (htot : 0 < ProbabilityTheory.totalConductance (fixedOrderEdgeWeight piRef vHat ω))
    (A : Set (MaskedState n V)) [DecidablePred (· ∈ A)] :
    (ProbabilityTheory.conductanceKernel (fixedOrderEdgeWeight piRef vHat ω)).conductanceRatio
        (fixedOrderStationary piRef vHat ω) A =
      (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A),
        (fixedOrderEdgeWeight piRef vHat ω z u : ℝ)) /
        (∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z) := by
  let c := fixedOrderEdgeWeight piRef vHat ω
  let μ := fixedOrderStationary piRef vHat ω
  have hμA := fixedOrderStationary_real_eq vHat ω htot A
  have hflow_pt : ∀ z u : MaskedState n V,
      μ.real {z} * (ProbabilityTheory.conductanceKernel c z).real {u} =
        (c z u : ℝ) / ProbabilityTheory.totalConductance c := fun z u ↦ by
    dsimp only [μ]
    rw [fixedOrderStationary_def, aoar_stationary_real_singleton htot z]
    by_cases hdeg : ProbabilityTheory.vertexConductance c z = 0
    · have hc0 : c z u = 0 := (ProbabilityTheory.vertexConductance_eq_zero_iff c z).mp hdeg u
      rw [hdeg, zero_div, zero_mul, hc0, NNReal.coe_zero, zero_div]
    · have hpos : 0 < ProbabilityTheory.vertexConductance c z :=
        lt_of_le_of_ne (ProbabilityTheory.vertexConductance_nonneg c z) (Ne.symm hdeg)
      dsimp only [c] at hdeg hpos ⊢
      rw [ProbabilityTheory.conductanceKernel_real_singleton_of_pos hpos u]
      field_simp [hdeg, htot.ne']
  have hflow : (ProbabilityTheory.conductanceKernel c).edgeFlow μ A Aᶜ =
      (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ)) /
        ProbabilityTheory.totalConductance c := by
    rw [ProbabilityTheory.Kernel.edgeFlow_def]
    have hterm : ∀ z : MaskedState n V,
        (∑ u : MaskedState n V, A.indicator (fun z ↦ Aᶜ.indicator
          (fun u ↦ μ.real {z} * (ProbabilityTheory.conductanceKernel c z).real {u}) u) z) =
        if z ∈ A then ∑ u ∈ Finset.univ.filter (· ∉ A),
          (c z u : ℝ) / ProbabilityTheory.totalConductance c else 0 := fun z ↦ by
      by_cases hz : z ∈ A
      · simp only [hz, Set.indicator_of_mem, ↓reduceIte, Set.indicator_apply, Set.mem_compl_iff]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ ↦ hflow_pt z u
      · simp [hz]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_div]
  rw [ProbabilityTheory.Kernel.conductanceRatio_def, hflow, hμA,
    div_div_div_cancel_right₀ htot.ne']

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β]
    (B : Finset α) (T : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ B.biUnion T, f x ≤ ∑ a ∈ B, ∑ x ∈ T a, f x := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hsub : T a ∪ s.biUnion T = T a ∪ (s.biUnion T \ T a) :=
      (Finset.union_sdiff_self_eq_union).symm
    have hun : ∑ x ∈ T a ∪ s.biUnion T, f x ≤
        (∑ x ∈ T a, f x) + ∑ x ∈ s.biUnion T, f x := by
      rw [hsub, Finset.sum_union disjoint_sdiff_self_right]
      gcongr
      · exact fun x _ _ ↦ hf x
      · exact Finset.sdiff_subset
    exact le_trans hun (by gcongr)

/-- Root-avoiding fixed-set conductance bound: for any `A` avoiding `rootState n V` with
positive weighted volume, `Φ_ω(A) ≥ 1 / (4 κ² n)`. -/
theorem fixedOrder_conductanceRatio_ge_of_root_notMem
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) (ω : Equiv.Perm (Fin n))
    {A : Set (MaskedState n V)} [DecidablePred (· ∈ A)] (hroot : rootState n V ∉ A)
    (hA_pos : 0 < ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z) :
    1 / (4 * kappa ^ 2 * (n : ℝ)) ≤
      (ProbabilityTheory.conductanceKernel (fixedOrderEdgeWeight piRef vHat ω)).conductanceRatio
        (fixedOrderStationary piRef vHat ω) A := by
  let c := fixedOrderEdgeWeight piRef vHat ω
  have htot_pos : 0 < ProbabilityTheory.totalConductance c :=
    totalConductance_fixedOrderEdgeWeight_pos hpi htau hZ hacc hn ω
  rw [fixedOrder_conductanceRatio_eq vHat ω htot_pos A]
  let B : Finset (MaskedState n V) := Finset.univ.filter fun v ↦
    v ∈ A ∧ inFixedOrderTree piRef ω v ∧ treeParent ω v ∉ A
  let desc : MaskedState n V → Finset (MaskedState n V) := fun v ↦
    Finset.univ.filter fun u ↦ inFixedOrderTree piRef ω u ∧ isPrefixExt v u
  have h_anc : ∀ k : ℕ, ∀ u : MaskedState n V, depth u = k →
      u ∈ A → inFixedOrderTree piRef ω u → ∃ v ∈ B, isPrefixExt v u := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hdu huA hut
      by_cases hpa : treeParent ω u ∉ A
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA, hut, hpa⟩, isPrefixExt_refl u⟩
      · have hpa' : treeParent ω u ∈ A := not_not.mp hpa
        have h0 : 0 < depth u := depth_pos_iff_ne_root.mpr fun h ↦ hroot (h ▸ huA)
        obtain ⟨hpt, hdp, _, hext, _⟩ := treeParent_mem_inFixedOrderTree hpi ω hut h0
        obtain ⟨v, hvB, hvp⟩ := ih _ (by omega) (treeParent ω u) rfl hpa' hpt
        exact ⟨v, hvB, isPrefixExt_trans hvp hext⟩
  have hS_sub : Finset.univ.filter (fun u : MaskedState n V ↦ u ∈ A ∧ inFixedOrderTree piRef ω u) ⊆
      B.biUnion desc := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨v, hvB, hvu⟩ := h_anc (depth u) u rfl hu.2.1 hu.2.2
    exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2, hvu⟩⟩
  have hdeg_nn : ∀ z, 0 ≤ fixedOrderWeightedDegree piRef vHat ω z := fun z ↦ by
    rw [fixedOrderWeightedDegree_def]; exact ProbabilityTheory.vertexConductance_nonneg _ z
  have hvol_B : ∀ v ∈ B,
      ∑ u ∈ desc v, fixedOrderWeightedDegree piRef vHat ω u ≤
        2 * kappa * ((n + 1 : ℕ) : ℝ) * tiltedMass piRef tau v := fun v hvB ↦ by
    have hvt : inFixedOrderTree piRef ω v := (Finset.mem_filter.mp hvB).2.2.1
    have hvR : revealedSet v = prefixFinset ω (depth v) := ((inFixedOrderTree_def _ _ _).mp hvt).2
    calc ∑ u ∈ desc v, fixedOrderWeightedDegree piRef vHat ω u
        ≤ ∑ u ∈ desc v, 2 * kappa * tiltedMass piRef tau u :=
          Finset.sum_le_sum fun u _ ↦ fixedOrderWeightedDegree_le hpi htau hacc ω u
      _ = 2 * kappa * ∑ u ∈ desc v, tiltedMass piRef tau u := by rw [← Finset.mul_sum]
      _ = 2 * kappa * ∑ k ∈ Finset.Icc (depth v) n,
            ∑ u ∈ (desc v).filter (fun u ↦ depth u = k), tiltedMass piRef tau u := by
          congr 1; symm
          refine Finset.sum_fiberwise_of_maps_to (fun u hu ↦ ?_) _
          dsimp only [desc] at hu
          exact Finset.mem_Icc.mpr
            ⟨depth_le_of_isPrefixExt (Finset.mem_filter.mp hu).2.2, depth_le u⟩
      _ = 2 * kappa * ∑ k ∈ Finset.Icc (depth v) n, tiltedMass piRef tau v := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hI := Finset.mem_Icc.mp hk
          have hfilt : (desc v).filter (fun u ↦ depth u = k) =
              Finset.univ.filter (fun u : MaskedState n V ↦
                inFixedOrderTree piRef ω u ∧ depth u = k ∧ isPrefixExt v u) := by
            ext u; simp [desc, and_comm, and_left_comm]
          rw [hfilt, sum_descendants_depth_tiltedMass hpi ω hvR hI.1 hI.2]
      _ = 2 * kappa * (((n + 1 - depth v : ℕ) : ℝ) * tiltedMass piRef tau v) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ 2 * kappa * (((n + 1 : ℕ) : ℝ) * tiltedMass piRef tau v) := by
          have hk_nn : 0 ≤ kappa := by linarith [hacc.1]
          have hU_nn := tiltedMass_nonneg hpi htau v
          have hsubR : ((n + 1 - depth v : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le (n + 1) (depth v)
          gcongr
      _ = 2 * kappa * ((n + 1 : ℕ) : ℝ) * tiltedMass piRef tau v := by ring
  let W_B : ℝ := ∑ v ∈ B, tiltedMass piRef tau v
  have hvol_le : ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z ≤
      2 * kappa * ((n + 1 : ℕ) : ℝ) * W_B := by
    have hsubA : Finset.univ.filter (fun z : MaskedState n V ↦ z ∈ A ∧ inFixedOrderTree piRef ω z) ⊆
        Finset.univ.filter (· ∈ A) := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
    have hsplit : ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z =
        ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦
          z ∈ A ∧ inFixedOrderTree piRef ω z), fixedOrderWeightedDegree piRef vHat ω z := by
      symm
      rw [← Finset.sum_subset hsubA]
      intro z hz hnt
      have hnt' : ¬ inFixedOrderTree piRef ω z := fun h ↦
        hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2, h⟩)
      exact fixedOrderWeightedDegree_eq_zero_of_notMem _ _ _ hnt'
    calc ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z
        = ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦
            z ∈ A ∧ inFixedOrderTree piRef ω z), fixedOrderWeightedDegree piRef vHat ω z := hsplit
      _ ≤ ∑ z ∈ B.biUnion desc, fixedOrderWeightedDegree piRef vHat ω z :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun z _ _ ↦ hdeg_nn z
      _ ≤ ∑ v ∈ B, ∑ z ∈ desc v, fixedOrderWeightedDegree piRef vHat ω z :=
          sum_biUnion_le_sum_sum B desc hdeg_nn
      _ ≤ ∑ v ∈ B, 2 * kappa * ((n + 1 : ℕ) : ℝ) * tiltedMass piRef tau v :=
          Finset.sum_le_sum hvol_B
      _ = 2 * kappa * ((n + 1 : ℕ) : ℝ) * W_B := by rw [← Finset.mul_sum]
  have hcut_ge : kappa⁻¹ * W_B ≤
      ∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ) := by
    have hB_sub : B ⊆ Finset.univ.filter (· ∈ A) := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
    have hB_cut : ∀ v ∈ B, kappa⁻¹ * tiltedMass piRef tau v ≤
        ∑ u ∈ Finset.univ.filter (· ∉ A), (c v u : ℝ) := fun v hvB ↦ by
      have hvA := (Finset.mem_filter.mp hvB).2.1
      have hvt := (Finset.mem_filter.mp hvB).2.2.1
      have hpa := (Finset.mem_filter.mp hvB).2.2.2
      have h0 : 0 < depth v := depth_pos_iff_ne_root.mpr fun h ↦ hroot (h ▸ hvA)
      obtain ⟨hpt, hdp, hadj, _, _⟩ := treeParent_mem_inFixedOrderTree hpi ω hvt h0
      have hlt : ¬ depth v < depth (treeParent ω v) := by omega
      have hP_nn := pluggedTiltedMass_nonneg hpi
        (isKappaAccurate_nonneg hpi htau hacc v ((inFixedOrderTree_def _ _ _).mp hvt).1)
      have hedge : (c v (treeParent ω v) : ℝ) = pluggedTiltedMass piRef vHat v := by
        simp only [c, fixedOrderEdgeWeight_def, hvt, hpt, hadj, hlt, and_self, ↓reduceIte]
        exact Real.coe_toNNReal _ hP_nn
      calc kappa⁻¹ * tiltedMass piRef tau v
          ≤ pluggedTiltedMass piRef vHat v := (isKappaAccurate_pluggedTiltedMass hpi htau hacc v).1
        _ = (c v (treeParent ω v) : ℝ) := hedge.symm
        _ ≤ ∑ u ∈ Finset.univ.filter (· ∉ A), (c v u : ℝ) :=
            Finset.single_le_sum (fun u _ ↦ NNReal.coe_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩)
    calc kappa⁻¹ * W_B
        = ∑ v ∈ B, kappa⁻¹ * tiltedMass piRef tau v := by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ B, ∑ u ∈ Finset.univ.filter (· ∉ A), (c v u : ℝ) := Finset.sum_le_sum hB_cut
      _ ≤ ∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hk_pos : 0 < kappa := by linarith [hacc.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hWB_pos : 0 < W_B := by
    by_contra hle
    have hle0 : W_B ≤ 0 := not_lt.mp hle
    have : 2 * kappa * ((n + 1 : ℕ) : ℝ) * W_B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    linarith
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hvol_le' : ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z ≤
      4 * kappa * (n : ℝ) * W_B := calc
    ∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z
        ≤ 2 * kappa * ((n + 1 : ℕ) : ℝ) * W_B := hvol_le
    _ ≤ 2 * kappa * (2 * (n : ℝ)) * W_B := by gcongr
    _ = 4 * kappa * (n : ℝ) * W_B := by ring
  calc 1 / (4 * kappa ^ 2 * (n : ℝ))
      = (kappa⁻¹ * W_B) / (4 * kappa * (n : ℝ) * W_B) := by
        field_simp [hk_pos.ne', hn_pos.ne', hWB_pos.ne']
    _ ≤ (kappa⁻¹ * W_B) /
          (∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z) :=
        div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hk_pos.le) hWB_pos.le) hA_pos hvol_le'
    _ ≤ (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ)) /
          (∑ z ∈ Finset.univ.filter (· ∈ A), fixedOrderWeightedDegree piRef vHat ω z) :=
        div_le_div_of_nonneg_right hcut_ge hA_pos.le

/-- Bottleneck conductance bound (`lem:fixed_order_conductance`):
`Φ_ω ≥ 1 / (4 κ² n)` whenever `n ≥ 1` and `Z(x) > 0`. -/
theorem fixedOrder_bottleneckRatio_ge
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    1 / (4 * kappa ^ 2 * (n : ℝ)) ≤
      (ProbabilityTheory.conductanceKernel (fixedOrderEdgeWeight piRef vHat ω)).bottleneckRatio
        (fixedOrderStationary piRef vHat ω) := by
  classical
  let c := fixedOrderEdgeWeight piRef vHat ω
  let K := ProbabilityTheory.conductanceKernel c
  let μ := fixedOrderStationary piRef vHat ω
  have htot_pos : 0 < ProbabilityTheory.totalConductance c :=
    totalConductance_fixedOrderEdgeWeight_pos hpi htau hZ hacc hn ω
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [fixedOrderStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure
      htot_pos
  have hinv : K.Invariant μ := by
    dsimp only [μ]; rw [fixedOrderStationary_def]
    exact ProbabilityTheory.invariant_conductanceKernel_normalized
      (isConductanceNetwork_fixedOrderEdgeWeight piRef vHat ω)
  by_cases hne : {A : Set (MaskedState n V) | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ :=
      ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K μ hne
    rw [← hEq]
    have hvol_of_pos : ∀ (S : Set (MaskedState n V)) [DecidablePred (· ∈ S)], 0 < μ.real S →
        0 < ∑ z ∈ Finset.univ.filter (· ∈ S), fixedOrderWeightedDegree piRef vHat ω z :=
      fun S _ hS ↦ by
        rw [fixedOrderStationary_real_eq vHat ω htot_pos S, div_pos_iff_of_pos_right htot_pos] at hS
        exact hS
    by_cases hroot : rootState n V ∈ A
    · have hroot' : rootState n V ∉ Aᶜ := by simp [hroot]
      have hcompl : μ.real Aᶜ = 1 - μ.real A := by
        rw [MeasureTheory.measureReal_compl (MeasurableSet.of_discrete (s := A)), probReal_univ]
      have hAc_ge : μ.real A ≤ μ.real Aᶜ := by linarith
      have hratio_le : K.conductanceRatio μ Aᶜ ≤ K.conductanceRatio μ A := by
        rw [ProbabilityTheory.Kernel.conductanceRatio_def,
          ProbabilityTheory.Kernel.conductanceRatio_def, compl_compl, ← hinv.edgeFlow_compl_eq A]
        exact div_le_div_of_nonneg_left (ProbabilityTheory.Kernel.edgeFlow_nonneg K μ A Aᶜ)
          hA₀ hAc_ge
      exact le_trans
        (fixedOrder_conductanceRatio_ge_of_root_notMem hpi htau hZ hacc hn ω hroot'
          (hvol_of_pos Aᶜ (lt_of_lt_of_le hA₀ hAc_ge)))
        hratio_le
    · exact fixedOrder_conductanceRatio_ge_of_root_notMem hpi htau hZ hacc hn ω hroot
        (hvol_of_pos A hA₀)
  · rw [ProbabilityTheory.Kernel.bottleneckRatio_def K μ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hk_pos : 0 < kappa := by linarith [hacc.1]
    have h4 : 1 ≤ 4 * kappa ^ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ kappa ^ 2 := by nlinarith [hacc.1]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact (div_le_one (by positivity)).mpr h4

/-- **Lemma (`lem:fixed_order_conductance`)**: under `κ`-multiplicative verifier accuracy,
each fixed-order prefix tree `Z_ω` (`n ≥ 1`, `Z(x) > 0`) satisfies `Φ_ω ≥ 1 / (4 κ² n)` and
`μ_ω(Y) ≥ 1 / (4 κ n)`. -/
theorem fixed_order_conductance
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    1 / (4 * kappa ^ 2 * (n : ℝ)) ≤
        (ProbabilityTheory.conductanceKernel (fixedOrderEdgeWeight piRef vHat ω)).bottleneckRatio
          (fixedOrderStationary piRef vHat ω) ∧
      1 / (4 * kappa * (n : ℝ)) ≤
        (fixedOrderStationary piRef vHat ω).real {z : MaskedState n V | isLeaf z} :=
  ⟨fixedOrder_bottleneckRatio_ge hpi htau hZ hacc hn ω,
    fixedOrderStationary_leaf_mass_ge hpi htau hZ hacc hn ω⟩

end FixedOrderConductance

/-! ### 4. Canonical Balanced AOAR as a Sum of Trees (`prop:canonical_as_sum_of_trees`) -/

section CanonicalSumOfTrees

private noncomputable def permPrefixEquiv {n k : ℕ} (hk : k < n) (R : Finset (Fin n))
    {j : Fin n} (hj : j ∉ R) :
    {ω : Equiv.Perm (Fin n) // prefixFinset ω k = R ∧ ω ⟨k, hk⟩ = j} ≃
      (Fin k ≃ {x : Fin n // x ∈ R}) ×
        (Fin (n - k - 1) ≃ {x : Fin n // x ∈ (Finset.univ \ R).erase j}) where
  toFun s :=
    ({ toFun := fun i ↦ ⟨s.1 ⟨i.1, lt_trans i.2 hk⟩, by
         have hm : s.1 ⟨i.1, lt_trans i.2 hk⟩ ∈ prefixFinset s.1 k := by
           rw [mem_prefixFinset_iff, s.1.symm_apply_apply]; exact i.2
         exact (Finset.ext_iff.mp s.2.1 _).mp hm⟩
       invFun := fun x ↦ ⟨(s.1.symm x.1).1, by
         have hx : x.1 ∈ prefixFinset s.1 k := by rw [s.2.1]; exact x.2
         exact (mem_prefixFinset_iff s.1 k x.1).mp hx⟩
       left_inv := fun i ↦ Fin.ext (by simp)
       right_inv := fun x ↦ Subtype.ext (s.1.apply_symm_apply x.1) },
     { toFun := fun i ↦ ⟨s.1 ⟨i.1 + k + 1, by omega⟩, by
         refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
         · intro heq
           have hi := congrArg Fin.val (s.1.injective (heq.trans s.2.2.symm))
           dsimp at hi; omega
         · intro hmem
           have hmem' : s.1 ⟨i.1 + k + 1, by omega⟩ ∈ prefixFinset s.1 k := by
             rw [s.2.1]; exact hmem
           have hlt := (mem_prefixFinset_iff s.1 k _).mp hmem'
           rw [s.1.symm_apply_apply] at hlt; dsimp at hlt; omega⟩
       invFun := fun x ↦ ⟨(s.1.symm x.1).1 - k - 1, by
         have hx := Finset.mem_erase.mp x.2
         have hx_nR : x.1 ∉ prefixFinset s.1 k := by
           rw [s.2.1]; exact (Finset.mem_sdiff.mp hx.2).2
         rw [mem_prefixFinset_iff] at hx_nR
         have hne_k : (s.1.symm x.1).1 ≠ k := fun heq ↦
           hx.1 ((s.1.symm_apply_eq.mp (Fin.ext heq)).trans s.2.2)
         have := (s.1.symm x.1).2; omega⟩
       left_inv := fun i ↦ Fin.ext (by dsimp; rw [s.1.symm_apply_apply]; dsimp; omega)
       right_inv := fun x ↦ Subtype.ext (by
         have hx := Finset.mem_erase.mp x.2
         have hx_nR : x.1 ∉ prefixFinset s.1 k := by
           rw [s.2.1]; exact (Finset.mem_sdiff.mp hx.2).2
         rw [mem_prefixFinset_iff] at hx_nR
         have hne_k : (s.1.symm x.1).1 ≠ k := fun heq ↦
           hx.1 ((s.1.symm_apply_eq.mp (Fin.ext heq)).trans s.2.2)
         have hsub : (⟨(s.1.symm x.1).1 - k - 1 + k + 1, by omega⟩ : Fin n) = s.1.symm x.1 :=
           Fin.ext (by dsimp; omega)
         dsimp; rw [hsub, s.1.apply_symm_apply]) })
  invFun p :=
    let toF : Fin n → Fin n := fun i ↦
      if h1 : i.1 < k then (p.1 ⟨i.1, h1⟩).1
      else if h2 : k < i.1 then (p.2 ⟨i.1 - k - 1, by omega⟩).1
      else j
    let invF : Fin n → Fin n := fun x ↦
      if hx1 : x ∈ R then ⟨(p.1.symm ⟨x, hx1⟩).1, lt_trans (p.1.symm ⟨x, hx1⟩).2 hk⟩
      else if hx2 : x ∈ (Finset.univ \ R).erase j then
        ⟨(p.2.symm ⟨x, hx2⟩).1 + k + 1, by omega⟩
      else ⟨k, hk⟩
    have hleft : Function.LeftInverse invF toF := fun i ↦ by
      rcases lt_trichotomy i.1 k with h1 | heq | h2
      · have hmem := (p.1 ⟨i.1, h1⟩).2
        simp only [toF, h1, ↓reduceDIte, invF, hmem]
        have hsub := congrArg Fin.val (p.1.symm_apply_apply ⟨i.1, h1⟩)
        dsimp at hsub
        exact Fin.ext (by dsimp; exact hsub)
      · have h1 : ¬ i.1 < k := by omega
        have h2 : ¬ k < i.1 := by omega
        simp only [toF, h1, h2, ↓reduceDIte, invF, hj, Finset.notMem_erase]
        exact Fin.ext heq.symm
      · have h1 : ¬ i.1 < k := by omega
        have hmem := (p.2 ⟨i.1 - k - 1, by omega⟩).2
        have hnR := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
        simp only [toF, h1, h2, ↓reduceDIte, invF, hnR, hmem]
        have hsub := congrArg Fin.val (p.2.symm_apply_apply ⟨i.1 - k - 1, by omega⟩)
        dsimp at hsub
        exact Fin.ext (by dsimp; rw [hsub]; omega)
    have hright : Function.RightInverse invF toF := fun x ↦ by
      by_cases hx1 : x ∈ R
      · have h1 : (p.1.symm ⟨x, hx1⟩).1 < k := (p.1.symm ⟨x, hx1⟩).2
        simp only [invF, hx1, ↓reduceDIte, toF, h1]
        exact congrArg Subtype.val (p.1.apply_symm_apply ⟨x, hx1⟩)
      · by_cases hx2 : x ∈ (Finset.univ \ R).erase j
        · have h1 : ¬ (p.2.symm ⟨x, hx2⟩).1 + k + 1 < k := by omega
          have h2 : k < (p.2.symm ⟨x, hx2⟩).1 + k + 1 := by omega
          simp only [invF, hx1, hx2, ↓reduceDIte, toF, h1, h2]
          have hsub : (⟨((p.2.symm ⟨x, hx2⟩).1 + k + 1) - k - 1, by omega⟩ : Fin (n - k - 1)) =
              p.2.symm ⟨x, hx2⟩ := Fin.ext (by dsimp; omega)
          rw [hsub]; exact congrArg Subtype.val (p.2.apply_symm_apply ⟨x, hx2⟩)
        · have hxj : x = j := by
            by_contra hne
            exact hx2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx1⟩⟩)
          have hinv : invF x = ⟨k, hk⟩ := by simp only [invF, hx1, hx2, ↓reduceDIte]
          rw [hinv]; simp [toF, hxj]
    ⟨⟨toF, invF, hleft, hright⟩, by
      ext x; rw [mem_prefixFinset_iff]
      change (invF x).1 < k ↔ x ∈ R
      dsimp only [invF]
      split_ifs with hx1 hx2
      · exact iff_of_true (p.1.symm ⟨x, hx1⟩).2 hx1
      · exact iff_of_false (by dsimp; omega) hx1
      · exact iff_of_false (lt_irrefl k) hx1,
      by change toF ⟨k, hk⟩ = j; simp [toF]⟩
  left_inv s := by
    ext i
    rcases lt_trichotomy i.1 k with h1 | heq | h2
    · dsimp; simp [h1]
    · have hi : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hi]; dsimp; simp [s.2.2]
    · have h1 : ¬ i.1 < k := by omega
      dsimp; split_ifs
      exact congrArg (fun m ↦ (s.1 m).1) (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · dsimp; simp [i.2]
    · have h1 : ¬ i.1 + k + 1 < k := by omega
      have h2 : k < i.1 + k + 1 := by omega
      dsimp; split_ifs
      exact congrArg (fun m ↦ (p.2 m).1.1) (Fin.ext (by dsimp; omega))

theorem card_perm_prefixFinset_eq {n k : ℕ} (hk : k < n) {R : Finset (Fin n)} (hR : R.card = k)
    {j : Fin n} (hj : j ∉ R) :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      prefixFinset ω k = R ∧ ω ⟨k, hk⟩ = j).card = k.factorial * (n - k - 1).factorial := by
  have e1 : Fin k ≃ {x : Fin n // x ∈ R} := Fintype.equivOfCardEq (by simp [hR])
  have e2 : Fin (n - k - 1) ≃ {x : Fin n // x ∈ (Finset.univ \ R).erase j} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_coe]
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩),
        Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
        hR])
  rw [← Fintype.card_subtype, Fintype.card_congr (permPrefixEquiv hk R hj), Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e1.symm),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e2.symm),
    Fintype.card_equiv (Equiv.refl (Fin k)),
    Fintype.card_equiv (Equiv.refl (Fin (n - k - 1))), Fintype.card_fin, Fintype.card_fin]

private lemma canonicalBalDepthWeight_eq (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    balDepthWeight (fun m ↦ if m = 0 then (1 : ℝ) else (m : ℝ))
        (fun m ↦ if m = n then (1 : ℝ) else ((n - m : ℕ) : ℝ)) 1 k =
      ((Nat.choose (n - 1) (k - 1) : ℝ))⁻¹ := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with h1 | hm
    · cases h1; simp [balDepthWeight_one]
    · have hm1 : 1 ≤ m := by omega
      rw [balDepthWeight_succ _ _ _ hm1, ih hm1 (by omega)]
      have hb : (if m = 0 then (1 : ℝ) else (m : ℝ)) = (m : ℝ) :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      have ha : (if m = n then (1 : ℝ) else ((n - m : ℕ) : ℝ)) = ((n - m : ℕ) : ℝ) :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      have hch := Nat.choose_succ_right_eq (n - 1) (m - 1)
      rw [show n - 1 - (m - 1) = n - m by omega, show m - 1 + 1 = m by omega] at hch
      have hchR : ((Nat.choose (n - 1) m : ℝ)) * (m : ℝ) =
          ((Nat.choose (n - 1) (m - 1) : ℝ)) * ((n - m : ℕ) : ℝ) := by exact_mod_cast hch
      have h1ne : ((Nat.choose (n - 1) (m - 1) : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have h2ne : ((Nat.choose (n - 1) m : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [hb, ha, Nat.add_sub_cancel]
      field_simp [h1ne, h2ne, Nat.cast_ne_zero.mpr (by omega : n - m ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
      linarith

/-- **Proposition (`prop:canonical_as_sum_of_trees`)**: summing the fixed-order tree edge
weights `f_ω(u, v)` over all permutations `ω ∈ Perm_n` yields `(n - 1)!` times the canonical
balanced AOAR-VGB edge weight `f_BAL(u, v)` with `g_{k+1} = C(n - 1, k)^{-1}`. -/
theorem canonical_as_sum_of_trees {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (u v : MaskedState n V) :
    ∑ ω : Equiv.Perm (Fin n), (fixedOrderEdgeWeight piRef vHat ω u v : ℝ) =
      ((n - 1).factorial : ℝ) *
        (balEdgeWeight piRef vHat
          (balDepthWeight (fun k ↦ if k = 0 then 1 else (k : ℝ))
            (fun k ↦ if k = n then 1 else ((n - k : ℕ) : ℝ)) 1) u v : ℝ) := by
  let g := balDepthWeight (fun k ↦ if k = 0 then (1 : ℝ) else (k : ℝ))
    (fun k ↦ if k = n then (1 : ℝ) else ((n - k : ℕ) : ℝ)) 1
  have hup : ∀ u' v' : MaskedState n V, aoarAdj piRef u' v' → depth u' < depth v' →
      ∑ ω : Equiv.Perm (Fin n), (fixedOrderEdgeWeight piRef vHat ω u' v' : ℝ) =
        ((n - 1).factorial : ℝ) * (balEdgeWeight piRef vHat g u' v' : ℝ) := by
    intro u' v' hadj hlt
    obtain ⟨hur, hvr, hdir⟩ := (aoarAdj_def _ _ _).mp hadj
    have hlt_n : depth u' < n := by have := depth_le v'; omega
    obtain ⟨j, hj, a, rfl⟩ : ∃ j ∉ revealedSet u', ∃ a : V, v' = revealSite u' j a := by
      rcases hdir with h | ⟨j, hj, a, heq⟩
      · exact h
      · exfalso; have := congrArg depth heq; rw [depth_revealSite_of_notMem hj a] at this; omega
    have hdc : depth (revealSite u' j a) = depth u' + 1 := depth_revealSite_of_notMem hj a
    let S := Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      prefixFinset ω (depth u') = revealedSet u' ∧ ω ⟨depth u', hlt_n⟩ = j
    have hmem_iff : ∀ ω : Equiv.Perm (Fin n),
        (inFixedOrderTree piRef ω u' ∧ inFixedOrderTree piRef ω (revealSite u' j a)) ↔ ω ∈ S := by
      intro ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inFixedOrderTree_def, hur, hvr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1.symm, ?_⟩
        rw [revealedSet_revealSite, hdc, prefixFinset_succ ω hlt_n, h1] at h2
        have hmem : j ∈ insert (ω ⟨depth u', hlt_n⟩) (prefixFinset ω (depth u')) := by
          rw [← h2]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · rfl
        · exact absurd (h1 ▸ hmem') hj
      · rintro ⟨hR, rfl⟩
        refine ⟨hR.symm, ?_⟩
        rw [revealedSet_revealSite, hdc, prefixFinset_succ ω hlt_n, hR]
    have hsum_lhs : ∑ ω : Equiv.Perm (Fin n),
          (fixedOrderEdgeWeight piRef vHat ω u' (revealSite u' j a) : ℝ) =
        (S.card : ℝ) * (Real.toNNReal (pluggedTiltedMass piRef vHat (revealSite u' j a)) : ℝ) := by
      have hterm : ∀ ω : Equiv.Perm (Fin n),
          (fixedOrderEdgeWeight piRef vHat ω u' (revealSite u' j a) : ℝ) =
            if ω ∈ S then (Real.toNNReal (pluggedTiltedMass piRef vHat (revealSite u' j a)) : ℝ)
            else 0 := fun ω ↦ by
        rw [fixedOrderEdgeWeight_def]
        by_cases hω : ω ∈ S
        · have htr := (hmem_iff ω).mpr hω
          simp [htr.1, htr.2, hadj, hlt, hω]
        · have hntr : ¬ (inFixedOrderTree piRef ω u' ∧
              inFixedOrderTree piRef ω (revealSite u' j a)) := fun h ↦ hω ((hmem_iff ω).mp h)
          have hnall : ¬ (inFixedOrderTree piRef ω u' ∧
              inFixedOrderTree piRef ω (revealSite u' j a) ∧
              aoarAdj piRef u' (revealSite u' j a)) := fun h ↦ hntr ⟨h.1, h.2.1⟩
          simp [hnall, hω]
      rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = (depth u').factorial * (n - depth u' - 1).factorial :=
      card_perm_prefixFinset_eq hlt_n (depth_def u').symm hj
    have hg_eq : g (depth (revealSite u' j a)) =
        ((Nat.choose (n - 1) (depth u') : ℝ))⁻¹ := by
      dsimp only [g]
      rw [hdc]
      simpa [Nat.add_sub_cancel] using
        canonicalBalDepthWeight_eq n (by omega : 1 ≤ depth u' + 1) (by omega)
    have hg_nn : 0 ≤ g (depth (revealSite u' j a)) := by
      rw [hg_eq, inv_nonneg]; exact Nat.cast_nonneg _
    have hbal : (balEdgeWeight piRef vHat g u' (revealSite u' j a) : ℝ) =
        ((Nat.choose (n - 1) (depth u') : ℝ))⁻¹ *
          (Real.toNNReal (pluggedTiltedMass piRef vHat (revealSite u' j a)) : ℝ) := by
      rw [balEdgeWeight_def]
      simp only [hadj, hlt, ↓reduceIte]
      rw [Real.toNNReal_mul hg_nn, NNReal.coe_mul, Real.coe_toNNReal _ hg_nn, hg_eq]
    have hcomb : (S.card : ℝ) =
        ((n - 1).factorial : ℝ) * ((Nat.choose (n - 1) (depth u') : ℝ))⁻¹ := by
      rw [hcard]
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : depth u' ≤ n - 1)
      rw [show n - 1 - depth u' = n - depth u' - 1 by omega, mul_assoc] at hfac
      have hfacR : (Nat.choose (n - 1) (depth u') : ℝ) *
          ((depth u').factorial * (n - depth u' - 1).factorial : ℝ) =
          ((n - 1).factorial : ℝ) := by exact_mod_cast hfac
      have hch_ne : (Nat.choose (n - 1) (depth u') : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      push_cast; rw [← hfacR]; field_simp [hch_ne]
    rw [hsum_lhs, hbal, hcomb, mul_assoc]
  by_cases hadj : aoarAdj piRef u v
  · rcases aoarAdj_depth_cases hadj with hd | hd
    · exact hup u v hadj (by omega)
    · have hsymm1 : ∀ ω : Equiv.Perm (Fin n),
          fixedOrderEdgeWeight piRef vHat ω u v = fixedOrderEdgeWeight piRef vHat ω v u :=
        fun ω ↦ (isConductanceNetwork_fixedOrderEdgeWeight piRef vHat ω).symm u v
      have hsymm2 : balEdgeWeight piRef vHat g u v = balEdgeWeight piRef vHat g v u :=
        (isConductanceNetwork_balEdgeWeight piRef vHat g).symm u v
      simp_rw [hsymm1]
      rw [hsymm2]
      exact hup v u (aoarAdj_symm.mp hadj) (by omega)
  · simp [fixedOrderEdgeWeight_def, balEdgeWeight_def, hadj]

end CanonicalSumOfTrees

/-! ### 5. Positive Target-Support Closure (`lem:bg_positive_support_closure`) -/

section PositiveSupportClosure

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma (`lem:bg_positive_support_closure`)**: assuming `Z(x) > 0` and uniform multiplicative
verifier accuracy (`ass:aoar_kappa_accuracy`), the positive target support `Z_+(x)` contains the
root `∅`, is closed under re-masking, and assigns zero balanced and geometric edge weight to any
child move leaving `Z_+(x)`. -/
theorem bg_positive_support_closure {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (g s : ℕ → ℝ) (lam : ℝ) :
    rootState n V ∈ posSupport piRef tau ∧
      (∀ z ∈ posSupport piRef tau, ∀ i ∈ revealedSet z,
        remaskSite z i ∈ posSupport piRef tau) ∧
      (∀ z ∈ posSupport piRef tau, ∀ j ∉ revealedSet z, ∀ a : V,
        revealSite z j a ∉ posSupport piRef tau →
          balEdgeWeight piRef vHat g z (revealSite z j a) = 0 ∧
            bgEdgeWeight piRef tau vHat s lam z (revealSite z j a) = 0) := by
  refine ⟨rootState_mem_posSupport hpi htau hZ,
    fun z hz i _ ↦ remaskSite_mem_posSupport hpi htau hz i,
    fun z hz j hj a hnot ↦ ?_⟩
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  by_cases hcr : revealSite z j a ∈ reachableStates piRef
  · have hU_nonpos : ¬ 0 < tiltedMass piRef tau (revealSite z j a) := fun hpos ↦
      hnot (mem_posSupport_iff.mpr ⟨hcr, hpos⟩)
    have hU0 : tiltedMass piRef tau (revealSite z j a) = 0 :=
      le_antisymm (not_lt.mp hU_nonpos) (tiltedMass_nonneg hpi htau _)
    have hP_bd := isKappaAccurate_pluggedTiltedMass hpi htau hacc (revealSite z j a)
    have hP_nn : 0 ≤ pluggedTiltedMass piRef vHat (revealSite z j a) :=
      pluggedTiltedMass_nonneg hpi (isKappaAccurate_nonneg hpi htau hacc _ hcr)
    have hP_le : pluggedTiltedMass piRef vHat (revealSite z j a) ≤ 0 := by
      have h2 := hP_bd.2; rw [hU0, mul_zero] at h2; exact h2
    have hP0 : pluggedTiltedMass piRef vHat (revealSite z j a) = 0 :=
      le_antisymm hP_le hP_nn
    have hlt : depth z < depth (revealSite z j a) := by
      rw [depth_revealSite_of_notMem hj a]; omega
    have hadj : aoarAdj piRef z (revealSite z j a) :=
      (aoarAdj_def _ _ _).mpr ⟨hzr, hcr, Or.inl ⟨j, hj, a, rfl⟩⟩
    constructor
    · rw [balEdgeWeight_def]
      simp only [hadj, hlt, ↓reduceIte, hP0, mul_zero, Real.toNNReal_zero]
    · rw [bgEdgeWeight_def]
      simp only [hadj, hlt, ↓reduceIte]
      by_cases hleaf : isLeaf (revealSite z j a)
      · simp [hleaf, hU0]
      · simp [hleaf, hP0]
  · have hnadj : ¬ aoarAdj piRef z (revealSite z j a) :=
      fun h ↦ hcr ((aoarAdj_def _ _ _).mp h).2.1
    simp [balEdgeWeight_def, bgEdgeWeight_def, hnadj]

end PositiveSupportClosure

end Papers.arxiv_2606_28301
