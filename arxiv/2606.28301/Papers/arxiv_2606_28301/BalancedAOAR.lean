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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced AOAR-VGB Markov Chain

Formalization of depth-rescaled balanced AOAR-VGB (`def:balanced_aoar_weights`), exact directional
masses (`prop:balanced_directional_masses`), weighted-graph representation
(`thm:balanced_weighted_graph`), exact layer-coefficient stationary law
(`cor:balanced_exact_stationary`), and canonical `1/(2n)` leaf-mass balanced AOAR-VGB
(`cor:canonical_balanced_aoar`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- `\label{def:balanced_aoar_weights}`, `\label{prop:balanced_directional_masses}`,
  `\label{rem:primitive_vs_balanced_directional_bias}`, `\label{thm:balanced_weighted_graph}`,
  `\label{cor:balanced_exact_stationary}`, `\label{cor:canonical_balanced_aoar}`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 3. Balanced AOAR-VGB -/

section BalancedAOAR

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Depth-rescaled balanced AOAR-VGB local weights `w^{(k)}(z → u)`. -/
noncomputable def balLocalWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (z u : MaskedState n V) : ℝ :=
  if z ∈ reachableStates piRef then
    if u ∈ aoarChildren piRef z then
      beta (depth z) * (refMass piRef u / refMass piRef z) * vHat u
    else if u ∈ aoarParents z then alpha (depth z) * vHat z
    else 0
  else 0

theorem balLocalWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (z u : MaskedState n V) :
    balLocalWeight piRef vHat beta alpha z u =
      if z ∈ reachableStates piRef then
        if u ∈ aoarChildren piRef z then
          beta (depth z) * (refMass piRef u / refMass piRef z) * vHat u
        else if u ∈ aoarParents z then alpha (depth z) * vHat z
        else 0
      else 0 := by rfl

/-- Total local forward weight `W_fwd(z)` in balanced AOAR-VGB. -/
noncomputable def balFwdMass (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta : ℕ → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarChildren piRef z, beta (depth z) * (refMass piRef u / refMass piRef z) * vHat u

theorem balFwdMass_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta : ℕ → ℝ) (z : MaskedState n V) :
    balFwdMass piRef vHat beta z =
      ∑ u ∈ aoarChildren piRef z,
        beta (depth z) * (refMass piRef u / refMass piRef z) * vHat u := by rfl

/-- Total local backward weight `W_bwd(z)` in balanced AOAR-VGB. -/
noncomputable def balBwdMass (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (alpha : ℕ → ℝ) (z : MaskedState n V) : ℝ :=
  if z ∈ reachableStates piRef then ∑ _u ∈ aoarParents z, alpha (depth z) * vHat z else 0

theorem balBwdMass_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (alpha : ℕ → ℝ) (z : MaskedState n V) :
    balBwdMass piRef vHat alpha z =
      if z ∈ reachableStates piRef then ∑ _u ∈ aoarParents z, alpha (depth z) * vHat z
      else 0 := by rfl

/-- Total local balanced AOAR-VGB normalizing weight `W_BAL(z)`. -/
noncomputable def balTotalWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarNeighbors piRef z, balLocalWeight piRef vHat beta alpha z u

theorem balTotalWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (z : MaskedState n V) :
    balTotalWeight piRef vHat beta alpha z =
      ∑ u ∈ aoarNeighbors piRef z, balLocalWeight piRef vHat beta alpha z u := by rfl

theorem balTotalWeight_eq_add (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (z : MaskedState n V) :
    balTotalWeight piRef vHat beta alpha z =
      balFwdMass piRef vHat beta z + balBwdMass piRef vHat alpha z := by
  by_cases hz : z ∈ reachableStates piRef
  · rw [balTotalWeight_def, aoarNeighbors_eq_union hz,
      Finset.sum_union (aoarChildren_disjoint_aoarParents piRef z), balFwdMass_def, balBwdMass_def]
    simp only [hz, ↓reduceIte]
    congr 1
    · exact Finset.sum_congr rfl fun u hu ↦ by simp [balLocalWeight_def, hz, hu]
    · exact Finset.sum_congr rfl fun u hu ↦ by
        have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hu
        simp [balLocalWeight_def, hz, hnotc, hu]
  · have hch : aoarChildren piRef z = ∅ := by ext u; simp [mem_aoarChildren_iff, hz]
    simp [balTotalWeight_def, aoarNeighbors_of_notMem hz, balFwdMass_def, hch, balBwdMass_def, hz]

/-- Non-self balanced AOAR-VGB move kernel `K_BAL`. -/
noncomputable def balMoveKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (beta alpha : ℕ → ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
    if balTotalWeight piRef vHat beta alpha z = 0 then Measure.dirac z
    else ∑ u ∈ aoarNeighbors piRef z,
      ENNReal.ofReal
        (balLocalWeight piRef vHat beta alpha z u / balTotalWeight piRef vHat beta alpha z) •
        Measure.dirac u

theorem balMoveKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (beta alpha : ℕ → ℝ) :
    balMoveKernel piRef vHat beta alpha = ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
      if balTotalWeight piRef vHat beta alpha z = 0 then Measure.dirac z
      else ∑ u ∈ aoarNeighbors piRef z,
        ENNReal.ofReal
          (balLocalWeight piRef vHat beta alpha z u / balTotalWeight piRef vHat beta alpha z) •
          Measure.dirac u := by rfl

/-- `γ`-held balanced AOAR-VGB Markov kernel `P_BAL^{(γ)}`. -/
noncomputable def balLazyKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (beta alpha : ℕ → ℝ) (γ : ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  (balMoveKernel piRef vHat beta alpha).lazyKernel (γ / (1 + γ))

theorem balLazyKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (beta alpha : ℕ → ℝ) (γ : ℝ) :
    balLazyKernel piRef vHat beta alpha γ =
      (balMoveKernel piRef vHat beta alpha).lazyKernel (γ / (1 + γ)) := by rfl

/-- **Proposition (`prop:balanced_directional_masses`)**: under exact values `V̂ = V*`, exact
forward and backward masses at an interior reachable state `z` (`1 ≤ depth z ≤ n - 1`,
`V*(x, z) > 0`) are `(n - k) β_k V*(x, z)` and `k α_k V*(x, z)`, with conditional directional
probabilities balanced iff `(n - k) β_k = k α_k`. -/
theorem balanced_directional_masses
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (beta alpha : ℕ → ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hk1 : 1 ≤ depth z) (hkn : depth z ≤ n - 1) (hVz : 0 < idealValue piRef tau z)
    (hbeta : 0 < beta (depth z)) (halpha : 0 < alpha (depth z)) :
    balFwdMass piRef (idealValue piRef tau) beta z =
        ((n - depth z : ℕ) : ℝ) * beta (depth z) * idealValue piRef tau z ∧
      balBwdMass piRef (idealValue piRef tau) alpha z =
        (depth z : ℝ) * alpha (depth z) * idealValue piRef tau z ∧
      (∑ u ∈ aoarChildren piRef z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) =
        ((n - depth z : ℕ) : ℝ) * beta (depth z) /
          (((n - depth z : ℕ) : ℝ) * beta (depth z) + (depth z : ℝ) * alpha (depth z)) ∧
      (∑ u ∈ aoarParents z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) =
        (depth z : ℝ) * alpha (depth z) /
          (((n - depth z : ℕ) : ℝ) * beta (depth z) + (depth z : ℝ) * alpha (depth z)) ∧
      ((∑ u ∈ aoarChildren piRef z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u} =
        ∑ u ∈ aoarParents z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) ↔
        ((n - depth z : ℕ) : ℝ) * beta (depth z) = (depth z : ℝ) * alpha (depth z)) := by
  have hfwd : balFwdMass piRef (idealValue piRef tau) beta z =
      ((n - depth z : ℕ) : ℝ) * beta (depth z) * idealValue piRef tau z := by
    rw [balFwdMass_def]
    simp_rw [mul_assoc, ← Finset.mul_sum, aoar_sum_children_idealValue hpi htau hz]
    ring
  have hbwd : balBwdMass piRef (idealValue piRef tau) alpha z =
      (depth z : ℝ) * alpha (depth z) * idealValue piRef tau z := by
    simp [balBwdMass_def, hz, card_aoarParents, mul_assoc]
  have hcf : ∑ c ∈ aoarChildren piRef z,
      balLocalWeight piRef (idealValue piRef tau) beta alpha z c =
      balFwdMass piRef (idealValue piRef tau) beta z := by
    rw [balFwdMass_def]
    exact Finset.sum_congr rfl fun c hc ↦ by simp [balLocalWeight_def, hz, hc]
  have hbp : ∑ p ∈ aoarParents z,
      balLocalWeight piRef (idealValue piRef tau) beta alpha z p =
      balBwdMass piRef (idealValue piRef tau) alpha z := by
    rw [balBwdMass_def]; simp only [hz, ↓reduceIte]
    exact Finset.sum_congr rfl fun p hp ↦ by
      have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hp
      simp [balLocalWeight_def, hz, hnotc, hp]
  have hden_pos :
      0 < ((n - depth z : ℕ) : ℝ) * beta (depth z) + (depth z : ℝ) * alpha (depth z) :=
    add_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hbeta)
      (mul_pos (Nat.cast_pos.mpr (by omega)) halpha)
  have hW_pos : 0 < (∑ c ∈ aoarChildren piRef z,
      balLocalWeight piRef (idealValue piRef tau) beta alpha z c) +
      ∑ p ∈ aoarParents z, balLocalWeight piRef (idealValue piRef tau) beta alpha z p := by
    rw [hcf, hbp, hfwd, hbwd]; nlinarith
  have hw_nn : ∀ u ∈ aoarNeighbors piRef z,
      0 ≤ balLocalWeight piRef (idealValue piRef tau) beta alpha z u := fun u _ ↦ by
    rw [balLocalWeight_def]; split_ifs
    · exact mul_nonneg (mul_nonneg hbeta.le
        (div_nonneg (refMass_nonneg hpi _) (refMass_nonneg hpi _))) (idealValue_nonneg hpi htau _)
    · exact mul_nonneg halpha.le (idealValue_nonneg hpi htau _)
    · exact le_rfl
  obtain ⟨hpf0, hpb0⟩ := aoar_dir_probs_of_moveKernel hz hw_nn hW_pos
  have hpf : (∑ u ∈ aoarChildren piRef z,
      (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) =
      ((n - depth z : ℕ) : ℝ) * beta (depth z) /
        (((n - depth z : ℕ) : ℝ) * beta (depth z) + (depth z : ℝ) * alpha (depth z)) := by
    rw [balMoveKernel_def]; simp_rw [balTotalWeight_def]; rw [hpf0, hcf, hbp, hfwd, hbwd]
    field_simp [hVz.ne', hden_pos.ne']
  have hpb : (∑ u ∈ aoarParents z,
      (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) =
      (depth z : ℝ) * alpha (depth z) /
        (((n - depth z : ℕ) : ℝ) * beta (depth z) + (depth z : ℝ) * alpha (depth z)) := by
    rw [balMoveKernel_def]; simp_rw [balTotalWeight_def]; rw [hpb0, hcf, hbp, hfwd, hbwd]
    field_simp [hVz.ne', hden_pos.ne']
  refine ⟨hfwd, hbwd, hpf, hpb, ?_⟩
  rw [hpf, hpb, div_eq_div_iff hden_pos.ne' hden_pos.ne']
  exact ⟨mul_right_cancel₀ hden_pos.ne', fun h ↦ by rw [h]⟩

/-- Recursive depth edge coefficients `g_k`: `g_0 = 0`, `g_1 = g₁`, `g_{k+1} = g_k β_k / α_k`. -/
noncomputable def balDepthWeight (beta alpha : ℕ → ℝ) (g₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => g₁
  | k + 2 => balDepthWeight beta alpha g₁ (k + 1) * beta (k + 1) / alpha (k + 1)

theorem balDepthWeight_zero (beta alpha : ℕ → ℝ) (g₁ : ℝ) :
    balDepthWeight beta alpha g₁ 0 = 0 := by rfl

theorem balDepthWeight_one (beta alpha : ℕ → ℝ) (g₁ : ℝ) :
    balDepthWeight beta alpha g₁ 1 = g₁ := by rfl

theorem balDepthWeight_succ (beta alpha : ℕ → ℝ) (g₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    balDepthWeight beta alpha g₁ (k + 1) =
      balDepthWeight beta alpha g₁ k * beta k / alpha k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem balDepthWeight_pos {beta alpha : ℕ → ℝ} {g₁ : ℝ} (hg₁ : 0 < g₁)
    (hbeta : ∀ k, 1 ≤ k → k < n → 0 < beta k) (halpha : ∀ k, 1 ≤ k → k < n → 0 < alpha k)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < balDepthWeight beta alpha g₁ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with h1 | hm
    · cases h1; exact hg₁
    · rw [balDepthWeight_succ _ _ _ (by omega)]
      exact div_pos (mul_pos (ih (by omega) (by omega)) (hbeta m (by omega) (by omega)))
        (halpha m (by omega) (by omega))

/-- Symmetric edge weight `f_BAL(u, v)` of the balanced AOAR-VGB conductance network. -/
noncomputable def balEdgeWeight (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (g : ℕ → ℝ) (u v : MaskedState n V) : ℝ≥0 :=
  if aoarAdj piRef u v then
    if depth u < depth v then Real.toNNReal (g (depth v) * pluggedTiltedMass piRef vHat v)
    else Real.toNNReal (g (depth u) * pluggedTiltedMass piRef vHat u)
  else 0

theorem balEdgeWeight_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (g : ℕ → ℝ) (u v : MaskedState n V) :
    balEdgeWeight piRef vHat g u v =
      if aoarAdj piRef u v then
        if depth u < depth v then Real.toNNReal (g (depth v) * pluggedTiltedMass piRef vHat v)
        else Real.toNNReal (g (depth u) * pluggedTiltedMass piRef vHat u)
      else 0 := by rfl

theorem isConductanceNetwork_balEdgeWeight (piRef : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (g : ℕ → ℝ) :
    ProbabilityTheory.IsConductanceNetwork (balEdgeWeight piRef vHat g) :=
  aoar_isConductanceNetwork (fun _ _ ↦ rfl)

/-- Weighted vertex degree `D_BAL(z)` in the balanced AOAR-VGB network. -/
noncomputable def balWeightedDegree (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (g : ℕ → ℝ) (z : MaskedState n V) : ℝ :=
  ProbabilityTheory.vertexConductance (balEdgeWeight piRef vHat g) z

theorem balWeightedDegree_def (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (g : ℕ → ℝ) (z : MaskedState n V) :
    balWeightedDegree piRef vHat g z =
      ProbabilityTheory.vertexConductance (balEdgeWeight piRef vHat g) z := by rfl

/-- Normalized stationary distribution `μ_BAL` of the balanced AOAR-VGB conductance network. -/
noncomputable def balStationary [MeasurableSpace (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (g : ℕ → ℝ) :
    Measure (MaskedState n V) :=
  (ENNReal.ofReal (ProbabilityTheory.totalConductance (balEdgeWeight piRef vHat g)))⁻¹ •
    ProbabilityTheory.conductanceMeasure (balEdgeWeight piRef vHat g)

theorem balStationary_def [MeasurableSpace (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (g : ℕ → ℝ) :
    balStationary piRef vHat g =
      (ENNReal.ofReal (ProbabilityTheory.totalConductance (balEdgeWeight piRef vHat g)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (balEdgeWeight piRef vHat g) := by rfl

lemma balWeightedDegree_embedLeaf {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {tau : LeafSeq n V → ℝ} (hanc : isTerminalAnchored vHat tau) {g : ℕ → ℝ} (hg : 0 ≤ g n)
    (y : LeafSeq n V) :
    balWeightedDegree piRef vHat g (embedLeaf y) = (n : ℝ) * g n * (piRef y * tau y) := by
  rw [balWeightedDegree_def, mul_assoc]
  exact aoar_weightedDegree_embedLeaf hpi tau (balEdgeWeight piRef vHat g) (g n)
    (fun z u hnadj ↦ by rw [balEdgeWeight_def]; simp [hnadj])
    (fun y' hy' p hp ↦ by
      have hadj := (mem_aoarNeighbors_iff hpi).mp
        (by rw [aoarNeighbors_eq_union hy', aoarChildren_embedLeaf, Finset.empty_union]; exact hp)
      have hdp : ¬ depth (embedLeaf y') < depth p := by
        have := depth_mem_aoarParents hp; omega
      have hnn : 0 ≤ g n * (piRef y' * tau y') :=
        mul_nonneg hg (mul_nonneg (hpi y') ((isTerminalAnchored_def _ _).mp hanc y' ▸ hv _ hy'))
      rw [balEdgeWeight_def]; simp only [hadj, hdp, ↓reduceIte]; rw [depth_embedLeaf]
      rw [Real.coe_toNNReal _ (by rw [pluggedTiltedMass_embedLeaf piRef hanc y']; exact hnn),
        pluggedTiltedMass_embedLeaf piRef hanc y'])
    (fun y' h0 ↦ by simp [h0]) y

/-- **Theorem (`thm:balanced_weighted_graph`)**: balanced AOAR-VGB coincides with the `γ`-held
conductance random walk for `balEdgeWeight` with recursive weights
`g = balDepthWeight beta alpha g₁`, is reversible and stationary with respect to `balStationary`,
and has exact leaf-conditioned law `tiltedTarget`. -/
theorem balanced_weighted_graph
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau)
    {beta alpha : ℕ → ℝ} {g₁ : ℝ} (hg₁ : 0 < g₁)
    (hbeta : ∀ k, k < n → 0 < beta k) (halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let g := balDepthWeight beta alpha g₁
    ProbabilityTheory.IsConductanceNetwork (balEdgeWeight piRef vHat g) ∧
      balMoveKernel piRef vHat beta alpha =
        ProbabilityTheory.conductanceKernel (balEdgeWeight piRef vHat g) ∧
      balLazyKernel piRef vHat beta alpha γ =
        (ProbabilityTheory.conductanceKernel (balEdgeWeight piRef vHat g)).lazyKernel
          (γ / (1 + γ)) ∧
      IsProbabilityMeasure (balStationary piRef vHat g) ∧
      (balLazyKernel piRef vHat beta alpha γ).IsReversible (balStationary piRef vHat g) ∧
      (balLazyKernel piRef vHat beta alpha γ).Invariant (balStationary piRef vHat g) ∧
      ∀ y : LeafSeq n V,
        (balStationary piRef vHat g).real {embedLeaf y} /
            (∑ y' : LeafSeq n V, (balStationary piRef vHat g).real {embedLeaf y'}) =
          tiltedTarget piRef tau y := by
  intro g
  have hgpos : ∀ k, 1 ≤ k → k ≤ n → 0 < g k := fun k hk1 hkn ↦
    balDepthWeight_pos hg₁ (fun m _ hm ↦ hbeta m hm) (fun m hm1 hm ↦ halpha m hm1 hm.le) hk1 hkn
  let C : MaskedState n V → ℝ := fun z ↦
    if depth z = 0 then g 1 * refMass piRef z / beta 0
    else g (depth z) * refMass piRef z / alpha (depth z)
  have hCpos : ∀ z ∈ reachableStates piRef, 0 < C z := fun z hz ↦ by
    have hzpos := mem_reachableStates_iff.mp hz
    by_cases h0 : depth z = 0
    · simp only [C, h0, ↓reduceIte]; exact div_pos (mul_pos (hgpos 1 le_rfl hn) hzpos) (hbeta 0 hn)
    · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
      simp only [C, h0, ↓reduceIte]
      exact div_pos (mul_pos (hgpos (depth z) hk1 (depth_le z)) hzpos)
        (halpha (depth z) hk1 (depth_le z))
  have hedge : ∀ z ∈ reachableStates piRef, ∀ u ∈ aoarNeighbors piRef z,
      (balEdgeWeight piRef vHat g z u : ℝ) =
        C z * balLocalWeight piRef vHat beta alpha z u := fun z hz u hu ↦ by
    have hadj := (mem_aoarNeighbors_iff hpi).mp hu
    have hzpos := mem_reachableStates_iff.mp hz
    rw [aoarNeighbors_eq_union hz, Finset.mem_union] at hu
    rcases hu with huc | hup
    · have hdu := depth_mem_aoarChildren huc
      have hlt : depth z < depth u := by omega
      have hnn := mul_nonneg (hgpos (depth u) (by omega) (depth_le u)).le
        (pluggedTiltedMass_nonneg hpi (hv u (mem_aoarChildren_iff.mp huc).2.1))
      rw [balEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte, balLocalWeight_def, hz, huc]
      rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_def]
      by_cases h0 : depth z = 0
      · simp only [C, h0, ↓reduceIte, hdu]; field_simp [hzpos.ne', (hbeta 0 hn).ne']
      · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
        have hrec : g (depth u) = g (depth z) * beta (depth z) / alpha (depth z) := by
          rw [hdu]; exact balDepthWeight_succ beta alpha g₁ hk1
        simp only [C, h0, ↓reduceIte, hrec]
        field_simp [hzpos.ne', (halpha (depth z) hk1 (depth_le z)).ne']
    · have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hup
      have hdu := depth_mem_aoarParents hup
      have h0 : depth z ≠ 0 := by omega
      have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
      have hlt : ¬ depth z < depth u := by omega
      have hnn := mul_nonneg (hgpos (depth z) hk1 (depth_le z)).le
        (pluggedTiltedMass_nonneg hpi (hv z hz))
      rw [balEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte, balLocalWeight_def, hz, hnotc, hup]
      rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_def]
      simp only [C, h0, ↓reduceIte]; field_simp [(halpha (depth z) hk1 (depth_le z)).ne']
  have hmove : balMoveKernel piRef vHat beta alpha =
      ProbabilityTheory.conductanceKernel (balEdgeWeight piRef vHat g) := by
    rw [balMoveKernel_def]
    exact aoar_moveKernel_eq_conductanceKernel hpi
      (fun z u hnadj ↦ by rw [balEdgeWeight_def]; simp [hnadj]) hedge hCpos
      (fun z hnot ↦ by simp [aoarNeighbors_of_notMem hnot])
  have hlazy : balLazyKernel piRef vHat beta alpha γ =
      (ProbabilityTheory.conductanceKernel (balEdgeWeight piRef vHat g)).lazyKernel
        (γ / (1 + γ)) := by rw [balLazyKernel_def, hmove]
  have hc := isConductanceNetwork_balEdgeWeight piRef vHat g
  have hgn_pos : 0 < g n := hgpos n hn le_rfl
  have htot := aoar_totalConductance_pos_of_leaf hn hZ hgn_pos fun y ↦ by
    rw [← balWeightedDegree_def, balWeightedDegree_embedLeaf hpi hv hanc hgn_pos.le y, mul_assoc]
  refine ⟨hc, hmove, hlazy, ?_, ?_, ?_, fun y ↦ ?_⟩
  · rw [balStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  · rw [balStationary_def]; exact aoar_reversible_lazyKernel hc hmove γ rfl
  · rw [balStationary_def]; exact aoar_invariant_lazyKernel hc hmove hγ rfl
  · exact aoar_leaf_cond_eq_tiltedTarget hZ htot
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hgn_pos.ne')
      (fun y' ↦ by
        rw [← balWeightedDegree_def, balWeightedDegree_embedLeaf hpi hv hanc hgn_pos.le y']) y

/-- Layer degree coefficient `d_k`: `d_0 = n g_1`, `d_n = n g_n`,
`d_k = k g_k + (n - k) g_{k+1}` for `1 ≤ k ≤ n - 1`. -/
noncomputable def balLayerCoeff (n : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (n : ℝ) * g 1
  else if k = n then (n : ℝ) * g n
  else (k : ℝ) * g k + ((n - k : ℕ) : ℝ) * g (k + 1)

theorem balLayerCoeff_def (n : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    balLayerCoeff n g k =
      if k = 0 then (n : ℝ) * g 1
      else if k = n then (n : ℝ) * g n
      else (k : ℝ) * g k + ((n - k : ℕ) : ℝ) * g (k + 1) := by rfl

/-- **Corollary (`cor:balanced_exact_stationary`)**: under exact values `V̂ = V*`, the balanced
weighted degree satisfies `D_BAL(z) = d_{k(z)} U*(x, z)`. -/
theorem balanced_exact_stationary
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {g : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ g k) (hn : 0 < n) :
    (∀ z : MaskedState n V,
      balWeightedDegree piRef (idealValue piRef tau) g z =
        balLayerCoeff n g (depth z) * tiltedMass piRef tau z) ∧
    (0 < ProbabilityTheory.totalConductance (balEdgeWeight piRef (idealValue piRef tau) g) →
      ∀ z : MaskedState n V,
        (balStationary piRef (idealValue piRef tau) g).real {z} =
          balLayerCoeff n g (depth z) * tiltedMass piRef tau z /
            ProbabilityTheory.totalConductance (balEdgeWeight piRef (idealValue piRef tau) g)) := by
  have hdeg : ∀ z : MaskedState n V,
      balWeightedDegree piRef (idealValue piRef tau) g z =
        balLayerCoeff n g (depth z) * tiltedMass piRef tau z := fun z ↦ by
    by_cases hz : z ∈ reachableStates piRef
    · rw [balWeightedDegree_def, ProbabilityTheory.vertexConductance_def,
        ← Finset.sum_subset (Finset.subset_univ (aoarNeighbors piRef z)),
        aoarNeighbors_eq_union hz, Finset.sum_union (aoarChildren_disjoint_aoarParents piRef z)]
      · have hfwd : ∑ c ∈ aoarChildren piRef z,
            (balEdgeWeight piRef (idealValue piRef tau) g z c : ℝ) =
            ((n - depth z : ℕ) : ℝ) * g (depth z + 1) * tiltedMass piRef tau z := by
          have hf : ∀ c ∈ aoarChildren piRef z,
              (balEdgeWeight piRef (idealValue piRef tau) g z c : ℝ) =
                g (depth z + 1) * tiltedMass piRef tau c := fun c hc ↦ by
            have hadj := (mem_aoarNeighbors_iff hpi).mp
              (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_left _ hc)
            have hdc := depth_mem_aoarChildren hc
            have hlt : depth z < depth c := by omega
            have hnn := mul_nonneg (hg (depth c) (by omega) (depth_le c))
              (tiltedMass_nonneg hpi htau c)
            rw [balEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte]
            rw [Real.coe_toNNReal _ (by rw [pluggedTiltedMass_idealValue hpi htau]; exact hnn),
              hdc, pluggedTiltedMass_idealValue hpi htau]
          rw [Finset.sum_congr rfl hf, ← Finset.mul_sum,
            aoar_sum_children_tiltedMass hpi htau hz]; ring
        have hbwd : ∑ p ∈ aoarParents z,
            (balEdgeWeight piRef (idealValue piRef tau) g z p : ℝ) =
            (depth z : ℝ) * g (depth z) * tiltedMass piRef tau z := by
          by_cases h0 : depth z = 0
          · have hp0 : aoarParents z = ∅ := by
              rw [aoarParents_def, Finset.image_eq_empty, ← Finset.card_eq_zero, ← depth_def, h0]
            simp [hp0, h0]
          · have hb : ∀ p ∈ aoarParents z,
                (balEdgeWeight piRef (idealValue piRef tau) g z p : ℝ) =
                  g (depth z) * tiltedMass piRef tau z := fun p hp ↦ by
              have hadj := (mem_aoarNeighbors_iff hpi).mp
                (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_right _ hp)
              have hlt : ¬ depth z < depth p := by have := depth_mem_aoarParents hp; omega
              have hnn := mul_nonneg (hg (depth z) (Nat.pos_of_ne_zero h0) (depth_le z))
                (tiltedMass_nonneg hpi htau z)
              rw [balEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte]
              rw [Real.coe_toNNReal _ (by rw [pluggedTiltedMass_idealValue hpi htau]; exact hnn),
                pluggedTiltedMass_idealValue hpi htau]
            rw [Finset.sum_congr rfl hb, Finset.sum_const, card_aoarParents, nsmul_eq_mul,
              mul_assoc]
        rw [hfwd, hbwd, balLayerCoeff_def]
        by_cases h0 : depth z = 0
        · simp [h0]
        · by_cases hn' : depth z = n
          · simp [hn', hn.ne']
          · simp [h0, hn']; ring
      · intro u _ hu
        have hnadj : ¬ aoarAdj piRef z u := fun h ↦ hu ((mem_aoarNeighbors_iff hpi).mpr h)
        simp [balEdgeWeight_def, hnadj]
    · have hM0 : refMass piRef z = 0 :=
        le_antisymm (not_lt.mp fun hlt ↦ hz (mem_reachableStates_iff.mpr hlt))
          (refMass_nonneg hpi _)
      have hU0 : tiltedMass piRef tau z = 0 := by
        rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul]
      simp [balWeightedDegree_def, ProbabilityTheory.vertexConductance_def, balEdgeWeight_def,
        show ∀ u, ¬ aoarAdj piRef z u from fun _ h ↦ hz ((aoarAdj_def _ _ _).mp h).1, hU0]
  refine ⟨hdeg, fun htot z ↦ ?_⟩
  rw [balStationary_def, aoar_stationary_real_singleton htot z, ← balWeightedDegree_def, hdeg z]

/-- **Corollary (`cor:canonical_balanced_aoar`)**: for canonical linear coefficients `β_k = k`
and `α_k = n - k` (`1 ≤ k ≤ n - 1`, with boundary `β_0 = α_n = 1`) and `g_1 = 1`, we have
`g_k = C(n - 1, k - 1)^{-1}`, both interior directional probabilities equal `1 / 2`, and under
`V̂ = V*` the leaf stationary mass is `1 / (2n)`. -/
theorem canonical_balanced_aoar
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hn : 0 < n) (hZ : 0 < normConst piRef tau) :
    let beta : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (k : ℝ)
    let alpha : ℕ → ℝ := fun k ↦ if k = n then 1 else ((n - k : ℕ) : ℝ)
    let g := balDepthWeight beta alpha 1
    (∀ k : ℕ, 1 ≤ k → k ≤ n → g k = ((Nat.choose (n - 1) (k - 1) : ℝ))⁻¹) ∧
    (∀ z ∈ reachableStates piRef, 1 ≤ depth z → depth z ≤ n - 1 →
      0 < idealValue piRef tau z →
      (∑ u ∈ aoarChildren piRef z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) = 1 / 2 ∧
      (∑ u ∈ aoarParents z,
          (balMoveKernel piRef (idealValue piRef tau) beta alpha z).real {u}) = 1 / 2) ∧
    ProbabilityTheory.totalConductance (balEdgeWeight piRef (idealValue piRef tau) g) =
      2 * (n : ℝ) ^ 2 * normConst piRef tau ∧
    (∑ y : LeafSeq n V,
      (balStationary piRef (idealValue piRef tau) g).real {embedLeaf y}) =
        1 / (2 * (n : ℝ)) := by
  intro beta alpha g
  have hg_formula : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      g k = ((Nat.choose (n - 1) (k - 1) : ℝ))⁻¹ := fun k hk1 hkn ↦ by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk1 with h1 | hm
      · cases h1; simp [g, balDepthWeight_one]
      · have hm1 : 1 ≤ m := by omega
        rw [show g (m + 1) = g m * beta m / alpha m from balDepthWeight_succ beta alpha 1 hm1,
          ih hm1 (by omega)]
        have hb : beta m = (m : ℝ) := by dsimp [beta]; exact ite_eq_right_iff.mpr fun h ↦ by omega
        have ha : alpha m = ((n - m : ℕ) : ℝ) := by
          dsimp [alpha]; exact ite_eq_right_iff.mpr fun h ↦ by omega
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
  have hg_nn : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ g k := fun k hk1 hkn ↦ by
    rw [hg_formula k hk1 hkn, inv_nonneg]; exact Nat.cast_nonneg _
  obtain ⟨hdeg, hstat⟩ := balanced_exact_stationary hpi htau hg_nn hn
  have hlayer : ∀ k, k ≤ n →
      balLayerCoeff n g k * (Nat.choose n k : ℝ) =
        if k = 0 ∨ k = n then (n : ℝ) else 2 * (n : ℝ) := fun k hkn ↦ by
    by_cases h0 : k = 0
    · simp [balLayerCoeff_def, h0, hg_formula 1 le_rfl hn]
    · by_cases hkn' : k = n
      · simp [balLayerCoeff_def, hkn', hn.ne', hg_formula n hn le_rfl]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero h0
        have hklt : k < n := lt_of_le_of_ne hkn hkn'
        have hcl : (Nat.choose n k : ℝ) * (k : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
          have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
          rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk1] at h; exact_mod_cast h.symm
        have hcr : (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) =
            (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
          have h1 := Nat.choose_succ_right_eq n k
          have h2 := Nat.add_one_mul_choose_eq (n - 1) k
          rw [Nat.sub_add_cancel hn] at h2; exact_mod_cast h1.symm.trans h2.symm
        have hch1 : (Nat.choose (n - 1) (k - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hch2 : (Nat.choose (n - 1) k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        simp only [balLayerCoeff_def, h0, hkn', ↓reduceIte, or_self]
        rw [hg_formula k hk1 hkn, hg_formula (k + 1) (by omega) hklt, Nat.add_sub_cancel]
        calc ((k : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ)⁻¹ +
              ((n - k : ℕ) : ℝ) * (Nat.choose (n - 1) k : ℝ)⁻¹) * (Nat.choose n k : ℝ)
            = ((Nat.choose n k : ℝ) * (k : ℝ)) * (Nat.choose (n - 1) (k - 1) : ℝ)⁻¹ +
                ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ)) *
                  (Nat.choose (n - 1) k : ℝ)⁻¹ := by ring
          _ = (n : ℝ) + (n : ℝ) := by rw [hcl, hcr]; field_simp [hch1, hch2]
          _ = 2 * (n : ℝ) := by ring
  have htot_eq : ProbabilityTheory.totalConductance
      (balEdgeWeight piRef (idealValue piRef tau) g) = 2 * (n : ℝ) ^ 2 * normConst piRef tau := by
    rw [ProbabilityTheory.totalConductance_def]
    simp_rw [← balWeightedDegree_def, hdeg]
    have hpart : ∑ z : MaskedState n V, balLayerCoeff n g (depth z) * tiltedMass piRef tau z =
        ∑ k ∈ Finset.range (n + 1), balLayerCoeff n g k *
          ∑ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = k),
            tiltedMass piRef tau z := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (depth_le z)))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [hpart]
    simp_rw [sum_depth_eq_tiltedMass]
    have hsum_layer : ∑ k ∈ Finset.range (n + 1),
        balLayerCoeff n g k * ((Nat.choose n k : ℝ) * normConst piRef tau) =
        (∑ k ∈ Finset.range (n + 1),
          (if k = 0 ∨ k = n then (n : ℝ) else 2 * (n : ℝ))) * normConst piRef tau := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [← mul_assoc, hlayer k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hsum_layer]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (if k = 0 ∨ k = n then (n : ℝ) else 2 * (n : ℝ)) = 2 * (n : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
      have hn1 : Finset.range n = Finset.range ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      rw [hn1, Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
      have hterm : ∀ k ∈ Finset.range (n - 1),
          (if k + 1 = 0 ∨ k + 1 = n then (n : ℝ) else 2 * (n : ℝ)) = 2 * (n : ℝ) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [hsplit]
  have htot_pos : 0 < ProbabilityTheory.totalConductance
      (balEdgeWeight piRef (idealValue piRef tau) g) := by
    rw [htot_eq]; exact mul_pos (mul_pos two_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn))) hZ
  refine ⟨hg_formula, fun z hz hk1 hkn hVz ↦ ?_, htot_eq, ?_⟩
  · have hb_eq : beta (depth z) = (depth z : ℝ) := by
      dsimp [beta]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have ha_eq : alpha (depth z) = ((n - depth z : ℕ) : ℝ) := by
      dsimp [alpha]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hb : 0 < beta (depth z) := by rw [hb_eq]; exact Nat.cast_pos.mpr (by omega)
    have ha : 0 < alpha (depth z) := by rw [ha_eq]; exact Nat.cast_pos.mpr (by omega)
    obtain ⟨_, _, hpf, hpb, _⟩ :=
      balanced_directional_masses hpi htau beta alpha hz hk1 hkn hVz hb ha
    have hnz : (depth z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnnz : ((n - depth z : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : ((n - depth z : ℕ) : ℝ) * (depth z : ℝ) +
        (depth z : ℝ) * ((n - depth z : ℕ) : ℝ) ≠ 0 :=
      (add_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))).ne'
    rw [hb_eq, ha_eq] at hpf hpb
    constructor <;> [rw [hpf]; rw [hpb]] <;> field_simp [hnz, hnnz, hden_ne] <;> ring
  · rw [aoar_sum_embedLeaf_eq_sum_depth_n (fun z ↦
      (balStationary piRef (idealValue piRef tau) g).real {z})]
    have hstat_z : ∀ z ∈ Finset.univ.filter (fun z : MaskedState n V ↦ depth z = n),
        (balStationary piRef (idealValue piRef tau) g).real {z} =
          ((n : ℝ) * tiltedMass piRef tau z) / (2 * (n : ℝ) ^ 2 * normConst piRef tau) :=
      fun z hz ↦ by
        rw [hstat htot_pos z, htot_eq, (Finset.mem_filter.mp hz).2]
        simp [balLayerCoeff_def, hn.ne', hg_formula n hn le_rfl]
    rw [Finset.sum_congr rfl hstat_z, ← Finset.sum_div, ← Finset.mul_sum,
      sum_depth_eq_tiltedMass, Nat.choose_self, Nat.cast_one, one_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hZ.ne']

end BalancedAOAR


end Papers.arxiv_2606_28301
