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

public import Papers.arxiv_2606_28301.GeometricMixing
public import Papers.arxiv_2606_28301.BalancedMDM
public import Papers.arxiv_2606_28301.MomentumErgodicity
public import Papers.arxiv_2606_28301.MainMomentumHitting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Momentum Stationarity, Irreducibility, and Concrete Erratum E2 Witnesses

Concrete momentum specializations for balanced AOAR-VGB (`thm:flow_cancelled_stationary`),
geometric balanced AOAR-VGB (`thm:bg_aoar_momentum_stationarity`), balanced and geometric parallel
MDM-VGB (`thm:generic_mdm_momentum_stationarity`), and the main AOAR-VGB-Momentum stationarity and
ergodicity theorem (`thm:main_momentum_stationarity`) with repaired parameter range `0 < χ ≤ 1`
and `2 ≤ n` plus concrete `bgMoveKernel` Erratum E2 disproof witnesses at `χ = 0` (`n = 2`) and
`n = 1` (`χ = 1`).

## Source correspondence

From `arXiv:2606.28301v1`:
- `main/main_results.tex`: `\label{thm:main_momentum_stationarity}` (repaired + Erratum E2
  `bgMoveKernel` counterexamples).
- `appendix/momentum_balanced_aoar_vgb.tex`: `\label{prop:flow_cancelled_markov}`,
  `\label{thm:flow_cancelled_stationary}`, `\label{def:bg_aoar_momentum_kernel}`,
  `\label{thm:bg_aoar_momentum_stationarity}`.
- `appendix/balanced_parallel_mdms.tex`: `\label{def:generic_mdm_flow_cancelled_kernel}`,
  `\label{prop:generic_mdm_momentum_markov}`, `\label{thm:generic_mdm_momentum_stationarity}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### Private Conductance-Kernel and Leaf-Law Bridges -/

section Helpers

private lemma sum_embedLeaf_eq_real_isLeaf {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (μ : Measure (MaskedState n V)) [IsFiniteMeasure μ] :
    (∑ y : LeafSeq n V, μ.real {embedLeaf y}) = μ.real {z : MaskedState n V | isLeaf z} := by
  rw [aoar_sum_embedLeaf_eq_sum_depth_n (fun z ↦ μ.real {z}),
    MeasureTheory.sum_measureReal_singleton]
  congr 1; ext z; simp [depth_eq_iff_isLeaf]

private lemma hstep_of_conductanceKernel {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (hdepth : ∀ z u, 0 < (c z u : ℝ) → depth z < depth u ∨ depth u < depth z)
    (z : MaskedState n V) :
    fwdMass (ProbabilityTheory.conductanceKernel c) z +
      bwdMass (ProbabilityTheory.conductanceKernel c) z = 0 ∨
      ∀ u, 0 < (ProbabilityTheory.conductanceKernel c z).real {u} →
        depth z < depth u ∨ depth u < depth z := by
  by_cases hv : ProbabilityTheory.vertexConductance c z = 0
  · left
    have hKz : ProbabilityTheory.conductanceKernel c z = Measure.dirac z :=
      ProbabilityTheory.conductanceKernel_apply_of_eq_zero hv
    have hz0 : ∀ (p : MaskedState n V → Prop) [DecidablePred p], ¬ p z →
        ∑ u : MaskedState n V with p u,
          (ProbabilityTheory.conductanceKernel c z).real {u} = 0 :=
      fun p _ hpz ↦ Finset.sum_eq_zero fun u hu ↦ by
        have huz : u ≠ z := fun h ↦ hpz (h ▸ (Finset.mem_filter.mp hu).2)
        rw [hKz, Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton u),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr huz.symm), ENNReal.toReal_zero]
    rw [fwdMass_def, bwdMass_def, hz0 (fun u ↦ depth z < depth u) (lt_irrefl _),
      hz0 (fun u ↦ depth u < depth z) (lt_irrefl _), zero_add]
  · right
    have hv_pos : 0 < ProbabilityTheory.vertexConductance c z :=
      lt_of_le_of_ne (ProbabilityTheory.vertexConductance_nonneg c z) (Ne.symm hv)
    intro u hu
    rw [ProbabilityTheory.conductanceKernel_real_singleton_of_pos hv_pos u] at hu
    exact hdepth z u ((div_pos_iff_of_pos_right hv_pos).mp hu)

private lemma hstep_of_aoar_conductanceKernel {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef : LeafSeq n V → ℝ) {c : MaskedState n V → MaskedState n V → ℝ≥0}
    (hc0 : ∀ z u, ¬ aoarAdj piRef z u → c z u = 0)
    (z : MaskedState n V) :
    fwdMass (ProbabilityTheory.conductanceKernel c) z +
      bwdMass (ProbabilityTheory.conductanceKernel c) z = 0 ∨
      ∀ u, 0 < (ProbabilityTheory.conductanceKernel c z).real {u} →
        depth z < depth u ∨ depth u < depth z :=
  hstep_of_conductanceKernel (fun z u hpos ↦ by
    have hadj : aoarAdj piRef z u := by
      by_contra hnadj; rw [hc0 z u hnadj, NNReal.coe_zero] at hpos; exact lt_irrefl _ hpos
    exact (aoarAdj_depth_cases hadj).imp (fun h ↦ by omega) (fun h ↦ by omega)) z

private lemma mdmEdge_hdepth {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ} (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    (vHat : MaskedState n V → ℝ) (lam : ℝ) (z u : MaskedState n V)
    (hcu : 0 < (bgMdmEdgeWeight piRef tau blockSizes vHat lam z u : ℝ)) :
    depth z < depth u ∨ depth u < depth z := by
  by_cases h1 : mdmBlockEdge blockSizes z u
  · exact Or.inl (depth_lt_of_mdmBlockEdge hpos h1)
  · by_cases h2 : mdmBlockEdge blockSizes u z
    · exact Or.inr (depth_lt_of_mdmBlockEdge hpos h2)
    · rw [bgMdmEdgeWeight_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h2), max_self, NNReal.coe_zero] at hcu
      exact absurd hcu (lt_irrefl _)

private lemma momentum_stationarity_bundle {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] (μ : Measure (MaskedState n V)) [IsProbabilityMeasure μ]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (hrevK : K.IsReversible μ)
    (hlaw : ∀ y : LeafSeq n V,
      μ.real {embedLeaf y} / μ.real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y)
    (chi : ℝ) :
    let fcK := flowCancelledKernel K chi; let lμ := liftedMeasure μ
    IsMarkovKernel K ∧ IsMarkovKernel fcK ∧ IsProbabilityMeasure lμ ∧ fcK.Invariant lμ ∧
      lμ.map Prod.fst = μ ∧ ∀ y : LeafSeq n V, (lμ.map Prod.fst).real {embedLeaf y} /
        (lμ.map Prod.fst).real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y :=
  ⟨inferInstance, isMarkovKernel_flowCancelledKernel K hstep chi, inferInstance,
    invariant_liftedMeasure_flowCancelledKernel K hstep μ hrevK chi, map_fst_liftedMeasure μ,
    leafCond_map_fst_liftedMeasure μ piRef tau hlaw⟩

end Helpers

/-! ### Concrete Momentum Stationarity Specializations (`thm:flow_cancelled_stationary`,
`thm:bg_aoar_momentum_stationarity`, `thm:generic_mdm_momentum_stationarity`) -/

section ConcreteStationarity

/-- **Proposition (`prop:flow_cancelled_markov`) & Theorem (`thm:flow_cancelled_stationary`)**:
the flow-cancelled momentum lift of balanced AOAR-VGB (`balMoveKernel`) is a Markov kernel
preserving `liftedMeasure μ_BAL`, whose state marginal is `μ_BAL` and whose leaf-conditioned
marginal is `tiltedTarget piRef tau`. -/
theorem bal_aoar_momentum_stationarity {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau)
    {beta alpha : ℕ → ℝ} {g₁ : ℝ} (hg₁ : 0 < g₁)
    (hbeta : ∀ k, k < n → 0 < beta k) (halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k) (chi : ℝ) :
    let g := balDepthWeight beta alpha g₁
    let K := balMoveKernel piRef vHat beta alpha
    let μ := balStationary piRef vHat g
    let fcK := flowCancelledKernel K chi; let lμ := liftedMeasure μ
    IsMarkovKernel K ∧ IsMarkovKernel fcK ∧ IsProbabilityMeasure lμ ∧ fcK.Invariant lμ ∧
      lμ.map Prod.fst = μ ∧ ∀ y : LeafSeq n V, (lμ.map Prod.fst).real {embedLeaf y} /
        (lμ.map Prod.fst).real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y := by
  intro g K μ
  obtain ⟨_, hmove, _, hprob, hrev, _, hlaw⟩ :=
    balanced_weighted_graph hpi hv hanc hn hZ hg₁ hbeta halpha (γ := 0) le_rfl
  have hrevK : K.IsReversible μ := by
    dsimp only [K, μ]
    rw [← Kernel.lazyKernel_zero (κ := balMoveKernel piRef vHat beta alpha),
      ← zero_div (1 + 0), ← balLazyKernel_def]
    exact hrev
  have hMK : IsMarkovKernel K := by dsimp only [K]; rw [hmove]; infer_instance
  have hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := fun z ↦ by
    dsimp only [K]; rw [hmove]
    exact hstep_of_aoar_conductanceKernel piRef
      (fun z u h ↦ by rw [balEdgeWeight_def]; simp [h]) z
  exact momentum_stationarity_bundle K μ hstep hrevK
    (fun y ↦ by rw [← sum_embedLeaf_eq_real_isLeaf]; exact hlaw y) chi

/-- **Definition (`def:bg_aoar_momentum_kernel`) & Theorem (`thm:bg_aoar_momentum_stationarity`)**:
the flow-cancelled momentum lift of geometric balanced AOAR-VGB (`bgMoveKernel`) is a Markov kernel
preserving `liftedMeasure μ_BG`, whose state marginal is `μ_BG` and whose leaf-conditioned
marginal is `tiltedTarget piRef tau`. -/
theorem bg_aoar_momentum_stationarity {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hn : 0 < n) (hZ : 0 < normConst piRef tau) {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 < s k)
    (lam chi : ℝ) :
    let K := bgMoveKernel piRef tau vHat s lam
    let μ := bgStationary piRef tau vHat s lam
    let fcK := flowCancelledKernel K chi; let lμ := liftedMeasure μ
    IsMarkovKernel K ∧ IsMarkovKernel fcK ∧ IsProbabilityMeasure lμ ∧ fcK.Invariant lμ ∧
      lμ.map Prod.fst = μ ∧ ∀ y : LeafSeq n V, (lμ.map Prod.fst).real {embedLeaf y} /
        (lμ.map Prod.fst).real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y := by
  intro K μ
  obtain ⟨_, hmove, _, hprob, hrev, _, hlaw⟩ :=
    bg_aoar_stationarity hpi htau hv hn hZ hs lam (γ := 0) le_rfl
  have hrevK : K.IsReversible μ := by
    dsimp only [K, μ]
    rw [← Kernel.lazyKernel_zero (κ := bgMoveKernel piRef tau vHat s lam),
      ← zero_div (1 + 0), ← bgLazyKernel_def]
    exact hrev
  have hMK : IsMarkovKernel K := by dsimp only [K]; rw [hmove]; infer_instance
  have hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := fun z ↦ by
    dsimp only [K]; rw [hmove]
    exact hstep_of_aoar_conductanceKernel piRef
      (fun z u h ↦ by rw [bgEdgeWeight_def]; simp [h]) z
  exact momentum_stationarity_bundle K μ hstep hrevK
    (fun y ↦ by rw [← sum_embedLeaf_eq_real_isLeaf]; exact hlaw y) chi

/-- **Proposition (`prop:generic_mdm_momentum_markov`) & Theorem
(`thm:generic_mdm_momentum_stationarity`)**, geometric `BGM` base kernel: `flowCancelledKernel`
of `bgMdmMoveKernel` is a Markov kernel preserving `liftedMeasure (bgMdmStationary ...)` with exact
leaf-conditioned marginal `tiltedTarget piRef tau`. -/
theorem bg_mdm_momentum_stationarity {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) (lam chi : ℝ) :
    let K := bgMdmMoveKernel piRef blockSizes vHat lam
    let μ := bgMdmStationary piRef tau blockSizes vHat lam
    let fcK := flowCancelledKernel K chi; let lμ := liftedMeasure μ
    IsMarkovKernel K ∧ IsMarkovKernel fcK ∧ IsProbabilityMeasure lμ ∧ fcK.Invariant lμ ∧
      lμ.map Prod.fst = μ ∧ ∀ y : LeafSeq n V, (lμ.map Prod.fst).real {embedLeaf y} /
        (lμ.map Prod.fst).real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y := by
  intro K μ
  obtain ⟨_, hmove, _, hprob, hrev, _, _, _, hlaw⟩ :=
    bg_mdm_stationarity hn h1 hpos hpi htau hv hleaf hZ lam (γ := 0) le_rfl
  have hrevK : K.IsReversible μ := by rwa [bgMdmLazyKernel_zero] at hrev
  have hMK : IsMarkovKernel K := isMarkovKernel_bgMdmMoveKernel hpos hpi hv lam
  have hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := by
    dsimp only [K]; rw [hmove]; exact hstep_of_conductanceKernel (mdmEdge_hdepth hpos vHat lam)
  exact momentum_stationarity_bundle K μ hstep hrevK hlaw chi

/-- **Proposition (`prop:generic_mdm_momentum_markov`) & Theorem
(`thm:generic_mdm_momentum_stationarity`)**, balanced `MDM` (`λ = 0`) base kernel:
`flowCancelledKernel` of `mdmMoveKernel` is a Markov kernel preserving
`liftedMeasure (mdmStationary ...)` with exact leaf-conditioned marginal
`tiltedTarget piRef tau`. -/
theorem bal_mdm_momentum_stationarity {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hn : 0 < n) (h1 : 1 ∈ blockSizes) (hpos : ∀ r ∈ blockSizes, 1 ≤ r)
    {vHat : MaskedState n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hv : ∀ z, 0 ≤ vHat z) (hleaf : ∀ y, vHat (embedLeaf y) = tau y)
    (hZ : 0 < normConst piRef tau) (chi : ℝ) :
    let K := mdmMoveKernel piRef blockSizes vHat
    let μ := mdmStationary piRef tau blockSizes vHat
    let fcK := flowCancelledKernel K chi; let lμ := liftedMeasure μ
    IsMarkovKernel K ∧ IsMarkovKernel fcK ∧ IsProbabilityMeasure lμ ∧ fcK.Invariant lμ ∧
      lμ.map Prod.fst = μ ∧ ∀ y : LeafSeq n V, (lμ.map Prod.fst).real {embedLeaf y} /
        (lμ.map Prod.fst).real {z : MaskedState n V | isLeaf z} = tiltedTarget piRef tau y := by
  intro K μ
  dsimp only [K, μ]
  rw [mdmMoveKernel_def, mdmStationary_def]
  exact bg_mdm_momentum_stationarity hn h1 hpos hpi htau hv hleaf hZ 0 chi

end ConcreteStationarity

/-! ### Main Momentum Stationarity Theorem (`thm:main_momentum_stationarity`) & Erratum E2 -/

section MainMomentumStationarity

private lemma bgEdgeWeight_pos_of_adj_of_mem_posSupport {n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 < s k)
    (lam : ℝ) {p d : MaskedState n V} (hadj : aoarAdj piRef p d) (hlt : depth p < depth d)
    (hd : d ∈ posSupport piRef tau) :
    0 < (bgEdgeWeight piRef tau vHat s lam p d : ℝ) := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hk_pos : 0 < kappa := by linarith [hacc'.1]
  have hp : p ∈ posSupport piRef tau := by
    rcases (aoarAdj_def _ _ _).mp hadj with ⟨_, _, ⟨j, hj, a, rfl⟩ | ⟨i, hi, a, hpd⟩⟩
    · exact (remaskSite_revealSite_of_notMem hj a) ▸ remaskSite_mem_posSupport hpi htau hd j
    · have := congrArg depth hpd; rw [depth_revealSite_of_notMem hi a] at this; omega
  have hdn : depth d ≤ n := depth_le d
  have hdp : depth p < n := by omega
  have hn_pos : 0 < n := by omega
  have hpr : p ∈ reachableStates piRef := (mem_posSupport_iff.mp hp).1
  have hUd : 0 < tiltedMass piRef tau d := (mem_posSupport_iff.mp hd).2
  have hPd : 0 < pluggedTiltedMass piRef vHat d :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hUd)
      (isKappaAccurate_pluggedTiltedMass hpi htau hacc d).1
  have hnl_p : ¬ isLeaf p := not_isLeaf_iff_depth_lt.mpr hdp
  have hVp : 0 < idealValue piRef tau p :=
    (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hpr)).mpr
      (mem_posSupport_iff.mp hp).2
  have hvp_pos : 0 < vHat p :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hVp) (hacc'.2.1 p hpr hnl_p).1
  have hval_pos : 0 < if isLeaf d then s (n - 1) * tiltedMass piRef tau d
      else s (depth p) * pluggedTiltedMass piRef vHat d * vHat p ^ lam := by
    split_ifs
    · exact mul_pos (hs (n - 1) (by omega)) hUd
    · exact mul_pos (mul_pos (hs (depth p) hdp) hPd) (Real.rpow_pos_of_pos hvp_pos lam)
  rw [bgEdgeWeight_def]; simp only [hadj, hlt, ↓reduceIte]
  rw [Real.coe_toNNReal _ hval_pos.le]; exact hval_pos

private lemma exists_child_mem_posSupport {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) {j : Fin n} (hj : j ∉ revealedSet z) :
    ∃ a : V, revealSite z j a ∈ posSupport piRef tau := by
  have hsum : ∑ a : V, tiltedMass piRef tau (revealSite z j a) = tiltedMass piRef tau z :=
    aoar_partition_tiltedMass piRef tau hj
  have hUz : 0 < tiltedMass piRef tau z := (mem_posSupport_iff.mp hz).2
  obtain ⟨a, _, ha_pos⟩ : ∃ a ∈ (Finset.univ : Finset V),
      0 < tiltedMass piRef tau (revealSite z j a) := by
    by_contra hnone; push Not at hnone
    have : tiltedMass piRef tau z ≤ 0 := hsum ▸ Finset.sum_nonpos hnone
    linarith
  have har : revealSite z j a ∈ reachableStates piRef := by
    rw [mem_reachableStates_iff]
    by_contra hM
    have hM0 : refMass piRef (revealSite z j a) = 0 :=
      le_antisymm (not_lt.mp hM) (refMass_nonneg hpi _)
    rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul] at ha_pos; linarith
  exact ⟨a, mem_posSupport_iff.mpr ⟨har, ha_pos⟩⟩

private lemma bg_aoar_ergodic_setup {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n)
    {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 < s k) (lam : ℝ)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    let S := posSupportFinset piRef tau
    let K := bgMoveKernel piRef tau vHat s lam
    let μ := bgStationary piRef tau vHat s lam
    IsMarkovKernel K ∧
      (∀ z, fwdMass K z + bwdMass K z = 0 ∨
        ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z) ∧
      (∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S) ∧
      (∀ z ∈ S, ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1) ∧
      (∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0) ∧
      μ (S : Set (MaskedState n V))ᶜ = 0 ∧
      K.IsReversible μ ∧
      Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi) ∧
      0 < μ.real {z : MaskedState n V | isLeaf z} ∧
      (∀ y : LeafSeq n V,
        μ.real {embedLeaf y} / μ.real {z : MaskedState n V | isLeaf z} =
          tiltedTarget piRef tau y) := by
  intro S K μ
  let c := bgEdgeWeight piRef tau vHat s lam
  obtain ⟨hc, hmove, hlazy, hprob, hrev, _, hlaw⟩ :=
    bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc) hn hZ hs lam
      (γ := 0) le_rfl
  have _ : IsProbabilityMeasure μ := hprob
  have hMK : IsMarkovKernel K := by dsimp only [K]; rw [hmove]; infer_instance
  have hrevK : K.IsReversible μ := by
    dsimp only [K, μ]
    rw [← Kernel.lazyKernel_zero (κ := bgMoveKernel piRef tau vHat s lam),
      ← zero_div (1 + 0), ← bgLazyKernel_def]
    exact hrev
  have hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := fun z ↦ by
    dsimp only [K]; rw [hmove]
    exact hstep_of_aoar_conductanceKernel piRef
      (fun z u h ↦ by rw [bgEdgeWeight_def]; simp [h]) z
  have hdeg_pos : ∀ z ∈ S, 0 < ProbabilityTheory.vertexConductance c z := fun z hz ↦
    bgWeightedDegree_pos_of_mem_posSupport hpi htau hacc hs lam hn (mem_posSupportFinset_iff.mp hz)
  have htot_pos : 0 < ProbabilityTheory.totalConductance c :=
    lt_of_lt_of_le
      (hdeg_pos _ (mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)))
      (ProbabilityTheory.vertexConductance_le_totalConductance c _)
  have hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S := fun z hz u hu ↦ by
    have hv := hdeg_pos z hz
    dsimp only [K] at hu
    rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos hv u] at hu
    have hcu : 0 < (c z u : ℝ) := (div_pos_iff_of_pos_right hv).mp hu
    by_contra huS
    have h0 := bgEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc s lam
      (mt mem_posSupportFinset_iff.mpr huS) z
    change 0 < (bgEdgeWeight piRef tau vHat s lam z u : ℝ) at hcu
    rw [hc.symm z u, h0, NNReal.coe_zero] at hcu
    exact lt_irrefl _ hcu
  have hunit : ∀ z ∈ S, ∀ u,
      0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1 := fun z hz u hu ↦ by
    have hv := hdeg_pos z hz
    dsimp only [K] at hu
    rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos hv u] at hu
    have hcu : 0 < (c z u : ℝ) := (div_pos_iff_of_pos_right hv).mp hu
    have hadj : aoarAdj piRef z u := by
      by_contra hnadj; simp [c, bgEdgeWeight_def, hnadj] at hcu
    exact aoarAdj_depth_cases hadj
  have hact : ∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0 := fun z hz ↦ by
    have hstep_z : ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := by
      intro u hu; exact (hunit z hz u hu).imp (fun h ↦ by omega) (fun h ↦ by omega)
    rw [fwdMass_add_bwdMass_eq_one K hstep_z]; exact one_ne_zero
  have hμ_pos : ∀ w ∈ S, 0 < μ.real {w} := fun w hw ↦ by
    change 0 < (bgStationary piRef tau vHat s lam).real {w}
    rw [bgStationary_def, conductance_stationary_real_singleton htot_pos w]
    exact div_pos (hdeg_pos w hw) htot_pos
  have hsupp : μ (S : Set (MaskedState n V))ᶜ = 0 := by
    rw [measure_null_iff_singleton (Set.to_countable _)]
    intro z hzS
    have hz_pos : z ∉ posSupport piRef tau := fun h ↦ hzS (mem_posSupportFinset_iff.mpr h)
    have hdeg0 : ProbabilityTheory.vertexConductance c z = 0 := by
      rw [ProbabilityTheory.vertexConductance_def]
      exact Finset.sum_eq_zero fun u _ ↦ by
        change (bgEdgeWeight piRef tau vHat s lam z u : ℝ) = 0
        rw [bgEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc s lam hz_pos u, NNReal.coe_zero]
    rw [show μ = (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c from bgStationary_def _ _ _ _ _,
      smul_apply, smul_eq_mul, ProbabilityTheory.conductanceMeasure_singleton, hdeg0,
      ENNReal.ofReal_zero, mul_zero]
  have hfwd_root : ∀ z ∈ S, ReachFwd S K (rootState n V) z := fun z hz ↦ by
    have hind : ∀ k : ℕ, ∀ w ∈ S, depth w = k → ReachFwd S K (rootState n V) w := by
      intro k; induction k with
      | zero =>
        intro w _ hdw; rw [depth_eq_zero_iff.mp hdw, ReachFwd_def S K]
      | succ m ih =>
        intro w hwS hdw
        have hne_empty : (revealedSet w).Nonempty :=
          Finset.card_pos.mp (by rw [← depth_def, hdw]; omega)
        obtain ⟨i, hi⟩ := hne_empty
        let p := remaskSite w i
        have hp_pos : p ∈ posSupport piRef tau :=
          remaskSite_mem_posSupport hpi htau (mem_posSupportFinset_iff.mp hwS) i
        have hpS : p ∈ S := mem_posSupportFinset_iff.mpr hp_pos
        have hdp : depth p = m := by
          dsimp only [p]; have := depth_remaskSite_of_mem hi; omega
        have hreach_p := ih p hpS hdp
        obtain ⟨a, _, haw⟩ := revealSite_remaskSite_of_mem hi
        have hadj : aoarAdj piRef p w := (aoarAdj_def _ _ _).mpr
          ⟨(mem_posSupport_iff.mp hp_pos).1,
            (mem_posSupport_iff.mp (mem_posSupportFinset_iff.mp hwS)).1,
            Or.inl ⟨i, by simp [p], a, haw.symm⟩⟩
        have hlt : depth p < depth w := by omega
        have hce := bgEdgeWeight_pos_of_adj_of_mem_posSupport hpi htau hacc hs lam hadj hlt
          (mem_posSupportFinset_iff.mp hwS)
        have hKw : 0 < (K p).real {w} := by
          dsimp only [K]
          rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos (hdeg_pos p hpS) w]
          exact div_pos hce (hdeg_pos p hpS)
        rw [ReachFwd_def S K] at hreach_p ⊢
        exact Relation.ReflTransGen.tail hreach_p
          ((CanMoveFwd_def S K p w).mpr ⟨hwS, hlt, hKw⟩)
    exact hind (depth z) z hz rfl
  have hfwd_leaf : ∀ z ∈ S, ∃ y ∈ S, isLeaf y ∧ ReachFwd S K z y := fun z hz ↦ by
    have hind : ∀ m : ℕ, ∀ w ∈ S, n - depth w = m →
        ∃ y ∈ S, isLeaf y ∧ ReachFwd S K w y := by
      intro m; induction m with
      | zero =>
        intro w hwS hm
        refine ⟨w, hwS, depth_eq_iff_isLeaf.mp (by have := depth_le w; omega), ?_⟩
        rw [ReachFwd_def S K]
      | succ m ih =>
        intro w hwS hm
        have hnotL : ¬ isLeaf w := not_isLeaf_iff_depth_lt.mpr (by have := depth_le w; omega)
        have hj_ex : ∃ j : Fin n, j ∉ revealedSet w := by
          by_contra hnone; push Not at hnone
          have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hnone)
          rw [Finset.card_univ, Fintype.card_fin, ← depth_def] at hc
          have := depth_le w; omega
        obtain ⟨j, hj⟩ := hj_ex
        obtain ⟨a, ha_pos⟩ :=
          exists_child_mem_posSupport hpi htau (mem_posSupportFinset_iff.mp hwS) hj
        let d := revealSite w j a
        have hdS : d ∈ S := mem_posSupportFinset_iff.mpr ha_pos
        have hdd : depth d = depth w + 1 := depth_revealSite_of_notMem hj a
        have hadj : aoarAdj piRef w d := (aoarAdj_def _ _ _).mpr
          ⟨(mem_posSupport_iff.mp (mem_posSupportFinset_iff.mp hwS)).1,
            (mem_posSupport_iff.mp ha_pos).1, Or.inl ⟨j, hj, a, rfl⟩⟩
        have hce := bgEdgeWeight_pos_of_adj_of_mem_posSupport hpi htau hacc hs lam hadj
          (by omega) ha_pos
        have hKd : 0 < (K w).real {d} := by
          dsimp only [K]
          rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos (hdeg_pos w hwS) d]
          exact div_pos hce (hdeg_pos w hwS)
        obtain ⟨y, hyS, hyL, hreach⟩ := ih d hdS (by omega)
        rw [ReachFwd_def S K] at hreach
        refine ⟨y, hyS, hyL, ?_⟩
        rw [ReachFwd_def S K]
        exact Relation.ReflTransGen.head ((CanMoveFwd_def S K w d).mpr ⟨hdS, by omega, hKd⟩) hreach
    exact hind (n - depth z) z hz rfl
  have hirr : Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi) :=
    isIrreducible_flowCancelledSubtypeKernel_of_reversible S K hstep μ hrevK hμ_pos hchi0 hchi1
      (mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ))
      (hact _ (mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)))
      (fun y hyS _ ↦ hact y hyS) hfwd_root hfwd_leaf
  have hleaf_pos : 0 < μ.real {z : MaskedState n V | isLeaf z} := by
    obtain ⟨y, _, hypos⟩ : ∃ y ∈ (Finset.univ : Finset (LeafSeq n V)), 0 < piRef y * tau y := by
      by_contra hnone; push Not at hnone
      have : normConst piRef tau ≤ 0 := normConst_def piRef tau ▸ Finset.sum_nonpos hnone
      linarith
    have hpiy : 0 < piRef y := by
      by_contra hle
      have h0 : piRef y = 0 := le_antisymm (not_lt.mp hle) (hpi y)
      rw [h0, zero_mul] at hypos; exact lt_irrefl _ hypos
    have hyS : embedLeaf y ∈ S := mem_posSupportFinset_iff.mpr (mem_posSupport_iff.mpr
      ⟨mem_reachableStates_iff.mpr (by simpa [refMass_embedLeaf] using hpiy),
        by simpa [tiltedMass_embedLeaf] using hypos⟩)
    exact lt_of_lt_of_le (hμ_pos _ hyS)
      (measureReal_mono (Set.singleton_subset_iff.mpr (isLeaf_embedLeaf y)))
  have hlaw' : ∀ y : LeafSeq n V,
      μ.real {embedLeaf y} / μ.real {z : MaskedState n V | isLeaf z} =
        tiltedTarget piRef tau y := by
    intro y; rw [← sum_embedLeaf_eq_real_isLeaf]; exact hlaw y
  exact ⟨hMK, hstep, hclosed, hunit, hact, hsupp, hrevK, hirr, hleaf_pos, hlaw'⟩

/-- **Theorem (`thm:main_momentum_stationarity`, `main/main_results.tex:223-239`, repaired)**:
for `K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) lam`, its subtype restriction
`subK := flowCancelledSubtypeKernel (posSupportFinset piRef tau) K chi`:
1. is Markov, `Measure.count`-irreducible, and unichain for all `0 ≤ χ ≤ 1` and `1 ≤ n`, with
   unique stationary probability measure `stat = (liftedMeasure μ_BG).comap Subtype.val`, whose
   state marginal is `μ_BG` and whose leaf-conditioned marginal is `tiltedTarget piRef tau`;
2. (Erratum E2 repair) when `0 < χ ≤ 1` and `2 ≤ n`, `subK` is aperiodic and converges in total
   variation to `stat` from every initial distribution `ν`. -/
theorem main_momentum_stationarity {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) (lam : ℝ)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    let s : ℕ → ℝ := fun k ↦ sCoeff n k 1
    let S := posSupportFinset piRef tau
    let K := bgMoveKernel piRef tau vHat s lam
    let μ := bgStationary piRef tau vHat s lam
    let subK := flowCancelledSubtypeKernel S K chi
    let stat : Measure (liftedSet S) := (liftedMeasure μ).comap Subtype.val
    IsMarkovKernel K ∧ IsMarkovKernel subK ∧
      Kernel.IsIrreducible Measure.count subK ∧ subK.IsUnichain ∧
      IsProbabilityMeasure stat ∧ subK.Invariant stat ∧
      (∀ ν : Measure (liftedSet S), IsProbabilityMeasure ν → subK.Invariant ν → ν = stat) ∧
      (liftedMeasure μ).map Prod.fst = μ ∧
      (∀ y : LeafSeq n V,
        ((liftedMeasure μ).map Prod.fst).real {embedLeaf y} /
          ((liftedMeasure μ).map Prod.fst).real {z : MaskedState n V | isLeaf z} =
          tiltedTarget piRef tau y) ∧
      (0 < chi → 2 ≤ n → subK.IsAperiodic ∧
        ∀ (ν : Measure (liftedSet S)), IsProbabilityMeasure ν →
          Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ ν) stat) atTop (𝓝 0)) := by
  intro s S K μ subK stat
  have hs : ∀ k, k < n → 0 < s k := fun k hk ↦ sCoeff_pos (n := n) (k := k) (r := 1) (by omega)
  obtain ⟨_, hstep, hclosed, _, _, hsupp, hrev, hirr, _, hlaw'⟩ :=
    bg_aoar_ergodic_setup hpi htau hZ hacc hn hs lam hchi0 hchi1
  have hbg0 := bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc) hn hZ hs lam
    (γ := 0) le_rfl
  have _ : IsProbabilityMeasure μ := hbg0.2.2.2.1
  have hMK : IsMarkovKernel K := by dsimp only [K]; rw [hbg0.2.1]; infer_instance
  have hsubMK := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed chi
  have hroot : rootState n V ∈ S :=
    mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)
  have hU := isUnichain_flowCancelledSubtypeKernel S K chi hroot hirr
  have hst := stationary_flowCancelledSubtypeKernel_eq S K hstep hclosed μ hsupp hrev chi hroot hirr
  refine ⟨hMK, hsubMK, hirr, hU, hst.1, hst.2.1, hst.2.2.2, map_fst_liftedMeasure μ,
    leafCond_map_fst_liftedMeasure μ piRef tau hlaw', fun hchi_pos hn2 ↦ ?_⟩
  have hint : ∃ z ∈ S, 0 < fwdMass K z ∧ 0 < bwdMass K z := by
    have hmove : K = ProbabilityTheory.conductanceKernel (bgEdgeWeight piRef tau vHat s lam) :=
      hbg0.2.1
    let c := bgEdgeWeight piRef tau vHat s lam
    have hdeg_pos : ∀ z ∈ S, 0 < ProbabilityTheory.vertexConductance c z := fun z hz ↦
      bgWeightedDegree_pos_of_mem_posSupport hpi htau hacc hs lam hn
        (mem_posSupportFinset_iff.mp hz)
    let j₀ : Fin n := ⟨0, hn⟩
    have hj₀ : j₀ ∉ revealedSet (rootState n V) := by simp
    obtain ⟨a₀, hz₁_pos⟩ := exists_child_mem_posSupport hpi htau
      (rootState_mem_posSupport hpi htau hZ) hj₀
    let z₁ := revealSite (rootState n V) j₀ a₀
    have hz₁S : z₁ ∈ S := mem_posSupportFinset_iff.mpr hz₁_pos
    have hdz₁ : depth z₁ = 1 := by rw [depth_revealSite_of_notMem hj₀ a₀, depth_rootState]
    have hnotL₁ : ¬ isLeaf z₁ := not_isLeaf_iff_depth_lt.mpr (by omega)
    have hj₁_ex : ∃ j₁ : Fin n, j₁ ∉ revealedSet z₁ := by
      by_contra hnone; push Not at hnone
      have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hnone)
      rw [Finset.card_univ, Fintype.card_fin, ← depth_def] at hc; omega
    obtain ⟨j₁, hj₁⟩ := hj₁_ex
    obtain ⟨a₁, hc₁_pos⟩ := exists_child_mem_posSupport hpi htau hz₁_pos hj₁
    let c₁ := revealSite z₁ j₁ a₁
    have hdc₁ : depth c₁ = 2 := by rw [depth_revealSite_of_notMem hj₁ a₁, hdz₁]
    have hadj01 : aoarAdj piRef (rootState n V) z₁ := (aoarAdj_def _ _ _).mpr
      ⟨(mem_posSupport_iff.mp (rootState_mem_posSupport hpi htau hZ)).1,
        (mem_posSupport_iff.mp hz₁_pos).1, Or.inl ⟨j₀, hj₀, a₀, rfl⟩⟩
    have hadj1c : aoarAdj piRef z₁ c₁ := (aoarAdj_def _ _ _).mpr
      ⟨(mem_posSupport_iff.mp hz₁_pos).1, (mem_posSupport_iff.mp hc₁_pos).1,
        Or.inl ⟨j₁, hj₁, a₁, rfl⟩⟩
    have hc01 : 0 < (c z₁ (rootState n V) : ℝ) := by
      dsimp only [c]
      rw [(isConductanceNetwork_bgEdgeWeight piRef tau vHat s lam).symm z₁ (rootState n V)]
      exact bgEdgeWeight_pos_of_adj_of_mem_posSupport hpi htau hacc hs lam hadj01
        (by rw [depth_rootState, hdz₁]; exact zero_lt_one) hz₁_pos
    have hc1c : 0 < (c z₁ c₁ : ℝ) :=
      bgEdgeWeight_pos_of_adj_of_mem_posSupport hpi htau hacc hs lam hadj1c
        (by rw [hdz₁, hdc₁]; exact one_lt_two) hc₁_pos
    have hKr : 0 < (K z₁).real {rootState n V} := by
      rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos (hdeg_pos z₁ hz₁S)]
      exact div_pos hc01 (hdeg_pos z₁ hz₁S)
    have hKc : 0 < (K z₁).real {c₁} := by
      rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos (hdeg_pos z₁ hz₁S)]
      exact div_pos hc1c (hdeg_pos z₁ hz₁S)
    refine ⟨z₁, hz₁S, ?_, ?_⟩
    · rw [fwdMass_def]
      exact lt_of_lt_of_le hKc (Finset.single_le_sum (a := c₁) (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    · rw [bwdMass_def]
      exact lt_of_lt_of_le hKr (Finset.single_le_sum (a := rootState n V)
        (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hdz₁, depth_rootState]; exact zero_lt_one⟩))
  exact ⟨isAperiodic_flowCancelledSubtypeKernel S K hchi_pos hchi1 hirr hint,
    fun ν _ ↦ tendsto_tvDist_flowCancelledSubtypeKernel S K hstep hclosed μ hsupp hrev
      hchi_pos hchi1 hroot hirr hint ν⟩

private lemma uniform_one_setup (n : ℕ) (_hn : 0 < n) :
    let piRef : LeafSeq n Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq n Bool) : ℝ))⁻¹
    let tau : LeafSeq n Bool → ℝ := fun _ ↦ 1
    let vHat := idealValue piRef tau
    (∀ y, 0 ≤ piRef y) ∧ (∀ y, 0 ≤ tau y) ∧ 0 < normConst piRef tau ∧
      isMainGeometricAOARRegular piRef tau vHat 1 1 1 := by
  intro piRef tau vHat
  have hcard : (0 : ℝ) < Fintype.card (LeafSeq n Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hpi_pos : ∀ y, 0 < piRef y := fun _ ↦ inv_pos.mpr hcard
  have hpi : ∀ y, 0 ≤ piRef y := fun y ↦ (hpi_pos y).le
  have htau : ∀ y, 0 ≤ tau y := fun _ ↦ zero_le_one
  have hsum : ∑ y : LeafSeq n Bool, piRef y = 1 := by simp [piRef]
  have hZ : 0 < normConst piRef tau := by simp only [normConst_def, tau, mul_one]; linarith
  have hacc : isKappaAccurate piRef tau vHat 1 :=
    (isKappaAccurate_def _ _ _ _).mpr ⟨le_rfl, fun _ _ _ ↦ by simp [vHat],
      isTerminalAnchored_idealValue hpi_pos⟩
  have hV_eq : ∀ z ∈ reachableStates piRef, vHat z = 1 := fun z hz ↦ by
    have hM := mem_reachableStates_iff.mp hz
    have hU : tiltedMass piRef tau z = refMass piRef z := by
      simp only [tiltedMass_def, refMass_def, tau, mul_one]
    dsimp [vHat]; rw [idealValue_eq_div hM.ne', hU, div_self hM.ne']
  have hgb : isGateBounded piRef tau vHat 1 1 :=
    (isGateBounded_def _ _ _ _ _).mpr ⟨zero_lt_one, le_rfl, le_rfl, fun z hz _ ↦ by
      rw [hV_eq z (posSupport_subset_reachableStates hz)]; exact ⟨le_rfl, le_rfl⟩⟩
  exact ⟨hpi, htau, hZ, (isMainGeometricAOARRegular_def _ _ _ _ _ _).mpr ⟨hacc, hgb⟩⟩

/-- **Concrete `bgMoveKernel` Erratum E2 witness (`n = 2, V = Bool, χ = 0, λ = 0`)**:
satisfying all hypotheses of `thm:main_momentum_stationarity` and `ass:main_geometric_aoar_regular`
(`κ = 1, m = 1, M = 1`), the subtype lift `subK` of `bgMoveKernel` is Markov, irreducible, and
unichain with equal-split invariant measure `stat`, yet is NOT aperiodic (`2 ∣ period`) and stays
at total-variation distance `≥ 1` from `stat` for all `t`. -/
theorem bgMoveKernel_n2_chi0_not_isAperiodic_and_tvDist_ge :
    let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
    let piRef : LeafSeq 2 Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq 2 Bool) : ℝ))⁻¹
    let tau : LeafSeq 2 Bool → ℝ := fun _ ↦ 1
    let vHat := idealValue piRef tau
    let S := posSupportFinset piRef tau
    let K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff 2 k 1) 0
    let μ := bgStationary piRef tau vHat (fun k ↦ sCoeff 2 k 1) 0
    let subK := flowCancelledSubtypeKernel S K 0
    let stat : Measure (liftedSet S) := (liftedMeasure μ).comap Subtype.val
    let x₀ : liftedSet S := ⟨(rootState 2 Bool, MomentumDir.down),
      mem_liftedSet_iff.mpr (mem_posSupportFinset_iff.mpr (rootState_mem_posSupport
        (fun _ ↦ by positivity) (fun _ ↦ zero_le_one) (by simp [normConst_def, piRef, tau])))⟩
    isMainGeometricAOARRegular piRef tau vHat 1 1 1 ∧
      IsMarkovKernel subK ∧ Kernel.IsIrreducible Measure.count subK ∧
      subK.IsUnichain ∧ subK.Invariant stat ∧ ¬ subK.IsAperiodic ∧
      (∀ t : ℕ, 1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) ∧
      ¬ Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) atTop (𝓝 0) := by
  intro _ _ piRef tau vHat S K μ subK stat x₀
  obtain ⟨hpi, htau, hZ, hreg⟩ := uniform_one_setup 2 (by norm_num)
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hs : ∀ k, k < 2 → 0 < sCoeff 2 k 1 :=
    fun k _ ↦ sCoeff_pos (n := 2) (k := k) (r := 1) (by omega)
  have hbg := bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc)
    (by norm_num) hZ hs 0 (γ := 0) le_rfl
  have _ : IsProbabilityMeasure μ := hbg.2.2.2.1
  obtain ⟨hMK, hstep, hclosed, hunit, hact, hsupp, hrevK, hirr, _, _⟩ :=
    bg_aoar_ergodic_setup hpi htau hZ hacc (by norm_num) hs 0 le_rfl zero_le_one
  have hsubMK := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed 0
  have hroot : rootState 2 Bool ∈ S :=
    mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)
  have hU := isUnichain_flowCancelledSubtypeKernel S K 0 hroot hirr
  have hst := stationary_flowCancelledSubtypeKernel_eq S K hstep hclosed μ hsupp hrevK 0 hroot hirr
  have hAp := not_isAperiodic_flowCancelledSubtypeKernel S K hunit le_rfl zero_le_one
    (Or.inl rfl) hact x₀
  have htv := tvDist_flowCancelledSubtypeKernel_ge_one S K hstep hclosed hunit μ hsupp le_rfl
    zero_le_one (Or.inl rfl) hact x₀
  exact ⟨hreg, hsubMK, hirr, hU, hst.2.1, hAp.2.2, htv.1, htv.2⟩

/-- **Concrete `bgMoveKernel` Erratum E2 witness (`n = 1, V = Bool, χ = 1, λ = 0`)**:
even under maximal flow cancellation `χ = 1`, at `n = 1` every state in `S` is either root
(`bwdMass = 0`) or leaf (`fwdMass = 0`), so the subtype lift `subK` of `bgMoveKernel` is Markov,
irreducible, and unichain with invariant `stat`, yet fails aperiodicity (`2 ∣ period`) and stays
at total-variation distance `≥ 1` from `stat` for all `t`. -/
theorem bgMoveKernel_n1_chi1_not_isAperiodic_and_tvDist_ge :
    let _ : MeasurableSpace (MaskedState 1 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 1 Bool) := ⟨fun _ ↦ trivial⟩
    let piRef : LeafSeq 1 Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq 1 Bool) : ℝ))⁻¹
    let tau : LeafSeq 1 Bool → ℝ := fun _ ↦ 1
    let vHat := idealValue piRef tau
    let S := posSupportFinset piRef tau
    let K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff 1 k 1) 0
    let μ := bgStationary piRef tau vHat (fun k ↦ sCoeff 1 k 1) 0
    let subK := flowCancelledSubtypeKernel S K 1
    let stat : Measure (liftedSet S) := (liftedMeasure μ).comap Subtype.val
    let x₀ : liftedSet S := ⟨(rootState 1 Bool, MomentumDir.down),
      mem_liftedSet_iff.mpr (mem_posSupportFinset_iff.mpr (rootState_mem_posSupport
        (fun _ ↦ by positivity) (fun _ ↦ zero_le_one) (by simp [normConst_def, piRef, tau])))⟩
    isMainGeometricAOARRegular piRef tau vHat 1 1 1 ∧
      IsMarkovKernel subK ∧ Kernel.IsIrreducible Measure.count subK ∧
      subK.IsUnichain ∧ subK.Invariant stat ∧ ¬ subK.IsAperiodic ∧
      (∀ t : ℕ, 1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) ∧
      ¬ Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) atTop (𝓝 0) := by
  intro _ _ piRef tau vHat S K μ subK stat x₀
  obtain ⟨hpi, htau, hZ, hreg⟩ := uniform_one_setup 1 Nat.zero_lt_one
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hs : ∀ k, k < 1 → 0 < sCoeff 1 k 1 :=
    fun k _ ↦ sCoeff_pos (n := 1) (k := k) (r := 1) (by omega)
  have hbg := bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc)
    Nat.zero_lt_one hZ hs 0 (γ := 0) le_rfl
  have _ : IsProbabilityMeasure μ := hbg.2.2.2.1
  obtain ⟨hMK, hstep, hclosed, hunit, hact, hsupp, hrevK, hirr, _, _⟩ :=
    bg_aoar_ergodic_setup hpi htau hZ hacc Nat.zero_lt_one hs 0 zero_le_one le_rfl
  have hsubMK := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed 1
  have hroot : rootState 1 Bool ∈ S :=
    mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)
  have hU := isUnichain_flowCancelledSubtypeKernel S K 1 hroot hirr
  have hst := stationary_flowCancelledSubtypeKernel_eq S K hstep hclosed μ hsupp hrevK 1 hroot hirr
  have hno_stay : (1 : ℝ) = 0 ∨ ∀ z ∈ S, fwdMass K z = 0 ∨ bwdMass K z = 0 := Or.inr fun z _ ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (depth_le z) with hz0 | hz1
    · exact Or.inr (by rw [depth_eq_zero_iff.mp hz0, bwdMass_rootState])
    · exact Or.inl (fwdMass_eq_zero_of_isLeaf _ (depth_eq_iff_isLeaf.mp hz1))
  have hAp := not_isAperiodic_flowCancelledSubtypeKernel S K hunit zero_le_one le_rfl
    hno_stay hact x₀
  have htv := tvDist_flowCancelledSubtypeKernel_ge_one S K hstep hclosed hunit μ hsupp zero_le_one
    le_rfl hno_stay hact x₀
  exact ⟨hreg, hsubMK, hirr, hU, hst.2.1, hAp.2.2, htv.1, htv.2⟩

/-- Joint non-vacuity of `main_momentum_stationarity` (repaired `0 < χ < 1, 2 ≤ n` ergodicity and
TV convergence under `isMainGeometricAOARRegular` with `1 < κ, 0 < m < 1 < M, 0 < λ`) and
`main_exact_leaf_law` (for multi-size parallel blocks `blockSizes = {1, 2}` at `λ = 1, γ = 1`). -/
theorem nonvacuity_main_momentum_and_mdm {n : ℕ} (hn : 2 ≤ n) :
    let _ : MeasurableSpace (MaskedState n Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState n Bool) := ⟨fun _ ↦ trivial⟩
    let piRef : LeafSeq n Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq n Bool) : ℝ))⁻¹
    let tau : LeafSeq n Bool → ℝ := fun y ↦ if y ⟨0, by omega⟩ = true then 2 else 1 / 2
    let vHat : MaskedState n Bool → ℝ := fun z ↦
      if isLeaf z then idealValue piRef tau z
      else (1 + 1 / (2 * (n : ℝ))) * idealValue piRef tau z
    let kappa : ℝ := 1 + 1 / (n : ℝ)
    let m : ℝ := 1 / 2
    let M : ℝ := 3
    let lam : ℝ := 1
    let chi : ℝ := 1 - 1 / (n : ℝ)
    let s : ℕ → ℝ := fun k ↦ sCoeff n k 1
    let S := posSupportFinset piRef tau
    let K := bgMoveKernel piRef tau vHat s lam
    let μ := bgStationary piRef tau vHat s lam
    let subK := flowCancelledSubtypeKernel S K chi
    let stat : Measure (liftedSet S) := (liftedMeasure μ).comap Subtype.val
    let blockSizes : Finset ℕ := {1, 2}
    (∀ y, 0 < piRef y) ∧ tau (fun _ ↦ true) ≠ tau (fun _ ↦ false) ∧
      vHat (rootState n Bool) ≠ idealValue piRef tau (rootState n Bool) ∧
      1 < kappa ∧ 0 < m ∧ m < 1 ∧ 1 < M ∧ 0 < lam ∧ 0 < chi ∧ chi < 1 ∧
      isMainGeometricAOARRegular piRef tau vHat kappa m M ∧
      IsMarkovKernel K ∧ IsMarkovKernel subK ∧
      Kernel.IsIrreducible Measure.count subK ∧ subK.IsUnichain ∧
      IsProbabilityMeasure stat ∧ subK.Invariant stat ∧
      (∀ ν : Measure (liftedSet S), IsProbabilityMeasure ν → subK.Invariant ν → ν = stat) ∧
      (∀ y : LeafSeq n Bool,
        ((liftedMeasure μ).map Prod.fst).real {embedLeaf y} /
          ((liftedMeasure μ).map Prod.fst).real {z : MaskedState n Bool | isLeaf z} =
          tiltedTarget piRef tau y) ∧
      subK.IsAperiodic ∧
      (∀ (ν : Measure (liftedSet S)), IsProbabilityMeasure ν →
        Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ ν) stat) atTop (𝓝 0)) ∧
      IsProbabilityMeasure (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (bgMdmLazyKernel piRef blockSizes vHat lam 1).Invariant
        (bgMdmStationary piRef tau blockSizes vHat lam) ∧
      (∀ y : LeafSeq n Bool,
        (bgMdmStationary piRef tau blockSizes vHat lam).real {embedLeaf y} /
          (bgMdmStationary piRef tau blockSizes vHat lam).real
            {z : MaskedState n Bool | isLeaf z} = tiltedTarget piRef tau y) := by
  intro _ _ piRef tau vHat kappa m M lam chi s S K μ subK stat blockSizes
  obtain ⟨hpi_pos, _, htau_pos, htau_ne, hv_root_ne, hZ, hk_gt1, hm0, hm1, h1M, hlam0, hreg,
    _, _, _⟩ := nonvacuity_main_geometric_aoar_mixing hn
  have hpi_nn : ∀ y, 0 ≤ piRef y := fun y ↦ (hpi_pos y).le
  have htau_nn : ∀ y, 0 ≤ tau y := fun y ↦ (htau_pos y).le
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_le_half : 1 / (n : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hn2_real
  have hchi_pos : 0 < chi := by dsimp [chi]; linarith
  have hchi_lt1 : chi < 1 := by dsimp [chi]; linarith [div_pos one_pos hn_pos]
  obtain ⟨hMK, hsubMK, hirr, hU, hP, hInv, hUniq, _, hlaw, hAper⟩ :=
    main_momentum_stationarity hpi_nn htau_nn hZ hacc (by omega) lam hchi_pos.le hchi_lt1.le
  obtain ⟨hAp, hTV⟩ := hAper hchi_pos hn
  have h1 : 1 ∈ blockSizes := by simp [blockSizes]
  have hpos : ∀ r ∈ blockSizes, 1 ≤ r := by
    intro r hr; simp only [blockSizes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> omega
  have hv_nn : ∀ z, 0 ≤ vHat z := fun z ↦ by
    dsimp only [vHat]; split_ifs
    · exact idealValue_nonneg hpi_nn htau_nn z
    · exact mul_nonneg (by positivity) (idealValue_nonneg hpi_nn htau_nn z)
  have hleaf : ∀ y, vHat (embedLeaf y) = tau y :=
    (isTerminalAnchored_def _ _).mp ((isKappaAccurate_def _ _ _ _).mp hacc).2.2
  obtain ⟨hmdmP, hmdmInv, _, hmdmLaw, _⟩ :=
    main_exact_leaf_law (by omega) h1 hpos hpi_nn htau_nn hv_nn hleaf hZ lam zero_le_one
  exact ⟨hpi_pos, htau_ne, hv_root_ne, hk_gt1, hm0, hm1, h1M, hlam0, hchi_pos, hchi_lt1, hreg,
    hMK, hsubMK, hirr, hU, hP, hInv, hUniq, hlaw, hAp, hTV, hmdmP, hmdmInv, hmdmLaw⟩

end MainMomentumStationarity

end Papers.arxiv_2606_28301
