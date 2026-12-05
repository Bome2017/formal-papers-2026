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

public import Papers.arxiv_2606_28301.BalancedMixing
public import Papers.arxiv_2606_28301.GeometricAOAR
public import Papers.arxiv_2606_28301.SpectralGapBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Balanced AOAR-VGB Mixing Guarantees

Formalization of bounded geometric verifiers (`ass:bg_gate_bounds`), mixing stability for
canonical geometric balanced AOAR-VGB (`thm:canonical_geometric_balanced_mixing`), and the main-text
guarantees (`ass:main_geometric_aoar_regular` repaired with unit bracket `0 < m ≤ 1 ≤ M`,
`thm:leaf mass probability`, `thm:main_aoar_sampler_guarantee`, and `cor:mixing time main`).

The Erratum E4 counterexamples showing that omitting `m ≤ 1 ≤ M` in
`ass:main_geometric_aoar_regular` invalidates `thm:leaf mass probability`,
`thm:main_aoar_sampler_guarantee`, and general-start `cor:mixing time main` live in
`Papers.«arxiv-2606.28301».GeometricMixingErratum`.

## Source correspondence

From `arXiv:2606.28301v1`:
- `appendix/aoar_vgb.tex`:
  - `\label{ass:bg_gate_bounds}`: `isGateBounded`.
  - `\label{thm:canonical_geometric_balanced_mixing}`: `canonical_geometric_balanced_mixing`.
- `main/main_results.tex`:
  - `\label{ass:main_geometric_aoar_regular}`: `isMainGeometricAOARRegular` (repaired with unit
    bracket `0 < m ≤ 1 ≤ M`) and `isUnbracketedGeometricAOARRegular` (literal paper version).
  - `\label{thm:leaf mass probability}`: `leaf_mass_probability`.
  - `\label{thm:main_aoar_sampler_guarantee}`: `main_aoar_sampler_guarantee`.
  - `\label{cor:mixing time main}`: `mixing_time_main`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 1. Gate Bounds (`ass:bg_gate_bounds`, `ass:main_geometric_aoar_regular`) -/

section GateBounds

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-sided unit-bracketed verifier gate bounds (`ass:bg_gate_bounds`):
`0 < m ≤ 1 ≤ M` and `m ≤ V̂(x, z) ≤ M` for every non-leaf state `z ∈ Z_+(x)`. -/
def isGateBounded (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧ ∀ z ∈ posSupport piRef tau, ¬ isLeaf z → m ≤ vHat z ∧ vHat z ≤ M

theorem isGateBounded_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (m M : ℝ) :
    isGateBounded piRef tau vHat m M ↔
      0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧
        ∀ z ∈ posSupport piRef tau, ¬ isLeaf z → m ≤ vHat z ∧ vHat z ≤ M := by rfl

/-- Repaired `ass:main_geometric_aoar_regular` combining `κ`-multiplicative accuracy
(`ass:aoar_kappa_accuracy`) with unit-bracketed gate bounds (`ass:bg_gate_bounds`). -/
def isMainGeometricAOARRegular (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (kappa m M : ℝ) : Prop :=
  isKappaAccurate piRef tau vHat kappa ∧ isGateBounded piRef tau vHat m M

theorem isMainGeometricAOARRegular_def (piRef tau : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (kappa m M : ℝ) :
    isMainGeometricAOARRegular piRef tau vHat kappa m M ↔
      isKappaAccurate piRef tau vHat kappa ∧ isGateBounded piRef tau vHat m M := by rfl

/-- Literal `ass:main_geometric_aoar_regular` from `main/main_results.tex:77-91`, which omits the
unit bracket `m ≤ 1 ≤ M`. -/
def isUnbracketedGeometricAOARRegular (piRef tau : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (kappa m M : ℝ) : Prop :=
  isKappaAccurate piRef tau vHat kappa ∧
    0 < m ∧ ∀ z ∈ posSupport piRef tau, ¬ isLeaf z → m ≤ vHat z ∧ vHat z ≤ M

theorem isUnbracketedGeometricAOARRegular_def (piRef tau : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (kappa m M : ℝ) :
    isUnbracketedGeometricAOARRegular piRef tau vHat kappa m M ↔
      isKappaAccurate piRef tau vHat kappa ∧
        0 < m ∧ ∀ z ∈ posSupport piRef tau, ¬ isLeaf z → m ≤ vHat z ∧ vHat z ≤ M := by rfl

end GateBounds

/-! ### 2. Conductance Weight Comparisons and Degree Bounds -/

section WeightComparison

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma pluggedTiltedMass_eq_zero_of_notMem_posSupport
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    {w : MaskedState n V} (hw : w ∉ posSupport piRef tau) :
    tiltedMass piRef tau w = 0 ∧ pluggedTiltedMass piRef vHat w = 0 := by
  by_cases hwr : w ∈ reachableStates piRef
  · have hU0 : tiltedMass piRef tau w = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hw (mem_posSupport_iff.mpr ⟨hwr, h⟩))
        (tiltedMass_nonneg hpi htau w)
    have hP_bd := isKappaAccurate_pluggedTiltedMass hpi htau hacc w
    have hP_nn := pluggedTiltedMass_nonneg hpi (isKappaAccurate_nonneg hpi htau hacc w hwr)
    rw [hU0, mul_zero, mul_zero] at hP_bd
    exact ⟨hU0, le_antisymm hP_bd.2 hP_nn⟩
  · have hM0 : refMass piRef w = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hwr (mem_reachableStates_iff.mpr h)) (refMass_nonneg hpi w)
    have hU0 : tiltedMass piRef tau w = 0 := by
      rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul]
    have hP0 : pluggedTiltedMass piRef vHat w = 0 := by
      rw [pluggedTiltedMass_def, hM0, zero_mul]
    exact ⟨hU0, hP0⟩

theorem bgEdgeWeight_eq_zero_of_notMem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (s : ℕ → ℝ) (lam : ℝ)
    {z : MaskedState n V} (hz : z ∉ posSupport piRef tau) (u : MaskedState n V) :
    bgEdgeWeight piRef tau vHat s lam z u = 0 := by
  by_cases hadj : aoarAdj piRef z u
  · obtain ⟨_, _, hdir⟩ := (aoarAdj_def _ _ _).mp hadj
    rw [bgEdgeWeight_def]
    rcases aoarAdj_depth_cases hadj with hlt | hlt
    · have hun : u ∉ posSupport piRef tau := fun hu_pos ↦ by
        rcases hdir with ⟨j, hj, a, rfl⟩ | ⟨i, hi, a, hzu⟩
        · exact hz ((remaskSite_revealSite_of_notMem hj a) ▸
            remaskSite_mem_posSupport hpi htau hu_pos j)
        · have := congrArg depth hzu; rw [depth_revealSite_of_notMem hi a] at this; omega
      obtain ⟨hU0, hP0⟩ := pluggedTiltedMass_eq_zero_of_notMem_posSupport hpi htau hacc hun
      have hdz : depth z < depth u := by omega
      simp [hadj, hdz, hU0, hP0]
    · obtain ⟨hU0, hP0⟩ := pluggedTiltedMass_eq_zero_of_notMem_posSupport hpi htau hacc hz
      have hnl : ¬ depth z < depth u := by omega
      simp [hadj, hnl, hU0, hP0]
  · simp [bgEdgeWeight_def, hadj]

theorem bgWeightedDegree_pos_of_mem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 < s k)
    (lam : ℝ) (hn : 0 < n) {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) :
    0 < ProbabilityTheory.vertexConductance (bgEdgeWeight piRef tau vHat s lam) z := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hk_pos : 0 < kappa := by linarith [hacc'.1]
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  have hUz : 0 < tiltedMass piRef tau z := (mem_posSupport_iff.mp hz).2
  have hPz : 0 < pluggedTiltedMass piRef vHat z :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hUz)
      (isKappaAccurate_pluggedTiltedMass hpi htau hacc z).1
  have hv_pos_of : ∀ w ∈ posSupport piRef tau, ¬ isLeaf w → 0 < vHat w := fun w hw hnl ↦ by
    have hwr := (mem_posSupport_iff.mp hw).1
    have hVw : 0 < idealValue piRef tau w :=
      (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hwr)).mpr
        (mem_posSupport_iff.mp hw).2
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hVw) (hacc'.2.1 w hwr hnl).1
  by_cases h0 : 0 < depth z
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (depth_def z ▸ h0)
    let p := remaskSite z i
    have hp_pos : p ∈ posSupport piRef tau := remaskSite_mem_posSupport hpi htau hz i
    have hp : p ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
    have hadj : aoarAdj piRef z p := (mem_aoarNeighbors_iff hpi).mp
      (by rw [aoarNeighbors_eq_union hzr]; exact Finset.mem_union_right _ hp)
    have hdp : depth p + 1 = depth z := depth_remaskSite_of_mem hi
    have hnl : ¬ depth z < depth p := by omega
    have hnl_p : ¬ isLeaf p := not_isLeaf_iff_depth_lt.mpr (by have := depth_le z; omega)
    have hval_pos : 0 < if isLeaf z then s (n - 1) * tiltedMass piRef tau z
        else s (depth p) * pluggedTiltedMass piRef vHat z * vHat p ^ lam := by
      split_ifs
      · exact mul_pos (hs (n - 1) (by omega)) hUz
      · exact mul_pos (mul_pos (hs (depth p) (by have := depth_le z; omega)) hPz)
          (Real.rpow_pos_of_pos (hv_pos_of p hp_pos hnl_p) lam)
    have he_pos : 0 < (bgEdgeWeight piRef tau vHat s lam z p : ℝ) := by
      rw [bgEdgeWeight_def]; simp only [hadj, hnl, ↓reduceIte]
      rw [Real.coe_toNNReal _ hval_pos.le]; exact hval_pos
    rw [ProbabilityTheory.vertexConductance_def]
    exact lt_of_lt_of_le he_pos (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_univ p))
  · have hz_root : z = rootState n V := depth_eq_zero_iff.mp (by omega)
    let j : Fin n := ⟨0, hn⟩
    have hj : j ∉ revealedSet z := by simp [hz_root]
    have hsum : ∑ a : V, tiltedMass piRef tau (revealSite z j a) = tiltedMass piRef tau z :=
      aoar_partition_tiltedMass piRef tau hj
    obtain ⟨a, _, ha_pos⟩ : ∃ a ∈ (Finset.univ : Finset V),
        0 < tiltedMass piRef tau (revealSite z j a) := by
      by_contra hnone; push Not at hnone
      have : tiltedMass piRef tau z ≤ 0 := hsum ▸ Finset.sum_nonpos hnone
      linarith
    let c := revealSite z j a
    have hcr : c ∈ reachableStates piRef := by
      rw [mem_reachableStates_iff]
      by_contra hM
      have hM0 : refMass piRef c = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hM h) (refMass_nonneg hpi c)
      rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul] at ha_pos; linarith
    have hadj : aoarAdj piRef z c := (aoarAdj_def _ _ _).mpr ⟨hzr, hcr, Or.inl ⟨j, hj, a, rfl⟩⟩
    have hdc : depth c = 1 := by rw [depth_revealSite_of_notMem hj a]; omega
    have hdz0 : depth z = 0 := by omega
    have hPc : 0 < pluggedTiltedMass piRef vHat c :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) ha_pos)
        (isKappaAccurate_pluggedTiltedMass hpi htau hacc c).1
    have hnl_z : ¬ isLeaf z := not_isLeaf_iff_depth_lt.mpr (by omega)
    have hval_pos : 0 < if isLeaf c then s (n - 1) * tiltedMass piRef tau c
        else s (depth z) * pluggedTiltedMass piRef vHat c * vHat z ^ lam := by
      split_ifs
      · exact mul_pos (hs (n - 1) (by omega)) ha_pos
      · exact mul_pos (mul_pos (hs (depth z) (by omega)) hPc)
          (Real.rpow_pos_of_pos (hv_pos_of z hz hnl_z) lam)
    have he_pos : 0 < (bgEdgeWeight piRef tau vHat s lam z c : ℝ) := by
      rw [bgEdgeWeight_def]; simp only [hadj, hdc, hdz0, zero_lt_one, ↓reduceIte]
      rw [← hdz0, Real.coe_toNNReal _ hval_pos.le]; exact hval_pos
    rw [ProbabilityTheory.vertexConductance_def]
    exact lt_of_lt_of_le he_pos (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_univ c))

private lemma bgEdgeWeight_pair_bounds {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ}
    {kappa m M lam : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hgb : isGateBounded piRef tau vHat m M) (hlam : 0 ≤ lam) {p c : MaskedState n V}
    (hadj : aoarAdj piRef p c) (hlt : depth p < depth c) :
    let c_bal := balEdgeWeight piRef vHat (canonicalBalDepthWeight n)
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    m ^ lam * (c_bal p c : ℝ) ≤ (c_bg p c : ℝ) ∧
      (c_bg p c : ℝ) ≤ M ^ lam * (c_bal p c : ℝ) := by
  intro c_bal c_bg
  have hgb' := (isGateBounded_def _ _ _ _ _).mp hgb
  have hm_pos : 0 < m := hgb'.1
  have hm_le1 : m ≤ 1 := hgb'.2.1
  have h1_leM : 1 ≤ M := hgb'.2.2.1
  have hm_lam_le1 : m ^ lam ≤ 1 := Real.rpow_le_one hm_pos.le hm_le1 hlam
  have h1_le_Mlam : 1 ≤ M ^ lam := Real.one_le_rpow h1_leM hlam
  by_cases hc : c ∈ posSupport piRef tau
  · have hdc : depth c = depth p + 1 := (aoarAdj_depth_cases hadj).resolve_right (by omega)
    have hdn : depth c ≤ n := depth_le c
    have hdp : depth p < n := by omega
    have hp : p ∈ posSupport piRef tau := by
      rcases (aoarAdj_def _ _ _).mp hadj with ⟨_, _, ⟨j, hj, a, rfl⟩ | ⟨i, hi, a, hpeq⟩⟩
      · exact (remaskSite_revealSite_of_notMem hj a) ▸ remaskSite_mem_posSupport hpi htau hc j
      · have := congrArg depth hpeq; rw [depth_revealSite_of_notMem hi a] at this; omega
    have hnl_p : ¬ isLeaf p := not_isLeaf_iff_depth_lt.mpr hdp
    have hv_bd := hgb'.2.2.2 p hp hnl_p
    have hs_eq : sCoeff n (depth p) 1 = canonicalBalDepthWeight n (depth c) := by
      rw [hdc, canonicalBalDepthWeight_eq_sCoeff hdp]
    have hP_nn : 0 ≤ pluggedTiltedMass piRef vHat c :=
      pluggedTiltedMass_nonneg hpi
        (isKappaAccurate_nonneg hpi htau hacc c (mem_posSupport_iff.mp hc).1)
    have hg_nn : 0 ≤ canonicalBalDepthWeight n (depth c) := by
      rw [← hs_eq]; exact sCoeff_nonneg n (depth p) 1
    have hbal_eq : (c_bal p c : ℝ) = canonicalBalDepthWeight n (depth c) *
        pluggedTiltedMass piRef vHat c := by
      dsimp only [c_bal]; rw [balEdgeWeight_def]
      simp only [hadj, hlt, ↓reduceIte, Real.coe_toNNReal _ (mul_nonneg hg_nn hP_nn)]
    by_cases hleaf : isLeaf c
    · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
      have hpn : depth p = n - 1 := by rw [depth_embedLeaf] at hdc; omega
      have hterm_eq :
          sCoeff n (n - 1) 1 * tiltedMass piRef tau (embedLeaf y) =
            (c_bal p (embedLeaf y) : ℝ) := by
        rw [hbal_eq, ← hpn, hs_eq, isKappaAccurate_pluggedTiltedMass_embedLeaf piRef hacc y,
          show depth (embedLeaf y) = n from depth_embedLeaf y]
      have hterm_nn : 0 ≤ sCoeff n (n - 1) 1 * tiltedMass piRef tau (embedLeaf y) :=
        mul_nonneg (sCoeff_nonneg _ _ _) (tiltedMass_nonneg hpi htau _)
      have hbg_eq : (c_bg p (embedLeaf y) : ℝ) = (c_bal p (embedLeaf y) : ℝ) := by
        dsimp only [c_bg]; rw [bgEdgeWeight_def]
        simp only [hadj, hlt, isLeaf_embedLeaf, ↓reduceIte]
        rw [Real.coe_toNNReal _ hterm_nn, hterm_eq]
      rw [hbg_eq]
      exact ⟨by nlinarith [NNReal.coe_nonneg (c_bal p (embedLeaf y))],
        by nlinarith [NNReal.coe_nonneg (c_bal p (embedLeaf y))]⟩
    · have hv_pow1 : m ^ lam ≤ vHat p ^ lam := Real.rpow_le_rpow hm_pos.le hv_bd.1 hlam
      have hv_pow2 : vHat p ^ lam ≤ M ^ lam :=
        Real.rpow_le_rpow (hm_pos.le.trans hv_bd.1) hv_bd.2 hlam
      have hterm_nn :
          0 ≤ sCoeff n (depth p) 1 * pluggedTiltedMass piRef vHat c * vHat p ^ lam :=
        mul_nonneg (mul_nonneg (sCoeff_nonneg _ _ _) hP_nn)
          (Real.rpow_nonneg (hm_pos.le.trans hv_bd.1) lam)
      have hbg_eq : (c_bg p c : ℝ) = (c_bal p c : ℝ) * vHat p ^ lam := by
        dsimp only [c_bg]; rw [bgEdgeWeight_def]
        simp only [hadj, hlt, hleaf, ↓reduceIte]
        rw [Real.coe_toNNReal _ hterm_nn, hbal_eq, hs_eq]
      rw [hbg_eq]
      exact ⟨by
          rw [mul_comm (m ^ lam)]
          exact mul_le_mul_of_nonneg_left hv_pow1 (NNReal.coe_nonneg _),
        by
          rw [mul_comm (M ^ lam)]
          exact mul_le_mul_of_nonneg_left hv_pow2 (NNReal.coe_nonneg _)⟩
  · have hbal0 : (c_bal p c : ℝ) = 0 := by
      have h0 := balEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc
        (canonicalBalDepthWeight n) hc p
      dsimp only [c_bal]
      rw [(isConductanceNetwork_balEdgeWeight piRef vHat (canonicalBalDepthWeight n)).symm p c, h0,
        NNReal.coe_zero]
    have hbg0 : (c_bg p c : ℝ) = 0 := by
      have h0 := bgEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc (fun k ↦ sCoeff n k 1) lam
        hc p
      dsimp only [c_bg]
      rw [(isConductanceNetwork_bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam).symm p c,
        h0, NNReal.coe_zero]
    rw [hbal0, hbg0, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩

theorem bgEdgeWeight_two_sided_bounds_bal {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ}
    {kappa m M lam : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hgb : isGateBounded piRef tau vHat m M) (hlam : 0 ≤ lam) (u v : MaskedState n V) :
    let c_bal := balEdgeWeight piRef vHat (canonicalBalDepthWeight n)
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    m ^ lam * (c_bal u v : ℝ) ≤ (c_bg u v : ℝ) ∧
      (c_bg u v : ℝ) ≤ M ^ lam * (c_bal u v : ℝ) := by
  intro c_bal c_bg
  by_cases hadj : aoarAdj piRef u v
  · rcases aoarAdj_depth_cases hadj with hlt | hlt
    · exact bgEdgeWeight_pair_bounds hpi htau hacc hgb hlam hadj (by omega)
    · have h := bgEdgeWeight_pair_bounds hpi htau hacc hgb hlam (aoarAdj_symm.mp hadj) (by omega)
      dsimp only [c_bal, c_bg] at h ⊢
      rwa [(isConductanceNetwork_balEdgeWeight _ _ _).symm v u,
        (isConductanceNetwork_bgEdgeWeight _ _ _ _ _).symm v u] at h
  · have h1 : c_bal u v = 0 := by simp [c_bal, balEdgeWeight_def, hadj]
    have h2 : c_bg u v = 0 := by simp [c_bg, bgEdgeWeight_def, hadj]
    simp [h1, h2]

theorem bgEdgeWeight_embedLeaf_eq_bal {piRef tau : LeafSeq n V → ℝ}
    {vHat : MaskedState n V → ℝ} (hacc_anc : isTerminalAnchored vHat tau) (hn : 0 < n) (lam : ℝ)
    (y : LeafSeq n V) (u : MaskedState n V) :
    bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam (embedLeaf y) u =
      balEdgeWeight piRef vHat (canonicalBalDepthWeight n) (embedLeaf y) u := by
  by_cases hadj : aoarAdj piRef (embedLeaf y) u
  · have hdp : depth u + 1 = n := by
      rcases aoarAdj_depth_cases hadj with h | h <;> rw [depth_embedLeaf] at h <;>
        [exact absurd (h ▸ depth_le u) (by omega); exact h.symm]
    have hnl : ¬ n < depth u := by omega
    have hsc : sCoeff n (n - 1) 1 = canonicalBalDepthWeight n n := by
      rw [canonicalBalDepthWeight_eq_inv_choose hn le_rfl, sCoeff_single]
    rw [bgEdgeWeight_def, balEdgeWeight_def]
    simp only [hadj, depth_embedLeaf, hnl, ↓reduceIte, isLeaf_embedLeaf, hsc,
      pluggedTiltedMass_embedLeaf piRef hacc_anc y, tiltedMass_embedLeaf]
  · simp [bgEdgeWeight_def, balEdgeWeight_def, hadj]

end WeightComparison

/-! ### 3. Geometric Balanced AOAR-VGB Mixing Guarantees (`thm:canonical_geometric_balanced_mixing`,
`thm:leaf mass probability`, `thm:main_aoar_sampler_guarantee`, `cor:mixing time main`) -/

section GeometricMixingGuarantees

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma bg_mix_gen_T_le {m M lam kappa n muZ delta : ℝ} {T : ℕ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < kappa) (hn : 0 < n) (hmuZ : 0 < muZ)
    (hmuZ1 : muZ ≤ 1) (hdelta : 0 < delta)
    (hT : 64 * (M / m) ^ (2 * lam) * kappa ^ 4 * n ^ 2 *
      Real.log (6 * M ^ lam * kappa * n / (min delta 1 * muZ)) ≤ (T : ℝ)) :
    (1 / ((m / M) ^ (2 * lam) / (64 * kappa ^ 4 * n ^ 2))) *
        Real.log (3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muZ)) ≤
      (T : ℝ) := by
  have hmM_pos : 0 < m / M := div_pos hm hM
  have hMlam_pos : 0 < M ^ lam := Real.rpow_pos_of_pos hM lam
  have hmin_pos : 0 < min delta 1 := lt_min hdelta zero_lt_one
  have hsqrt_ge : muZ ≤ Real.sqrt muZ := by
    calc muZ = Real.sqrt muZ * Real.sqrt muZ := (Real.mul_self_sqrt hmuZ.le).symm
      _ ≤ 1 * Real.sqrt muZ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hmuZ1) (Real.sqrt_nonneg _)
      _ = Real.sqrt muZ := one_mul _
  have harg_le :
      3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muZ) ≤
        6 * M ^ lam * kappa * n / (min delta 1 * muZ) := by
    rw [show 3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muZ) =
        6 * M ^ lam * kappa * n / (min delta 1 * Real.sqrt muZ) by
      field_simp [hMlam_pos.ne', hk.ne', hn.ne', hmin_pos.ne', (Real.sqrt_pos.mpr hmuZ).ne']
      ring]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hmin_pos hmuZ)
      (mul_le_mul_of_nonneg_left hsqrt_ge hmin_pos.le)
  have hinv_Mm : ((m / M) ^ (2 * lam))⁻¹ = (M / m) ^ (2 * lam) := by
    rw [← Real.inv_rpow hmM_pos.le, inv_div]
  have hpre_eq :
      1 / ((m / M) ^ (2 * lam) / (64 * kappa ^ 4 * n ^ 2)) =
        64 * (M / m) ^ (2 * lam) * kappa ^ 4 * n ^ 2 := by
    rw [one_div_div, div_eq_mul_inv, hinv_Mm]; ring
  rw [hpre_eq]
  exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le)
    (by positivity)) hT

private lemma bg_mix_root_T_le {m M lam kappa n muR delta : ℝ} {T : ℕ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M) (hlam : 0 ≤ lam) (hk1 : 1 ≤ kappa)
    (hn1 : 1 ≤ n) (hmuR_lb : (m / M) ^ lam / (4 * kappa ^ 2 * n) ≤ muR)
    (hdelta : 0 < delta)
    (hT : 128 * (M / m) ^ (2 * lam) * kappa ^ 4 * n ^ 2 *
      Real.log (12 * (M / m) ^ lam * kappa * n / min delta 1) ≤ (T : ℝ)) :
    (1 / ((m / M) ^ (2 * lam) / (64 * kappa ^ 4 * n ^ 2))) *
        Real.log (3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muR)) ≤
      (T : ℝ) := by
  have hM : 0 < M := by linarith
  have hk : 0 < kappa := by linarith
  have hn : 0 < n := by linarith
  have hmM_pos : 0 < m / M := div_pos hm hM
  have hMm_ge1 : 1 ≤ M / m := (one_le_div hm).mpr (hm1.trans hM1)
  have hMlam_pos : 0 < M ^ lam := Real.rpow_pos_of_pos hM lam
  have hmM_lam_pos : 0 < (m / M) ^ lam := Real.rpow_pos_of_pos hmM_pos lam
  have hmin_pos : 0 < min delta 1 := lt_min hdelta zero_lt_one
  have hmin_le1 : min delta 1 ≤ 1 := min_le_right delta 1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge :
      (m / M) ^ (lam / 2) / (2 * kappa * Real.sqrt n) ≤ Real.sqrt muR := by
    have hpow : Real.sqrt ((m / M) ^ lam) = (m / M) ^ (lam / 2) := by
      rw [Real.sqrt_eq_rpow ((m / M) ^ lam), ← Real.rpow_mul hmM_pos.le,
        show lam * (1 / 2) = lam / 2 by ring]
    rw [show (m / M) ^ (lam / 2) / (2 * kappa * Real.sqrt n) =
        Real.sqrt ((m / M) ^ lam / (4 * kappa ^ 2 * n)) by
      rw [Real.sqrt_div hmM_lam_pos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_sq hk.le, hpow]]
    exact Real.sqrt_le_sqrt hmuR_lb
  have hM_le_Mm : M ^ lam ≤ (M / m) ^ lam :=
    Real.rpow_le_rpow hM.le ((le_div_iff₀ hm).mpr (by nlinarith)) hlam
  have hMm_half_le : (M / m) ^ (lam / 2) ≤ (M / m) ^ lam :=
    Real.rpow_le_rpow_of_exponent_le hMm_ge1 (by linarith)
  have hinv_half : ((m / M) ^ (lam / 2))⁻¹ = (M / m) ^ (lam / 2) := by
    rw [← Real.inv_rpow hmM_pos.le, inv_div]
  have hrp : (m / M) ^ (lam / 2) ≠ 0 := (Real.rpow_pos_of_pos hmM_pos (lam / 2)).ne'
  have hsqn : Real.sqrt n ≤ n :=
    (Real.sqrt_le_sqrt (show n ≤ n ^ 2 by nlinarith)).trans_eq (Real.sqrt_sq hn.le)
  have hn_sq : n * Real.sqrt n ≤ n ^ 2 :=
    (mul_le_mul_of_nonneg_left hsqn hn.le).trans_eq (sq n).symm
  have hpow2 : (M / m) ^ lam * (M / m) ^ lam = (M / m) ^ (2 * lam) := by
    rw [← Real.rpow_add (by positivity), two_mul]
  have hsq : ((M / m) ^ lam) ^ 2 = (M / m) ^ (2 * lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm]
  have harg_le :
      3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muR) ≤
        (12 * (M / m) ^ lam * kappa * n / min delta 1) ^ 2 := by
    calc 3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muR)
        ≤ 3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) *
            ((m / M) ^ (lam / 2) / (2 * kappa * Real.sqrt n))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = 12 * M ^ lam * (M / m) ^ (lam / 2) * kappa ^ 2 * (n * Real.sqrt n) / min delta 1 := by
          rw [← hinv_half]
          field_simp [hmin_pos.ne', hMlam_pos.ne', hk.ne', hn.ne',
            (Real.sqrt_pos.mpr hn).ne', hrp]
          ring
      _ ≤ 12 * (M / m) ^ lam * (M / m) ^ lam * kappa ^ 2 * n ^ 2 / min delta 1 := by gcongr
      _ ≤ 144 * (M / m) ^ (2 * lam) * kappa ^ 2 * n ^ 2 / (min delta 1) ^ 2 := by
          have hdiv_sq : 1 / min delta 1 ≤ 1 / (min delta 1) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hmin_pos) (by nlinarith)
          calc 12 * (M / m) ^ lam * (M / m) ^ lam * kappa ^ 2 * n ^ 2 / min delta 1
              = 12 * (M / m) ^ (2 * lam) * kappa ^ 2 * n ^ 2 * (1 / min delta 1) := by
                rw [mul_assoc (12 : ℝ) ((M / m) ^ lam), hpow2]; ring
            _ ≤ 144 * (M / m) ^ (2 * lam) * kappa ^ 2 * n ^ 2 * (1 / (min delta 1) ^ 2) := by
                gcongr; norm_num
            _ = 144 * (M / m) ^ (2 * lam) * kappa ^ 2 * n ^ 2 / (min delta 1) ^ 2 := by ring
      _ = (12 * (M / m) ^ lam * kappa * n / min delta 1) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring
  have hx : 0 < 12 * (M / m) ^ lam * kappa * n / min delta 1 := by positivity
  have hlog_sq :
      Real.log ((12 * (M / m) ^ lam * kappa * n / min delta 1) ^ 2) =
        2 * Real.log (12 * (M / m) ^ lam * kappa * n / min delta 1) := by
    rw [sq, Real.log_mul hx.ne' hx.ne', two_mul]
  have hmuR_pos : 0 < muR := lt_of_lt_of_le (by positivity) hmuR_lb
  have hlog_le :
      Real.log (3 / (2 * min delta 1 * (1 / (4 * M ^ lam * kappa * n)) * Real.sqrt muR)) ≤
        2 * Real.log (12 * (M / m) ^ lam * kappa * n / min delta 1) := by
    rw [← hlog_sq]; exact Real.log_le_log (by positivity) harg_le
  have hinv_Mm : ((m / M) ^ (2 * lam))⁻¹ = (M / m) ^ (2 * lam) := by
    rw [← Real.inv_rpow hmM_pos.le, inv_div]
  have hpre_eq :
      1 / ((m / M) ^ (2 * lam) / (64 * kappa ^ 4 * n ^ 2)) =
        64 * (M / m) ^ (2 * lam) * kappa ^ 4 * n ^ 2 := by
    rw [one_div_div, div_eq_mul_inv, hinv_Mm]; ring
  rw [hpre_eq]
  have h1 := mul_le_mul_of_nonneg_left hlog_le
    (by positivity : 0 ≤ 64 * (M / m) ^ (2 * lam) * kappa ^ 4 * n ^ 2)
  refine le_trans h1 (le_trans (le_of_eq (by ring)) hT)

/-- **Theorem (`thm:canonical_geometric_balanced_mixing`, `appendix/aoar_vgb.tex:1275-1468`)**:
under `ass:aoar_kappa_accuracy` and `ass:bg_gate_bounds` (`0 < m ≤ 1 ≤ M`) with `λ ≥ 0` (covering
`λ > 0`), the lazy canonical geometric balanced AOAR-VGB chain `P_BG` satisfies:
1. `Φ(K_BG) ≥ (m / M)^λ / (4 κ² n)` and `Φ(P_BG) ≥ (m / M)^λ / (8 κ² n)`;
2. `γ(P_BG) ≥ (m / M)^{2λ} / (64 κ⁴ n²)` (and matching `absSpectralGap` on `Z_+(x)`);
3. `μ_BG(Y) ≥ 1 / (4 M^λ κ n)` and `μ_BG(∅) ≥ (m / M)^λ / (4 κ² n)`;
4. exact leaf-conditioned law `μ_BG(· | Y) = π*(· | x)`;
5. general-start and root-start conditional mixing-time bounds. -/
theorem canonical_geometric_balanced_mixing
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa m M : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa)
    (hgb : isGateBounded piRef tau vHat m M) {lam : ℝ} (hlam : 0 ≤ lam) (hn : 0 < n) :
    let s : ℕ → ℝ := fun k ↦ sCoeff n k 1
    let c_bg := bgEdgeWeight piRef tau vHat s lam
    let K_bg := ProbabilityTheory.conductanceKernel c_bg
    let P_bg := K_bg.stdLazyKernel
    let μ_bg := bgStationary piRef tau vHat s lam
    ((m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤ K_bg.bottleneckRatio μ_bg ∧
      (m / M) ^ lam / (8 * kappa ^ 2 * (n : ℝ)) ≤ P_bg.bottleneckRatio μ_bg) ∧
    ((m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bg.spectralGap μ_bg ∧
      (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤
        (conductanceSubMatrix c_bg (posSupportFinset piRef tau)).lazyChain.absSpectralGap) ∧
    (1 / (4 * M ^ lam * kappa * (n : ℝ)) ≤ μ_bg.real {z : MaskedState n V | isLeaf z} ∧
      (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤ μ_bg.real {rootState n V}) ∧
    μ_bg[|{z : MaskedState n V | isLeaf z}] = tiltedTargetLeafMeasure piRef tau ∧
    (∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bg.real {z₀} → 0 < δ → ∀ T : ℕ,
      64 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (6 * M ^ lam * kappa * (n : ℝ) / (min δ 1 * μ_bg.real {z₀})) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist ((P_bg ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) z₀).real {z : MaskedState n V | isLeaf z}) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
      128 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (12 * (M / m) ^ lam * kappa * (n : ℝ) / min δ 1) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist
          ((P_bg ^ T) (rootState n V))[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) (rootState n V)).real {z : MaskedState n V | isLeaf z}) := by
  classical
  intro s c_bg K_bg P_bg μ_bg
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hgb' := (isGateBounded_def _ _ _ _ _).mp hgb
  have hk_ge1 : 1 ≤ kappa := hacc'.1
  have hk_pos : 0 < kappa := by linarith
  have hm_pos : 0 < m := hgb'.1
  have hm_le1 : m ≤ 1 := hgb'.2.1
  have h1_leM : 1 ≤ M := hgb'.2.2.1
  have hM_pos : 0 < M := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmM_pos : 0 < m / M := div_pos hm_pos hM_pos
  have hmM_le1 : m / M ≤ 1 := (div_le_one hM_pos).mpr (hm_le1.trans h1_leM)
  have hmlam_pos : 0 < m ^ lam := Real.rpow_pos_of_pos hm_pos lam
  have hMlam_pos : 0 < M ^ lam := Real.rpow_pos_of_pos hM_pos lam
  have hmM_lam_pos : 0 < (m / M) ^ lam := Real.rpow_pos_of_pos hmM_pos lam
  let g := canonicalBalDepthWeight n
  let c_bal := balEdgeWeight piRef vHat g
  let K_bal := ProbabilityTheory.conductanceKernel c_bal
  let μ_bal := balStationary piRef vHat g
  have hbal_mix := canonical_balanced_mixing hpi htau hZ hacc hn
  have hdeg_cmp : ∀ z : MaskedState n V,
      m ^ lam * ProbabilityTheory.vertexConductance c_bal z ≤
        ProbabilityTheory.vertexConductance c_bg z ∧
      ProbabilityTheory.vertexConductance c_bg z ≤
        M ^ lam * ProbabilityTheory.vertexConductance c_bal z := fun z ↦ by
    simp only [ProbabilityTheory.vertexConductance_def, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun u _ ↦
        (bgEdgeWeight_two_sided_bounds_bal hpi htau hacc hgb hlam z u).1,
      Finset.sum_le_sum fun u _ ↦
        (bgEdgeWeight_two_sided_bounds_bal hpi htau hacc hgb hlam z u).2⟩
  have htot_cmp :
      m ^ lam * ProbabilityTheory.totalConductance c_bal ≤
        ProbabilityTheory.totalConductance c_bg ∧
      ProbabilityTheory.totalConductance c_bg ≤
        M ^ lam * ProbabilityTheory.totalConductance c_bal := by
    simp only [ProbabilityTheory.totalConductance_def, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun z _ ↦ (hdeg_cmp z).1,
      Finset.sum_le_sum fun z _ ↦ (hdeg_cmp z).2⟩
  have hs_pos : ∀ k, k < n → 0 < s k := fun k hk ↦
    sCoeff_pos (n := n) (k := k) (r := 1) (by omega)
  have hbg_st := bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc) hn hZ hs_pos
    lam zero_le_one
  have : IsProbabilityMeasure μ_bg := hbg_st.2.2.2.1
  have hbal := balanced_weighted_graph hpi (isKappaAccurate_nonneg hpi htau hacc) hacc'.2.2 hn hZ
    (beta := canonicalBalBeta) (alpha := canonicalBalAlpha n) (g₁ := (1 : ℝ)) zero_lt_one
    (fun k _ ↦ by
      rw [canonicalBalBeta_def]
      split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)])
    (fun k _ hkn ↦ by
      rw [canonicalBalAlpha_def]
      split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)])
    zero_le_one
  have : IsProbabilityMeasure μ_bal := by
    change IsProbabilityMeasure (balStationary piRef vHat (canonicalBalDepthWeight n))
    rw [canonicalBalDepthWeight_def]; exact hbal.2.2.2.1
  have htot_bg_pos : 0 < ProbabilityTheory.totalConductance c_bg := by
    have h0 := bgWeightedDegree_pos_of_mem_posSupport hpi htau hacc hs_pos lam hn
      (rootState_mem_posSupport hpi htau hZ)
    exact lt_of_lt_of_le h0 (ProbabilityTheory.vertexConductance_le_totalConductance c_bg _)
  have htot_bal_pos : 0 < ProbabilityTheory.totalConductance c_bal := by
    have h1 := lt_of_lt_of_le htot_bg_pos htot_cmp.2
    exact pos_of_mul_pos_right h1 hMlam_pos.le
  have hcbot_pos : 0 < (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) := by positivity
  have hcbot_le1 : (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤ 1 := by
    have hm1 : (m / M) ^ lam ≤ 1 := Real.rpow_le_one hmM_pos.le hmM_le1 hlam
    have h4 : 1 ≤ 4 * kappa ^ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ kappa ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact div_le_one_of_le₀ (hm1.trans h4) (by positivity)
  have hK_bot : (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤ K_bg.bottleneckRatio μ_bg := by
    by_cases hne :
        {A : Set (MaskedState n V) | 0 < μ_bg.real A ∧ μ_bg.real A ≤ 1 / 2}.Nonempty
    · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ :=
        ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K_bg μ_bg hne
      rw [← hEq]
      have hAc_ge : μ_bg.real A ≤ μ_bg.real Aᶜ := by
        rw [MeasureTheory.measureReal_compl (MeasurableSet.of_discrete (s := A)), probReal_univ]
        linarith
      have hvol_bg_le_compl :
          ∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z ≤
            ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ), ProbabilityTheory.vertexConductance c_bg z := by
        have h1 := hAc_ge
        rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
            ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _,
          conductance_stationary_real_eq htot_bg_pos A,
          conductance_stationary_real_eq htot_bg_pos Aᶜ] at h1
        exact (div_le_div_iff_of_pos_right htot_bg_pos).mp h1
      have hvol_bg_le_bal :
          ∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z ≤
            M ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ),
              ProbabilityTheory.vertexConductance c_bal z := by
        refine hvol_bg_le_compl.trans ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ (hdeg_cmp z).2
      have hvol_bg_pos :
          0 < ∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z := by
        rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
            ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _,
          conductance_stationary_real_eq htot_bg_pos A, div_pos_iff_of_pos_right htot_bg_pos]
          at hA₀
        exact hA₀
      have hvol_bal_Ac_pos :
          0 < ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ),
            ProbabilityTheory.vertexConductance c_bal z := by
        have h1 := lt_of_lt_of_le hvol_bg_pos hvol_bg_le_bal
        exact pos_of_mul_pos_right h1 hMlam_pos.le
      have hcut_symm' :
          ∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ) =
            ∑ u ∈ Finset.univ.filter (· ∈ Aᶜ), ∑ z ∈ Finset.univ.filter (· ∉ Aᶜ),
              (c_bal u z : ℝ) := by
        rw [Finset.sum_comm]
        have hf1 : Finset.univ.filter (· ∉ A) = Finset.univ.filter (· ∈ Aᶜ) := by ext; simp
        have hf2 : Finset.univ.filter (· ∈ A) = Finset.univ.filter (· ∉ Aᶜ) := by ext; simp
        rw [hf1, hf2]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦
          congrArg NNReal.toReal ((isConductanceNetwork_balEdgeWeight piRef vHat g).symm z u)
      have hcut_cmp :
          m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
              ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ) ≤
            ∑ z ∈ Finset.univ.filter (· ∈ A),
              ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bg z u : ℝ) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun u _ ↦
          (bgEdgeWeight_two_sided_bounds_bal hpi htau hacc hgb hlam z u).1
      have hratio_bal : ∀ (B : Set (MaskedState n V)) [DecidablePred (· ∈ B)],
          0 < ∑ z ∈ Finset.univ.filter (· ∈ B), ProbabilityTheory.vertexConductance c_bal z →
          ∑ z ∈ Finset.univ.filter (· ∈ B), ProbabilityTheory.vertexConductance c_bal z ≤
            ∑ z ∈ Finset.univ.filter (· ∈ Bᶜ), ProbabilityTheory.vertexConductance c_bal z →
          1 / (4 * kappa ^ 2 * (n : ℝ)) ≤
            (∑ z ∈ Finset.univ.filter (· ∈ B),
                ∑ u ∈ Finset.univ.filter (· ∉ B), (c_bal z u : ℝ)) /
              (∑ z ∈ Finset.univ.filter (· ∈ B), ProbabilityTheory.vertexConductance c_bal z) := by
        intro B _ hB_pos hB_le
        have hμB_pos : 0 < μ_bal.real B := by
          change 0 < (balStationary piRef vHat g).real B
          rw [balStationary_def, conductance_stationary_real_eq htot_bal_pos B]
          exact div_pos hB_pos htot_bal_pos
        have hμB_le_Bc : μ_bal.real B ≤ μ_bal.real Bᶜ := by
          change (balStationary piRef vHat g).real B ≤ (balStationary piRef vHat g).real Bᶜ
          rw [balStationary_def, conductance_stationary_real_eq htot_bal_pos B,
            conductance_stationary_real_eq htot_bal_pos Bᶜ]
          exact div_le_div_of_nonneg_right hB_le htot_bal_pos.le
        have hB_half : μ_bal.real B ≤ 1 / 2 := by
          have hc := MeasureTheory.measureReal_compl (MeasurableSet.of_discrete (s := B))
            (μ := μ_bal)
          rw [probReal_univ] at hc; linarith
        have hle := hbal_mix.1.1.trans
          (ProbabilityTheory.Kernel.bottleneckRatio_le_conductanceRatio K_bal μ_bal hμB_pos
            hB_half)
        change _ ≤ K_bal.conductanceRatio (balStationary piRef vHat g) B at hle
        rwa [balStationary_def, conductance_conductanceRatio_eq htot_bal_pos B] at hle
      rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
          ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _,
        conductance_conductanceRatio_eq htot_bg_pos A]
      have hmM_eq : (m / M) ^ lam = m ^ lam / M ^ lam := Real.div_rpow hm_pos.le hM_pos.le lam
      have hbal_cut_ratio :
          (m / M) ^ lam * (1 / (4 * kappa ^ 2 * (n : ℝ))) ≤
            (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
              ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
              (∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z) := by
        by_cases hA_bal :
            ∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bal z ≤
              ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ), ProbabilityTheory.vertexConductance c_bal z
        · have hvol_A :
              ∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z ≤
                M ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                  ProbabilityTheory.vertexConductance c_bal z := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ (hdeg_cmp z).2
          have hA_bal_pos :
              0 < ∑ z ∈ Finset.univ.filter (· ∈ A),
                ProbabilityTheory.vertexConductance c_bal z :=
            pos_of_mul_pos_right (lt_of_lt_of_le hvol_bg_pos hvol_A) hMlam_pos.le
          have hkr := hratio_bal A hA_bal_pos hA_bal
          calc (m / M) ^ lam * (1 / (4 * kappa ^ 2 * (n : ℝ)))
              ≤ (m ^ lam / M ^ lam) * ((∑ z ∈ Finset.univ.filter (· ∈ A),
                  ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
                  (∑ z ∈ Finset.univ.filter (· ∈ A),
                    ProbabilityTheory.vertexConductance c_bal z)) := by
                rw [← hmM_eq]; exact mul_le_mul_of_nonneg_left hkr hmM_lam_pos.le
            _ = (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                  ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
                  (M ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                    ProbabilityTheory.vertexConductance c_bal z) := by ring
            _ ≤ (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                  ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
                  (∑ z ∈ Finset.univ.filter (· ∈ A),
                    ProbabilityTheory.vertexConductance c_bg z) :=
                div_le_div_of_nonneg_left (mul_nonneg hmlam_pos.le (Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)) hvol_bg_pos hvol_A
        · have hAc_bal_le :
              ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ), ProbabilityTheory.vertexConductance c_bal z ≤
                ∑ z ∈ Finset.univ.filter (· ∈ Aᶜᶜ),
                  ProbabilityTheory.vertexConductance c_bal z := by
            have hfc : Finset.univ.filter (· ∈ Aᶜᶜ) = Finset.univ.filter (· ∈ A) := by
              ext z; simp
            rw [hfc]; exact (lt_of_not_ge hA_bal).le
          have hkr := hratio_bal Aᶜ hvol_bal_Ac_pos hAc_bal_le
          calc (m / M) ^ lam * (1 / (4 * kappa ^ 2 * (n : ℝ)))
              ≤ (m ^ lam / M ^ lam) * ((∑ z ∈ Finset.univ.filter (· ∈ Aᶜ),
                  ∑ u ∈ Finset.univ.filter (· ∉ Aᶜ), (c_bal z u : ℝ)) /
                  (∑ z ∈ Finset.univ.filter (· ∈ Aᶜ),
                    ProbabilityTheory.vertexConductance c_bal z)) := by
                rw [← hmM_eq]; exact mul_le_mul_of_nonneg_left hkr hmM_lam_pos.le
            _ = (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                  ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
                  (M ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ Aᶜ),
                    ProbabilityTheory.vertexConductance c_bal z) := by
                rw [hcut_symm']; ring
            _ ≤ (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
                  ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
                  (∑ z ∈ Finset.univ.filter (· ∈ A),
                    ProbabilityTheory.vertexConductance c_bg z) :=
                div_le_div_of_nonneg_left (mul_nonneg hmlam_pos.le (Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)) hvol_bg_pos hvol_bg_le_bal
      calc (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ))
          = (m / M) ^ lam * (1 / (4 * kappa ^ 2 * (n : ℝ))) := by ring
        _ ≤ (m ^ lam * ∑ z ∈ Finset.univ.filter (· ∈ A),
              ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bal z u : ℝ)) /
              (∑ z ∈ Finset.univ.filter (· ∈ A),
                ProbabilityTheory.vertexConductance c_bg z) := hbal_cut_ratio
        _ ≤ (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bg z u : ℝ)) /
              (∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z) :=
            div_le_div_of_nonneg_right hcut_cmp hvol_bg_pos.le
    · rw [ProbabilityTheory.Kernel.bottleneckRatio_def K_bg μ_bg,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact hcbot_le1
  have hout : ∀ z ∉ posSupportFinset piRef tau, ∀ u, c_bg z u = 0 := fun z hz u ↦
    bgEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc s lam (by simpa using hz) u
  have hdeg : ∀ z ∈ posSupportFinset piRef tau, 0 < ProbabilityTheory.vertexConductance c_bg z :=
    fun z hz ↦ bgWeightedDegree_pos_of_mem_posSupport hpi htau hacc hs_pos lam hn
      (by simpa using hz)
  have hS_ne : (posSupportFinset piRef tau).Nonempty :=
    ⟨rootState n V, mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)⟩
  have hK_bot' : (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤
      K_bg.bottleneckRatio ((ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
        ProbabilityTheory.conductanceMeasure c_bg) := by
    rwa [← bgStationary_def]
  obtain ⟨hP_bot, hP_gap, hP_abs⟩ := conductance_lazy_mixing_bounds c_bg
    (posSupportFinset piRef tau) (isConductanceNetwork_bgEdgeWeight piRef tau vHat s lam)
    hout hdeg hS_ne hcbot_pos hcbot_le1 hK_bot'
  have hsq_rpow : ((m / M) ^ lam) ^ 2 = (m / M) ^ (2 * lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmM_pos.le, Nat.cast_ofNat, mul_comm lam 2]
  have hP_bot' : (m / M) ^ lam / (8 * kappa ^ 2 * (n : ℝ)) ≤ P_bg.bottleneckRatio μ_bg := by
    rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
      ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _]
    exact (le_of_eq (by ring)).trans hP_bot
  have hP_gap' :
      (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bg.spectralGap μ_bg := by
    rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
      ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _]
    have heq : (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) =
        ((m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ))) ^ 2 / 4 := by
      rw [div_pow, ← hsq_rpow]; ring
    exact heq ▸ hP_gap
  have hP_abs' : (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤
      (conductanceSubMatrix c_bg (posSupportFinset piRef tau)).lazyChain.absSpectralGap := by
    have heq : (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) =
        ((m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ))) ^ 2 / 4 := by
      rw [div_pow, ← hsq_rpow]; ring
    exact heq ▸ hP_abs
  have hleaf_mass : 1 / (4 * M ^ lam * kappa * (n : ℝ)) ≤
      μ_bg.real {z : MaskedState n V | isLeaf z} := by
    have hY_bg : μ_bg.real {z : MaskedState n V | isLeaf z} =
        (∑ y : LeafSeq n V, ProbabilityTheory.vertexConductance c_bal (embedLeaf y)) /
          ProbabilityTheory.totalConductance c_bg := by
      have hY_eq : μ_bg.real {z : MaskedState n V | isLeaf z} =
          ∑ y : LeafSeq n V, μ_bg.real {embedLeaf y} := by
        rw [show ({z : MaskedState n V | isLeaf z} : Set _) =
            ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) from by
              ext z; simp [depth_eq_iff_isLeaf],
          ← MeasureTheory.sum_measureReal_singleton, ← aoar_sum_embedLeaf_eq_sum_depth_n]
      rw [hY_eq]
      have hpt : ∀ y : LeafSeq n V, μ_bg.real {embedLeaf y} =
          ProbabilityTheory.vertexConductance c_bal (embedLeaf y) /
            ProbabilityTheory.totalConductance c_bg := fun y ↦ by
        rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
            ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _,
          conductance_stationary_real_singleton htot_bg_pos (embedLeaf y)]
        congr 1; simp only [ProbabilityTheory.vertexConductance_def]
        exact Finset.sum_congr rfl fun u _ ↦
          congrArg NNReal.toReal (bgEdgeWeight_embedLeaf_eq_bal hacc'.2.2 hn lam y u)
      simp_rw [hpt, ← Finset.sum_div]
    have hY_bal : μ_bal.real {z : MaskedState n V | isLeaf z} =
        (∑ y : LeafSeq n V, ProbabilityTheory.vertexConductance c_bal (embedLeaf y)) /
          ProbabilityTheory.totalConductance c_bal := by
      have hY_eq : μ_bal.real {z : MaskedState n V | isLeaf z} =
          ∑ y : LeafSeq n V, μ_bal.real {embedLeaf y} := by
        rw [show ({z : MaskedState n V | isLeaf z} : Set _) =
            ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) from by
              ext z; simp [depth_eq_iff_isLeaf],
          ← MeasureTheory.sum_measureReal_singleton, ← aoar_sum_embedLeaf_eq_sum_depth_n]
      rw [hY_eq]
      have hpt : ∀ y : LeafSeq n V, μ_bal.real {embedLeaf y} =
          ProbabilityTheory.vertexConductance c_bal (embedLeaf y) /
            ProbabilityTheory.totalConductance c_bal := fun y ↦ by
        change (balStationary piRef vHat g).real {embedLeaf y} = _
        rw [balStationary_def, conductance_stationary_real_singleton htot_bal_pos (embedLeaf y)]
      simp_rw [hpt, ← Finset.sum_div]
    rw [hY_bg]
    calc 1 / (4 * M ^ lam * kappa * (n : ℝ))
        = (1 / M ^ lam) * (1 / (4 * kappa * (n : ℝ))) := by ring
      _ ≤ (1 / M ^ lam) * μ_bal.real {z : MaskedState n V | isLeaf z} :=
          mul_le_mul_of_nonneg_left hbal_mix.2.2.1.1 (by positivity)
      _ = (∑ y : LeafSeq n V, ProbabilityTheory.vertexConductance c_bal (embedLeaf y)) /
            (M ^ lam * ProbabilityTheory.totalConductance c_bal) := by rw [hY_bal]; ring
      _ ≤ (∑ y : LeafSeq n V, ProbabilityTheory.vertexConductance c_bal (embedLeaf y)) /
            ProbabilityTheory.totalConductance c_bg :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
            ProbabilityTheory.vertexConductance_nonneg _ _) htot_bg_pos htot_cmp.2
  have hroot_mass : (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ)) ≤ μ_bg.real {rootState n V} := by
    have hr_bg : μ_bg.real {rootState n V} =
        ProbabilityTheory.vertexConductance c_bg (rootState n V) /
          ProbabilityTheory.totalConductance c_bg := by
      rw [show μ_bg = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bg))⁻¹ •
          ProbabilityTheory.conductanceMeasure c_bg from bgStationary_def _ _ _ _ _,
        conductance_stationary_real_singleton htot_bg_pos (rootState n V)]
    have hr_bal : μ_bal.real {rootState n V} =
        ProbabilityTheory.vertexConductance c_bal (rootState n V) /
          ProbabilityTheory.totalConductance c_bal := by
      change (balStationary piRef vHat g).real {rootState n V} = _
      rw [balStationary_def, conductance_stationary_real_singleton htot_bal_pos (rootState n V)]
    rw [hr_bg]
    calc (m / M) ^ lam / (4 * kappa ^ 2 * (n : ℝ))
        = (m ^ lam / M ^ lam) * (1 / (4 * kappa ^ 2 * (n : ℝ))) := by
          rw [Real.div_rpow hm_pos.le hM_pos.le lam]; ring
      _ ≤ (m ^ lam / M ^ lam) * μ_bal.real {rootState n V} :=
          mul_le_mul_of_nonneg_left hbal_mix.2.2.1.2 (by positivity)
      _ = (m ^ lam * ProbabilityTheory.vertexConductance c_bal (rootState n V)) /
            (M ^ lam * ProbabilityTheory.totalConductance c_bal) := by rw [hr_bal]; ring
      _ ≤ ProbabilityTheory.vertexConductance c_bg (rootState n V) /
            (M ^ lam * ProbabilityTheory.totalConductance c_bal) :=
          div_le_div_of_nonneg_right (hdeg_cmp (rootState n V)).1 (by positivity)
      _ ≤ ProbabilityTheory.vertexConductance c_bg (rootState n V) /
            ProbabilityTheory.totalConductance c_bg :=
          div_le_div_of_nonneg_left (ProbabilityTheory.vertexConductance_nonneg _ _)
            htot_bg_pos htot_cmp.2
  have hleaf_cond :
      μ_bg[|{z : MaskedState n V | isLeaf z}] = tiltedTargetLeafMeasure piRef tau := by
    have hsum_pos : 0 < ∑ y : LeafSeq n V, μ_bg.real {embedLeaf y} := by
      have hY_eq : μ_bg.real {z : MaskedState n V | isLeaf z} =
          ∑ y : LeafSeq n V, μ_bg.real {embedLeaf y} := by
        rw [show ({z : MaskedState n V | isLeaf z} : Set _) =
            ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) from by
              ext z; simp [depth_eq_iff_isLeaf],
          ← MeasureTheory.sum_measureReal_singleton, ← aoar_sum_embedLeaf_eq_sum_depth_n]
      rw [← hY_eq]; exact lt_of_lt_of_le (by positivity) hleaf_mass
    exact cond_leaf_eq_tiltedTargetLeafMeasure hpi htau hsum_pos hbg_st.2.2.2.2.2.2
  have hrev_bg : K_bg.IsReversible μ_bg := by
    have h0 := ProbabilityTheory.isReversible_conductanceKernel
      (isConductanceNetwork_bgEdgeWeight piRef tau vHat s lam)
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at h0 ⊢
    exact fun u v ↦ by
      simp only [μ_bg, bgStationary_def, smul_apply, smul_eq_mul, mul_assoc]
      exact congrArg (_ * ·) (h0 u v)
  have hmix_gen : ∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bg.real {z₀} → 0 < δ → ∀ T : ℕ,
      64 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (6 * M ^ lam * kappa * (n : ℝ) / (min δ 1 * μ_bg.real {z₀})) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist ((P_bg ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) z₀).real {z : MaskedState n V | isLeaf z} := by
    intro z₀ δ hz₀ hδ T hT
    have hμz_le1 : μ_bg.real {z₀} ≤ 1 := by
      have h := measureReal_mono (Set.subset_univ {z₀}) (μ := μ_bg); rwa [probReal_univ] at h
    have hT' := bg_mix_gen_T_le hm_pos hM_pos hk_pos hn_pos hz₀ hμz_le1 hδ hT
    have hres := tvDist_stdLazyKernel_pow_cond_le K_bg μ_bg hrev_bg
      {z : MaskedState n V | isLeaf z} hz₀ (by positivity) hleaf_mass
      (by positivity) hP_gap' hδ hT'
    rw [hleaf_cond] at hres
    exact ⟨hres.1, le_trans (le_of_eq (by ring)) hres.2⟩
  have hmix_root : ∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
      128 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (12 * (M / m) ^ lam * kappa * (n : ℝ) / min δ 1) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist
          ((P_bg ^ T) (rootState n V))[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) (rootState n V)).real {z : MaskedState n V | isLeaf z} := by
    intro δ hδ T hT
    have hz₀ : 0 < μ_bg.real {rootState n V} := lt_of_lt_of_le (by positivity) hroot_mass
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hT' := bg_mix_root_T_le hm_pos hm_le1 h1_leM hlam hk_ge1 hn1 hroot_mass hδ hT
    have hres := tvDist_stdLazyKernel_pow_cond_le K_bg μ_bg hrev_bg
      {z : MaskedState n V | isLeaf z} hz₀ (by positivity) hleaf_mass
      (by positivity) hP_gap' hδ hT'
    rw [hleaf_cond] at hres
    exact ⟨hres.1, le_trans (le_of_eq (by ring)) hres.2⟩
  exact ⟨⟨hK_bot, hP_bot'⟩, ⟨hP_gap', hP_abs'⟩, ⟨hleaf_mass, hroot_mass⟩,
    hleaf_cond, hmix_gen, hmix_root⟩

/-- **Theorem (`thm:leaf mass probability`, `main/main_results.tex:110-117`)** under repaired
`ass:main_geometric_aoar_regular`: `μ_BG(Y) ≥ 1 / (4 M^λ κ n)`, equivalently
`μ_BG(Y) = 1 / (C M^λ κ n)` for some `0 < C ≤ 4`. -/
theorem leaf_mass_probability
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa m M : ℝ}
    (hreg : isMainGeometricAOARRegular piRef tau vHat kappa m M) {lam : ℝ} (hlam : 0 ≤ lam)
    (hn : 0 < n) :
    let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    1 / (4 * M ^ lam * kappa * (n : ℝ)) ≤ μ_bg.real {z : MaskedState n V | isLeaf z} ∧
      ∃ C : ℝ, 0 < C ∧ C ≤ 4 ∧
        μ_bg.real {z : MaskedState n V | isLeaf z} = 1 / (C * M ^ lam * kappa * (n : ℝ)) := by
  intro μ_bg
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hgb := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).2
  have hk_pos : 0 < kappa := by linarith [((isKappaAccurate_def _ _ _ _).mp hacc).1]
  have hM_pos : 0 < M := by linarith [((isGateBounded_def _ _ _ _ _).mp hgb).2.2.1]
  have hMlam_pos : 0 < M ^ lam := Real.rpow_pos_of_pos hM_pos lam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlb := (canonical_geometric_balanced_mixing hpi htau hZ hacc hgb hlam hn).2.2.1.1
  have hμ_pos : 0 < μ_bg.real {z : MaskedState n V | isLeaf z} :=
    lt_of_lt_of_le (by positivity) hlb
  let C : ℝ := (μ_bg.real {z : MaskedState n V | isLeaf z} * (M ^ lam * kappa * (n : ℝ)))⁻¹
  refine ⟨hlb, C, inv_pos.mpr (by positivity), ?_, ?_⟩
  · have hmul : (1 / 4 : ℝ) ≤ μ_bg.real {z : MaskedState n V | isLeaf z} *
        (M ^ lam * kappa * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hlb (by positivity : 0 ≤ M ^ lam * kappa * (n : ℝ))
      rwa [show 1 / (4 * M ^ lam * kappa * (n : ℝ)) * (M ^ lam * kappa * (n : ℝ)) = 1 / 4 by
        field_simp [hMlam_pos.ne', hk_pos.ne', hn_pos.ne']] at this
    dsimp only [C]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  · dsimp only [C]; field_simp [hμ_pos.ne', hMlam_pos.ne', hk_pos.ne', hn_pos.ne']

/-- **Theorem (`thm:main_aoar_sampler_guarantee`, `main/main_results.tex:124-142`)** under repaired
`ass:main_geometric_aoar_regular`: the lazy AOAR-VGB spectral gap satisfies
`γ(P_AOAR) ≥ (m / M)^{2λ} / (64 κ⁴ n²)` (both as `Kernel.spectralGap` and as eigenvalue gap
`Matrix.absSpectralGap` on `Z_+(x)`). -/
theorem main_aoar_sampler_guarantee
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa m M : ℝ}
    (hreg : isMainGeometricAOARRegular piRef tau vHat kappa m M) {lam : ℝ} (hlam : 0 ≤ lam)
    (hn : 0 < n) :
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    let P_bg := (ProbabilityTheory.conductanceKernel c_bg).stdLazyKernel
    let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bg.spectralGap μ_bg ∧
      (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤
        (conductanceSubMatrix c_bg (posSupportFinset piRef tau)).lazyChain.absSpectralGap := by
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hgb := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).2
  exact (canonical_geometric_balanced_mixing hpi htau hZ hacc hgb hlam hn).2.1

/-- **Corollary (`cor:mixing time main`, `main/main_results.tex:145-170`)** under repaired
`ass:main_geometric_aoar_regular`: general-start and root-start conditional mixing times and leaf
hitting mass lower bounds. -/
theorem mixing_time_main
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa m M : ℝ}
    (hreg : isMainGeometricAOARRegular piRef tau vHat kappa m M) {lam : ℝ} (hlam : 0 ≤ lam)
    (hn : 0 < n) :
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    let P_bg := (ProbabilityTheory.conductanceKernel c_bg).stdLazyKernel
    let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    (∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bg.real {z₀} → 0 < δ → ∀ T : ℕ,
      64 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (6 * M ^ lam * kappa * (n : ℝ) / (min δ 1 * μ_bg.real {z₀})) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist ((P_bg ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) z₀).real {z : MaskedState n V | isLeaf z}) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
      128 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (12 * (M / m) ^ lam * kappa * (n : ℝ) / min δ 1) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist
          ((P_bg ^ T) (rootState n V))[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
          ((P_bg ^ T) (rootState n V)).real {z : MaskedState n V | isLeaf z}) := by
  have hacc := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hgb := ((isMainGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).2
  exact (canonical_geometric_balanced_mixing hpi htau hZ hacc hgb hlam hn).2.2.2.2

/-- Joint non-vacuity of `isMainGeometricAOARRegular`, `leaf_mass_probability`,
`main_aoar_sampler_guarantee`, and `mixing_time_main` on a genuine non-degenerate instance
(`2 ≤ n`, `V = Bool`, non-constant `tau`, imperfect non-leaf verifier `vHat ≠ V*`, `1 < κ`,
strict unit bracket `0 < m < 1 < M`, and `0 < λ`). -/
theorem nonvacuity_main_geometric_aoar_mixing {n : ℕ} (hn : 2 ≤ n) :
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
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    let P_bg := (ProbabilityTheory.conductanceKernel c_bg).stdLazyKernel
    let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
    (∀ y, 0 < piRef y) ∧ (∑ y : LeafSeq n Bool, piRef y = 1) ∧
      (∀ y, 0 < tau y) ∧ tau (fun _ ↦ true) ≠ tau (fun _ ↦ false) ∧
      vHat (rootState n Bool) ≠ idealValue piRef tau (rootState n Bool) ∧
      0 < normConst piRef tau ∧ 1 < kappa ∧ 0 < m ∧ m < 1 ∧ 1 < M ∧ 0 < lam ∧
      isMainGeometricAOARRegular piRef tau vHat kappa m M ∧
      1 / (4 * M ^ lam * kappa * (n : ℝ)) ≤ μ_bg.real {z : MaskedState n Bool | isLeaf z} ∧
      (m / M) ^ (2 * lam) / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bg.spectralGap μ_bg ∧
      (∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
        128 * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
            Real.log (12 * (M / m) ^ lam * kappa * (n : ℝ) / min δ 1) ≤ (T : ℝ) →
          (1 / 2) * MeasureTheory.tvDist
            ((P_bg ^ T) (rootState n Bool))[|{z : MaskedState n Bool | isLeaf z}]
            (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
          1 / (8 * M ^ lam * kappa * (n : ℝ)) ≤
            ((P_bg ^ T) (rootState n Bool)).real {z : MaskedState n Bool | isLeaf z}) := by
  intro _ _ piRef tau vHat kappa m M lam c_bg P_bg μ_bg
  have hcard : (0 : ℝ) < Fintype.card (LeafSeq n Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hpi_pos : ∀ y, 0 < piRef y := fun _ ↦ inv_pos.mpr hcard
  have hpi_nn : ∀ y, 0 ≤ piRef y := fun y ↦ (hpi_pos y).le
  have hpi_sum : ∑ y : LeafSeq n Bool, piRef y = 1 := by
    simp only [piRef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have htau_bd : ∀ y, 1 / 2 ≤ tau y ∧ tau y ≤ 2 := fun y ↦ by dsimp [tau]; split_ifs <;> norm_num
  have htau_pos : ∀ y, 0 < tau y := fun y ↦ by linarith [(htau_bd y).1]
  have htau_nn : ∀ y, 0 ≤ tau y := fun y ↦ (htau_pos y).le
  have htau_ne : tau (fun _ ↦ true) ≠ tau (fun _ ↦ false) := by dsimp [tau]; norm_num
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ : 0 < normConst piRef tau := by
    have hge : 1 / 2 ≤ normConst piRef tau := by
      rw [normConst_def, ← mul_one (1 / 2 : ℝ), ← hpi_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).1, hpi_nn y]
    linarith
  have hideal_bd : ∀ z ∈ reachableStates piRef,
      1 / 2 ≤ idealValue piRef tau z ∧ idealValue piRef tau z ≤ 2 := fun z hz ↦ by
    have hM := mem_reachableStates_iff.mp hz
    have hlo : (1 / 2) * refMass piRef z ≤ tiltedMass piRef tau z := by
      rw [refMass_def, tiltedMass_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).1, hpi_nn y]
    have hhi : tiltedMass piRef tau z ≤ 2 * refMass piRef z := by
      rw [refMass_def, tiltedMass_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).2, hpi_nn y]
    rw [idealValue_eq_div hM.ne']
    exact ⟨(le_div_iff₀ hM).mpr (by linarith), (div_le_iff₀ hM).mpr (by linarith)⟩
  have hroot_r : rootState n Bool ∈ reachableStates piRef :=
    (mem_posSupport_iff.mp (rootState_mem_posSupport hpi_nn htau_nn hZ)).1
  have hroot_nl : ¬ isLeaf (rootState n Bool) :=
    not_isLeaf_iff_depth_lt.mpr (by rw [depth_rootState]; omega)
  have hv_root_ne : vHat (rootState n Bool) ≠ idealValue piRef tau (rootState n Bool) := by
    dsimp only [vHat]; simp only [hroot_nl, ↓reduceIte]
    have hVr : 0 < idealValue piRef tau (rootState n Bool) :=
      by linarith [(hideal_bd _ hroot_r).1]
    have hstep : 0 < 1 / (2 * (n : ℝ)) := by positivity
    nlinarith
  have hk_gt1 : 1 < kappa := by dsimp [kappa]; linarith [div_pos one_pos hn_pos]
  have ha_ge1 : 1 ≤ 1 + 1 / (2 * (n : ℝ)) := le_add_of_nonneg_right (by positivity)
  have ha_le_k : 1 + 1 / (2 * (n : ℝ)) ≤ kappa := by
    dsimp [kappa]; gcongr; linarith
  have ha_le_54 : 1 + 1 / (2 * (n : ℝ)) ≤ 5 / 4 := by
    have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hacc : isKappaAccurate piRef tau vHat kappa := by
    refine (isKappaAccurate_def _ _ _ _).mpr ⟨hk_gt1.le, fun z _ hnl ↦ ?_,
      (isTerminalAnchored_def _ _).mpr fun y ↦ ?_⟩
    · dsimp only [vHat]; simp only [hnl, ↓reduceIte]
      have hVnn : 0 ≤ idealValue piRef tau z := idealValue_nonneg hpi_nn htau_nn z
      have hinv_le1 : kappa⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_gt1.le
      exact ⟨mul_le_mul_of_nonneg_right (hinv_le1.trans ha_ge1) hVnn,
        mul_le_mul_of_nonneg_right ha_le_k hVnn⟩
    · dsimp only [vHat]; simp only [isLeaf_embedLeaf, ↓reduceIte]
      exact idealValue_embedLeaf_of_pos (hpi_pos y)
  have hgb : isGateBounded piRef tau vHat m M := by
    refine (isGateBounded_def _ _ _ _ _).mpr ⟨by norm_num [m], by norm_num [m], by norm_num [M],
      fun z hz hnl ↦ ?_⟩
    have hbd := hideal_bd z (posSupport_subset_reachableStates hz)
    dsimp only [vHat]; simp only [hnl, ↓reduceIte]
    exact ⟨by dsimp [m]; nlinarith [hbd.1], by dsimp [M]; nlinarith [hbd.2]⟩
  have hreg : isMainGeometricAOARRegular piRef tau vHat kappa m M :=
    (isMainGeometricAOARRegular_def _ _ _ _ _ _).mpr ⟨hacc, hgb⟩
  exact ⟨hpi_pos, hpi_sum, htau_pos, htau_ne, hv_root_ne, hZ, hk_gt1, by norm_num [m],
    by norm_num [m], by norm_num [M], by norm_num [lam], hreg,
    (leaf_mass_probability hpi_nn htau_nn hZ hreg zero_le_one (by omega)).1,
    (main_aoar_sampler_guarantee hpi_nn htau_nn hZ hreg zero_le_one (by omega)).1,
    (mixing_time_main hpi_nn htau_nn hZ hreg zero_le_one (by omega)).2⟩

end GeometricMixingGuarantees

end Papers.arxiv_2606_28301

end
