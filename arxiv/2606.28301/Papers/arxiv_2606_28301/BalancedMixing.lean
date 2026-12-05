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

public import Papers.arxiv_2606_28301.FixedOrderTrees
public import Papers.arxiv_2606_28301.SpectralGapBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Balanced AOAR-VGB Leaf Law and Mixing Guarantee

This module defines the lifted leaf target measure `tiltedTargetLeafMeasure`, proves conditional
leaf-law identification (`cond_leaf_eq_tiltedTargetLeafMeasure`), introduces the canonical balanced
depth weights (`canonicalBalDepthWeight`) and finite positive target support (`posSupportFinset`),
and establishes the polynomial mixing-time and leaf-mass guarantee for canonical balanced AOAR-VGB
(`thm:canonical_balanced_mixing`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- `\label{thm:canonical_balanced_mixing}`: `canonical_balanced_mixing`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 1. Lifted Leaf Target Measure and Conditional Leaf Law -/

section TiltedTargetLeafMeasure

/-- Target distribution `π*(· | x)` lifted to `MaskedState n V` on leaf configurations
`{embedLeaf y | y ∈ V^n}`. -/
noncomputable def tiltedTargetLeafMeasure {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ) :
    Measure (MaskedState n V) :=
  ∑ y : LeafSeq n V, ENNReal.ofReal (tiltedTarget piRef tau y) • Measure.dirac (embedLeaf y)

theorem tiltedTargetLeafMeasure_def {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ) :
    tiltedTargetLeafMeasure piRef tau =
      ∑ y : LeafSeq n V,
        ENNReal.ofReal (tiltedTarget piRef tau y) • Measure.dirac (embedLeaf y) := by
  rfl

private lemma isFiniteMeasure_tiltedTargetLeafMeasure {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] (piRef tau : LeafSeq n V → ℝ) :
    IsFiniteMeasure (tiltedTargetLeafMeasure piRef tau) := ⟨by
  rw [tiltedTargetLeafMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

theorem isProbabilityMeasure_tiltedTargetLeafMeasure {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau) :
    IsProbabilityMeasure (tiltedTargetLeafMeasure piRef tau) := ⟨by
  rw [tiltedTargetLeafMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ tiltedTarget_nonneg hpi htau y),
    sum_tiltedTarget hZ.ne', ENNReal.ofReal_one]⟩

theorem tiltedTargetLeafMeasure_real_embedLeaf {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (y : LeafSeq n V) :
    (tiltedTargetLeafMeasure piRef tau).real {embedLeaf y} = tiltedTarget piRef tau y := by
  classical
  rw [tiltedTargetLeafMeasure_def, Measure.real_def]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by
      have hne : embedLeaf y' ≠ embedLeaf y := fun h ↦ hy' (embedLeaf_injective h)
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ y) h)]
  simp [ENNReal.toReal_ofReal (tiltedTarget_nonneg hpi htau y)]

theorem tiltedTargetLeafMeasure_real_singleton_of_not_isLeaf {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) {z : MaskedState n V} (hz : ¬ isLeaf z) :
    (tiltedTargetLeafMeasure piRef tau).real {z} = 0 := by
  rw [tiltedTargetLeafMeasure_def, Measure.real_def]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [Finset.sum_eq_zero fun y _ ↦ by
    have hne : embedLeaf y ≠ z := fun h ↦ hz (h ▸ isLeaf_embedLeaf y)
    simp [hne], ENNReal.toReal_zero]

theorem cond_leaf_eq_tiltedTargetLeafMeasure {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {μ : Measure (MaskedState n V)} [IsFiniteMeasure μ]
    (hleaf_pos : 0 < ∑ y : LeafSeq n V, μ.real {embedLeaf y})
    (hlaw : ∀ y : LeafSeq n V,
      μ.real {embedLeaf y} / (∑ y' : LeafSeq n V, μ.real {embedLeaf y'}) =
        tiltedTarget piRef tau y) :
    μ[|{z : MaskedState n V | isLeaf z}] = tiltedTargetLeafMeasure piRef tau := by
  classical
  let Y : Set (MaskedState n V) := {z | isLeaf z}
  have hY_meas : MeasurableSet Y := MeasurableSet.of_discrete
  have hμY_eq : μ.real Y = ∑ y : LeafSeq n V, μ.real {embedLeaf y} := by
    have hY_fin : Y = ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) := by
      ext z; simp [Y, depth_eq_iff_isLeaf]
    rw [hY_fin, ← MeasureTheory.sum_measureReal_singleton, ← aoar_sum_embedLeaf_eq_sum_depth_n]
  have hμY_ne0 : μ Y ≠ 0 := fun h ↦ by
    have : μ.real Y = 0 := by simp [Measure.real_def, h]
    linarith
  have _ : IsProbabilityMeasure μ[|Y] := ProbabilityTheory.cond_isProbabilityMeasure hμY_ne0
  have _ := isFiniteMeasure_tiltedTargetLeafMeasure piRef tau
  apply Measure.ext_iff_singleton.mpr; intro z
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ[|Y] {z}),
    ← ENNReal.ofReal_toReal (measure_ne_top (tiltedTargetLeafMeasure piRef tau) {z})]
  simp_rw [← Measure.real_def]
  by_cases hz : isLeaf z
  · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hz
    have hy_inter : Y ∩ {embedLeaf y} = {embedLeaf y} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (isLeaf_embedLeaf y))
    rw [tiltedTargetLeafMeasure_real_embedLeaf hpi htau y, Measure.real_def,
      ProbabilityTheory.cond_apply hY_meas, hy_inter,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
      inv_mul_eq_div, hμY_eq, hlaw y]
  · rw [tiltedTargetLeafMeasure_real_singleton_of_not_isLeaf piRef tau hz, Measure.real_def,
      ProbabilityTheory.cond_apply hY_meas,
      Set.inter_singleton_eq_empty.mpr (by simpa [Y] using hz), measure_empty, mul_zero,
      ENNReal.toReal_zero]

end TiltedTargetLeafMeasure

/-! ### 2. Canonical Balanced AOAR-VGB Mixing Guarantee (`thm:canonical_balanced_mixing`) -/

section CanonicalBalancedMixing

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical forward balanced linear coefficient `β_k` (`β_0 = 1`, `β_k = k` for `k ≥ 1`). -/
def canonicalBalBeta (k : ℕ) : ℝ := if k = 0 then 1 else (k : ℝ)

theorem canonicalBalBeta_def (k : ℕ) :
    canonicalBalBeta k = if k = 0 then 1 else (k : ℝ) := by rfl

/-- Canonical backward balanced linear coefficient `α_k` (`α_n = 1`, `α_k = n - k` for `k < n`). -/
def canonicalBalAlpha (n k : ℕ) : ℝ := if k = n then 1 else ((n - k : ℕ) : ℝ)

theorem canonicalBalAlpha_def (n k : ℕ) :
    canonicalBalAlpha n k = if k = n then 1 else ((n - k : ℕ) : ℝ) := by rfl

/-- Canonical balanced depth edge weight `g_k = C(n - 1, k - 1)^{-1}` (`1 ≤ k ≤ n`). -/
noncomputable def canonicalBalDepthWeight (n : ℕ) : ℕ → ℝ :=
  balDepthWeight canonicalBalBeta (canonicalBalAlpha n) 1

theorem canonicalBalDepthWeight_def (n : ℕ) :
    canonicalBalDepthWeight n = balDepthWeight canonicalBalBeta (canonicalBalAlpha n) 1 := by rfl

theorem canonicalBalDepthWeight_eq_inv_choose {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    canonicalBalDepthWeight m k = ((Nat.choose (m - 1) (k - 1) : ℝ))⁻¹ := by
  let _ : MeasurableSpace (MaskedState m Unit) := ⊤
  let _ : MeasurableSingletonClass (MaskedState m Unit) := ⟨fun _ ↦ trivial⟩
  let piU : LeafSeq m Unit → ℝ := fun _ ↦ 1
  let tauU : LeafSeq m Unit → ℝ := fun _ ↦ 1
  have hZU : 0 < normConst piU tauU := by simp [normConst_def, piU, tauU]
  have hm : 0 < m := lt_of_lt_of_le hk1 hkm
  exact (canonical_balanced_aoar (n := m) (V := Unit) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) hm hZU).1 k hk1 hkm

theorem canonicalBalDepthWeight_eq_sCoeff {m k : ℕ} (hkm : k < m) :
    canonicalBalDepthWeight m (k + 1) = sCoeff m k 1 := by
  rw [canonicalBalDepthWeight_eq_inv_choose (by omega) hkm, show k + 1 - 1 = k by omega,
    sCoeff_single]

/-- Finite-set version of the positive target support `Z_+(x)`. -/
noncomputable def posSupportFinset (piRef tau : LeafSeq n V → ℝ) : Finset (MaskedState n V) :=
  Finset.univ.filter (· ∈ posSupport piRef tau)

theorem posSupportFinset_def (piRef tau : LeafSeq n V → ℝ) :
    posSupportFinset piRef tau = Finset.univ.filter (· ∈ posSupport piRef tau) := by rfl

@[simp] theorem mem_posSupportFinset_iff {piRef tau : LeafSeq n V → ℝ} {z : MaskedState n V} :
    z ∈ posSupportFinset piRef tau ↔ z ∈ posSupport piRef tau := by
  simp [posSupportFinset_def]

theorem balEdgeWeight_eq_zero_of_notMem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (g : ℕ → ℝ) {z : MaskedState n V}
    (hz : z ∉ posSupport piRef tau) (u : MaskedState n V) :
    balEdgeWeight piRef vHat g z u = 0 := by
  by_cases hadj : aoarAdj piRef z u
  · obtain ⟨hzr, hur, hdir⟩ := (aoarAdj_def _ _ _).mp hadj
    have zero_plugged : ∀ w ∈ reachableStates piRef, w ∉ posSupport piRef tau →
        pluggedTiltedMass piRef vHat w = 0 := fun w hwr hwn ↦ by
      have hU0 : tiltedMass piRef tau w = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hwn (mem_posSupport_iff.mpr ⟨hwr, h⟩))
          (tiltedMass_nonneg hpi htau w)
      have hP_bd := isKappaAccurate_pluggedTiltedMass hpi htau hacc w
      have hP_nn := pluggedTiltedMass_nonneg hpi (isKappaAccurate_nonneg hpi htau hacc w hwr)
      rw [hU0, mul_zero, mul_zero] at hP_bd
      exact le_antisymm hP_bd.2 hP_nn
    rw [balEdgeWeight_def]
    rcases aoarAdj_depth_cases hadj with hlt | hlt
    · have hun : u ∉ posSupport piRef tau := fun hu_pos ↦ by
        rcases hdir with ⟨j, hj, a, rfl⟩ | ⟨i, hi, a, hzu⟩
        · have hz_eq : z = remaskSite (revealSite z j a) j :=
            (remaskSite_revealSite_of_notMem hj a).symm
          exact hz (hz_eq ▸ remaskSite_mem_posSupport hpi htau hu_pos j)
        · have := congrArg depth hzu; rw [depth_revealSite_of_notMem hi a] at this; omega
      simp [hadj, hlt, zero_plugged u hur hun]
    · have hnl : ¬ depth z < depth u := by omega
      simp [hadj, hnl, zero_plugged z hzr hz]
  · simp [balEdgeWeight_def, hadj]

theorem balWeightedDegree_pos_of_mem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {z : MaskedState n V}
    (hz : z ∈ posSupport piRef tau) :
    0 < ProbabilityTheory.vertexConductance
      (balEdgeWeight piRef vHat (canonicalBalDepthWeight n)) z := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hk_pos : 0 < kappa := by linarith [hacc'.1]
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  have hUz : 0 < tiltedMass piRef tau z := (mem_posSupport_iff.mp hz).2
  have hPz : 0 < pluggedTiltedMass piRef vHat z :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hUz)
      (isKappaAccurate_pluggedTiltedMass hpi htau hacc z).1
  by_cases h0 : 0 < depth z
  · have hne : (revealedSet z).Nonempty := Finset.card_pos.mp (depth_def z ▸ h0)
    obtain ⟨i, hi⟩ := hne
    let p := remaskSite z i
    have hp : p ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
    have hadj : aoarAdj piRef z p := (mem_aoarNeighbors_iff hpi).mp
      (by rw [aoarNeighbors_eq_union hzr]; exact Finset.mem_union_right _ hp)
    have hdp : depth p + 1 = depth z := depth_remaskSite_of_mem hi
    have hnl : ¬ depth z < depth p := by omega
    have hg_pos : 0 < canonicalBalDepthWeight n (depth z) := by
      rw [canonicalBalDepthWeight_eq_inv_choose h0 (depth_le z), inv_pos]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by have := depth_le z; omega))
    have he_pos : 0 < (balEdgeWeight piRef vHat (canonicalBalDepthWeight n) z p : ℝ) := by
      rw [balEdgeWeight_def]; simp only [hadj, hnl, ↓reduceIte]
      rw [Real.coe_toNNReal _ (mul_nonneg hg_pos.le hPz.le)]
      exact mul_pos hg_pos hPz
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
      have := tiltedMass_nonneg hpi htau c
      by_contra hM
      have hM0 : refMass piRef c = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hM h) (refMass_nonneg hpi c)
      rw [← refMass_mul_idealValue hpi htau, hM0, zero_mul] at ha_pos; linarith
    have hadj : aoarAdj piRef z c := (aoarAdj_def _ _ _).mpr ⟨hzr, hcr, Or.inl ⟨j, hj, a, rfl⟩⟩
    have hdc : depth c = 1 := by
      rw [depth_revealSite_of_notMem hj a]; omega
    have hdz0 : depth z = 0 := by omega
    have hg_pos : 0 < canonicalBalDepthWeight n 1 := by
      rw [canonicalBalDepthWeight_eq_inv_choose le_rfl hn, inv_pos]; norm_num
    have hPc : 0 < pluggedTiltedMass piRef vHat c :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) ha_pos)
        (isKappaAccurate_pluggedTiltedMass hpi htau hacc c).1
    have he_pos : 0 < (balEdgeWeight piRef vHat (canonicalBalDepthWeight n) z c : ℝ) := by
      rw [balEdgeWeight_def]; simp only [hadj, hdc, hdz0, zero_lt_one, ↓reduceIte]
      rw [Real.coe_toNNReal _ (mul_nonneg hg_pos.le hPc.le)]
      exact mul_pos hg_pos hPc
    rw [ProbabilityTheory.vertexConductance_def]
    exact lt_of_lt_of_le he_pos (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_univ c))

/-- **Theorem (`thm:canonical_balanced_mixing`, `appendix/aoar_vgb.tex:820-966`)**:
under `κ`-accurate verifiers (`ass:aoar_kappa_accuracy`), the lazy canonical balanced AOAR-VGB
chain satisfies `Φ(P_BAL) ≥ 1 / (8 κ² n)`, `γ(P_BAL) ≥ 1 / (64 κ⁴ n²)`, `μ_BAL(Y) ≥ 1 / (4 κ n)`,
`μ_BAL(∅) ≥ 1 / (4 κ² n)`, exact leaf law `μ_BAL(· | Y) = π*(· | x)`, and explicit polynomial
mixing-time bounds for both general and root initializations. -/
theorem canonical_balanced_mixing
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) :
    let g := canonicalBalDepthWeight n
    let c_bal := balEdgeWeight piRef vHat g
    let K_bal := ProbabilityTheory.conductanceKernel c_bal
    let P_bal := K_bal.stdLazyKernel
    let μ_bal := balStationary piRef vHat g
    (1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ K_bal.bottleneckRatio μ_bal ∧
      1 / (8 * kappa ^ 2 * (n : ℝ)) ≤ P_bal.bottleneckRatio μ_bal) ∧
    (1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bal.spectralGap μ_bal ∧
      1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤
        (conductanceSubMatrix c_bal (posSupportFinset piRef tau)).lazyChain.absSpectralGap) ∧
    (1 / (4 * kappa * (n : ℝ)) ≤ μ_bal.real {z : MaskedState n V | isLeaf z} ∧
      1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ μ_bal.real {rootState n V}) ∧
    μ_bal[|{z : MaskedState n V | isLeaf z}] = tiltedTargetLeafMeasure piRef tau ∧
    (∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bal.real {z₀} → 0 < δ → ∀ T : ℕ,
      64 * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (6 * kappa * (n : ℝ) / (min δ 1 * μ_bal.real {z₀})) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist ((P_bal ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * kappa * (n : ℝ)) ≤ ((P_bal ^ T) z₀).real {z : MaskedState n V | isLeaf z}) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
      64 * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (12 * kappa ^ 2 * (n : ℝ) ^ 2 / min δ 1) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist
          ((P_bal ^ T) (rootState n V))[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * kappa * (n : ℝ)) ≤
          ((P_bal ^ T) (rootState n V)).real {z : MaskedState n V | isLeaf z}) := by
  intro g c_bal K_bal P_bal μ_bal
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hk_pos : 0 < kappa := by linarith [hacc'.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f_perm : Equiv.Perm (Fin n) → MaskedState n V → MaskedState n V → ℝ≥0 :=
    fixedOrderEdgeWeight piRef vHat
  let F : ℝ≥0 := ((n - 1).factorial : ℝ≥0)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let c_sum : MaskedState n V → MaskedState n V → ℝ≥0 := fun u v ↦ ∑ ω, f_perm ω u v
  have hc_sum_eq : c_sum = fun u v ↦ F * c_bal u v := by
    ext u v
    have hbeta_eq : canonicalBalBeta = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else (k : ℝ) :=
      funext canonicalBalBeta_def
    have halpha_eq : canonicalBalAlpha n = fun k ↦ if k = n then (1 : ℝ) else ((n - k : ℕ) : ℝ) :=
      funext (canonicalBalAlpha_def n)
    have htree := canonical_as_sum_of_trees piRef vHat u v
    dsimp only [c_sum, f_perm, F, c_bal, g]
    rw [NNReal.coe_sum, NNReal.coe_mul, canonicalBalDepthWeight_def, hbeta_eq, halpha_eq, htree]
    rfl
  have htot_perm_pos : ∀ ω, 0 < ProbabilityTheory.totalConductance (f_perm ω) :=
    fun ω ↦ totalConductance_fixedOrderEdgeWeight_pos hpi htau hZ hacc hn ω
  have htot_sum_pos : 0 < ProbabilityTheory.totalConductance c_sum := by
    rw [totalConductance_sum]
    exact Finset.sum_pos (fun ω _ ↦ htot_perm_pos ω) Finset.univ_nonempty
  have hK_eq : ProbabilityTheory.conductanceKernel c_sum = K_bal := by
    change ProbabilityTheory.conductanceKernel c_sum = ProbabilityTheory.conductanceKernel c_bal
    rw [hc_sum_eq]; exact conductanceKernel_smul_eq c_bal hF_pos
  have htot_bal_pos : 0 < ProbabilityTheory.totalConductance c_bal := by
    have htot' : ProbabilityTheory.totalConductance c_sum =
        (F : ℝ) * ProbabilityTheory.totalConductance c_bal := by
      simp only [hc_sum_eq, ProbabilityTheory.totalConductance_eq_sum_sum, NNReal.coe_mul,
        ← Finset.mul_sum]
    rw [htot'] at htot_sum_pos
    exact pos_of_mul_pos_right htot_sum_pos (NNReal.coe_nonneg F)
  have hμ_eq : ((ENNReal.ofReal (ProbabilityTheory.totalConductance c_sum))⁻¹ •
      ProbabilityTheory.conductanceMeasure c_sum) = μ_bal := by
    change _ = balStationary piRef vHat g
    rw [balStationary_def]
    rw [show c_sum = fun u v ↦ F * c_bal u v from hc_sum_eq]
    exact conductanceStationary_smul_eq c_bal hF_pos htot_bal_pos
  have hk2n_le : 1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ 1 := by
    have : 1 ≤ 4 * kappa ^ 2 * (n : ℝ) := by
      have : 1 ≤ kappa ^ 2 := by nlinarith [hacc'.1]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact (div_le_one (by positivity)).mpr this
  have hK_bot : 1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ K_bal.bottleneckRatio μ_bal := by
    rw [← hK_eq, ← hμ_eq]
    refine sum_graph_conductance_common_root f_perm
      (fun ω ↦ isConductanceNetwork_fixedOrderEdgeWeight piRef vHat ω) hk2n_le
      htot_sum_pos (rootState n V) fun A _ hroot _ ω hω ↦ ?_
    have hω' : 0 < ∑ z ∈ Finset.univ.filter (· ∈ A),
        fixedOrderWeightedDegree piRef vHat ω z := by
      simpa only [fixedOrderWeightedDegree_def] using hω
    have hratio := fixedOrder_conductanceRatio_ge_of_root_notMem hpi htau hZ hacc hn ω hroot hω'
    rwa [fixedOrderStationary_def] at hratio
  have hout : ∀ z ∉ posSupportFinset piRef tau, ∀ u, c_bal z u = 0 := fun z hz u ↦
    balEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc g (by simpa using hz) u
  have hdeg : ∀ z ∈ posSupportFinset piRef tau,
      0 < ProbabilityTheory.vertexConductance c_bal z := fun z hz ↦
    balWeightedDegree_pos_of_mem_posSupport hpi htau hacc hn (by simpa using hz)
  have hS_ne : (posSupportFinset piRef tau).Nonempty :=
    ⟨rootState n V, mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)⟩
  have hK_bot' : 1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ K_bal.bottleneckRatio
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c_bal))⁻¹ •
        ProbabilityTheory.conductanceMeasure c_bal) := by
    rwa [← balStationary_def]
  obtain ⟨hP_bot, hP_gap, hP_abs⟩ := conductance_lazy_mixing_bounds c_bal
    (posSupportFinset piRef tau) (isConductanceNetwork_balEdgeWeight piRef vHat g)
    hout hdeg hS_ne (by positivity) hk2n_le hK_bot'
  have hP_bot' : 1 / (8 * kappa ^ 2 * (n : ℝ)) ≤ P_bal.bottleneckRatio μ_bal := by
    rw [show μ_bal = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bal))⁻¹ •
      ProbabilityTheory.conductanceMeasure c_bal from balStationary_def _ _ _]
    exact (le_of_eq (by ring)).trans hP_bot
  have hP_gap' : 1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bal.spectralGap μ_bal := by
    rw [show μ_bal = (ENNReal.ofReal (ProbabilityTheory.totalConductance c_bal))⁻¹ •
      ProbabilityTheory.conductanceMeasure c_bal from balStationary_def _ _ _]
    exact (le_of_eq (by ring)).trans hP_gap
  have hP_abs' : 1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2) ≤
      (conductanceSubMatrix c_bal (posSupportFinset piRef tau)).lazyChain.absSpectralGap :=
    (le_of_eq (by ring)).trans hP_abs
  have hbal := balanced_weighted_graph hpi (isKappaAccurate_nonneg hpi htau hacc) hacc'.2.2 hn hZ
    (beta := canonicalBalBeta) (alpha := canonicalBalAlpha n)
    (g₁ := (1 : ℝ)) zero_lt_one (fun k _ ↦ by
      rw [canonicalBalBeta_def]
      split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)])
    (fun k _ hkn ↦ by
      rw [canonicalBalAlpha_def]; split_ifs with h
      · exact zero_lt_one
      · exact Nat.cast_pos.mpr (by omega))
    (γ := 1) zero_le_one
  have _ : IsProbabilityMeasure μ_bal := by
    change IsProbabilityMeasure (balStationary piRef vHat (canonicalBalDepthWeight n))
    rw [canonicalBalDepthWeight_def]; exact hbal.2.2.2.1
  have hrev_bal : K_bal.IsReversible μ_bal := by
    have h0 := ProbabilityTheory.isReversible_conductanceKernel
      (isConductanceNetwork_balEdgeWeight piRef vHat g)
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at h0 ⊢
    exact fun u v ↦ by
      simp only [μ_bal, balStationary_def, smul_apply, smul_eq_mul, mul_assoc]
      exact congrArg (_ * ·) (h0 u v)
  have hleaf_mass : 1 / (4 * kappa * (n : ℝ)) ≤ μ_bal.real {z : MaskedState n V | isLeaf z} := by
    rw [← hμ_eq, conductance_stationary_real_eq htot_sum_pos {z | isLeaf z}, totalConductance_sum]
    dsimp only [c_sum]
    simp_rw [vertexConductance_sum]
    rw [Finset.sum_comm]
    refine ratio_of_sums_ge Finset.univ
      (fun ω ↦ ∑ z ∈ Finset.univ.filter (· ∈ {z : MaskedState n V | isLeaf z}),
        ProbabilityTheory.vertexConductance (f_perm ω) z)
      (fun ω ↦ ProbabilityTheory.totalConductance (f_perm ω))
      (fun ω _ ↦ (htot_perm_pos ω).le)
      (Finset.sum_pos (fun ω _ ↦ htot_perm_pos ω) Finset.univ_nonempty) fun ω _ ↦ ?_
    have h := fixedOrderStationary_leaf_mass_ge hpi htau hZ hacc hn ω
    rw [fixedOrderStationary_def, conductance_stationary_real_eq (htot_perm_pos ω) {z | isLeaf z},
      le_div_iff₀ (htot_perm_pos ω)] at h
    simpa only [fixedOrderWeightedDegree_def] using h
  have hroot_mass : 1 / (4 * kappa ^ 2 * (n : ℝ)) ≤ μ_bal.real {rootState n V} := by
    rw [← hμ_eq, conductance_stationary_real_singleton htot_sum_pos (rootState n V),
      vertexConductance_sum, totalConductance_sum]
    refine ratio_of_sums_ge Finset.univ
      (fun ω ↦ ProbabilityTheory.vertexConductance (f_perm ω) (rootState n V))
      (fun ω ↦ ProbabilityTheory.totalConductance (f_perm ω))
      (fun ω _ ↦ (htot_perm_pos ω).le)
      (Finset.sum_pos (fun ω _ ↦ htot_perm_pos ω) Finset.univ_nonempty) fun ω _ ↦ ?_
    have hd := fixedOrderWeightedDegree_rootState_ge hpi htau hZ hacc hn ω
    have ht := totalConductance_fixedOrderEdgeWeight_le hpi htau hacc ω
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    have ht' : ProbabilityTheory.totalConductance (f_perm ω) ≤
        4 * kappa * (n : ℝ) * normConst piRef tau := by
      have : 2 * kappa * ((n + 1 : ℕ) : ℝ) * normConst piRef tau ≤
          4 * kappa * (n : ℝ) * normConst piRef tau := by
        calc 2 * kappa * ((n + 1 : ℕ) : ℝ) * normConst piRef tau
            ≤ 2 * kappa * (2 * (n : ℝ)) * normConst piRef tau := by gcongr
          _ = 4 * kappa * (n : ℝ) * normConst piRef tau := by ring
      exact ht.trans this
    have hmul : (1 / (4 * kappa ^ 2 * (n : ℝ))) * ProbabilityTheory.totalConductance (f_perm ω) ≤
        kappa⁻¹ * normConst piRef tau := by
      calc (1 / (4 * kappa ^ 2 * (n : ℝ))) * ProbabilityTheory.totalConductance (f_perm ω)
          ≤ (1 / (4 * kappa ^ 2 * (n : ℝ))) * (4 * kappa * (n : ℝ) * normConst piRef tau) :=
            mul_le_mul_of_nonneg_left ht' (by positivity)
        _ = kappa⁻¹ * normConst piRef tau := by field_simp [hk_pos.ne', hn_pos.ne']
    exact hmul.trans (by simpa only [fixedOrderWeightedDegree_def] using hd)
  have hleaf_cond :
      μ_bal[|{z : MaskedState n V | isLeaf z}] = tiltedTargetLeafMeasure piRef tau := by
    have hsum_pos : 0 < ∑ y : LeafSeq n V, μ_bal.real {embedLeaf y} := by
      have hY_eq : μ_bal.real {z : MaskedState n V | isLeaf z} =
          ∑ y : LeafSeq n V, μ_bal.real {embedLeaf y} := by
        rw [show ({z : MaskedState n V | isLeaf z} : Set _) =
          ↑(Finset.univ.filter fun z : MaskedState n V ↦ depth z = n) from by
            ext z; simp [depth_eq_iff_isLeaf],
          ← MeasureTheory.sum_measureReal_singleton, ← aoar_sum_embedLeaf_eq_sum_depth_n]
      rw [← hY_eq]; exact lt_of_lt_of_le (by positivity) hleaf_mass
    exact cond_leaf_eq_tiltedTargetLeafMeasure hpi htau hsum_pos hbal.2.2.2.2.2.2
  have hmix_gen : ∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bal.real {z₀} → 0 < δ → ∀ T : ℕ,
      64 * kappa ^ 4 * (n : ℝ) ^ 2 *
          Real.log (6 * kappa * (n : ℝ) / (min δ 1 * μ_bal.real {z₀})) ≤ (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist ((P_bal ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * kappa * (n : ℝ)) ≤ ((P_bal ^ T) z₀).real {z : MaskedState n V | isLeaf z} := by
    intro z₀ δ hz₀ hδ T hT
    have hμz_le1 : μ_bal.real {z₀} ≤ 1 := by
      have h := measureReal_mono (Set.subset_univ {z₀}) (μ := μ_bal); rwa [probReal_univ] at h
    have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hsqrt_ge : μ_bal.real {z₀} ≤ Real.sqrt (μ_bal.real {z₀}) := by
      calc μ_bal.real {z₀} = Real.sqrt (μ_bal.real {z₀}) * Real.sqrt (μ_bal.real {z₀}) :=
            (Real.mul_self_sqrt hz₀.le).symm
        _ ≤ 1 * Real.sqrt (μ_bal.real {z₀}) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hμz_le1) (Real.sqrt_nonneg _)
        _ = Real.sqrt (μ_bal.real {z₀}) := one_mul _
    have harg_le : 3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) * Real.sqrt (μ_bal.real {z₀})) ≤
        6 * kappa * (n : ℝ) / (min δ 1 * μ_bal.real {z₀}) := by
      rw [show 3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) * Real.sqrt (μ_bal.real {z₀})) =
        6 * kappa * (n : ℝ) / (min δ 1 * Real.sqrt (μ_bal.real {z₀})) by
          field_simp [hk_pos.ne', hn_pos.ne', hmin_pos.ne', (Real.sqrt_pos.mpr hz₀).ne']; ring]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hmin_pos hz₀)
        (mul_le_mul_of_nonneg_left hsqrt_ge hmin_pos.le)
    have hT' : (1 / (1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2))) *
        Real.log (3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) *
          Real.sqrt (μ_bal.real {z₀}))) ≤ (T : ℝ) := by
      rw [one_div_one_div]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le)
        (by positivity)) hT
    have hres := tvDist_stdLazyKernel_pow_cond_le K_bal μ_bal hrev_bal
      {z : MaskedState n V | isLeaf z} hz₀ (by positivity) hleaf_mass
      (by positivity) hP_gap' hδ hT'
    rw [hleaf_cond] at hres
    exact ⟨hres.1, le_trans (le_of_eq (by ring)) hres.2⟩
  have hmix_root : ∀ (δ : ℝ), 0 < δ → ∀ T : ℕ,
      64 * kappa ^ 4 * (n : ℝ) ^ 2 * Real.log (12 * kappa ^ 2 * (n : ℝ) ^ 2 / min δ 1) ≤
          (T : ℝ) →
        (1 / 2) * MeasureTheory.tvDist
          ((P_bal ^ T) (rootState n V))[|{z : MaskedState n V | isLeaf z}]
          (tiltedTargetLeafMeasure piRef tau) ≤ δ ∧
        1 / (8 * kappa * (n : ℝ)) ≤
          ((P_bal ^ T) (rootState n V)).real {z : MaskedState n V | isLeaf z} := by
    intro δ hδ T hT
    have hz₀ : 0 < μ_bal.real {rootState n V} := lt_of_lt_of_le (by positivity) hroot_mass
    have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hsqrt_ge :
        1 / (2 * kappa * Real.sqrt (n : ℝ)) ≤ Real.sqrt (μ_bal.real {rootState n V}) := by
      rw [show 1 / (2 * kappa * Real.sqrt (n : ℝ)) = Real.sqrt (1 / (4 * kappa ^ 2 * (n : ℝ))) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_sq hk_pos.le]]
      exact Real.sqrt_le_sqrt hroot_mass
    have harg_le : 3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) *
          Real.sqrt (μ_bal.real {rootState n V})) ≤
        12 * kappa ^ 2 * (n : ℝ) ^ 2 / min δ 1 := by
      calc 3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) *
            Real.sqrt (μ_bal.real {rootState n V}))
          ≤ 3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) *
              (1 / (2 * kappa * Real.sqrt (n : ℝ)))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ = 12 * kappa ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) / min δ 1 := by
            field_simp [hmin_pos.ne', hk_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
            ring
        _ ≤ 12 * kappa ^ 2 * (n : ℝ) ^ 2 / min δ 1 := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hsqn : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
              (Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)).trans_eq
                (Real.sqrt_sq hn_pos.le)
            gcongr; nlinarith
    have hT' : (1 / (1 / (64 * kappa ^ 4 * (n : ℝ) ^ 2))) *
        Real.log (3 / (2 * min δ 1 * (1 / (4 * kappa * (n : ℝ))) *
          Real.sqrt (μ_bal.real {rootState n V}))) ≤ (T : ℝ) := by
      rw [one_div_one_div]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le)
        (by positivity)) hT
    have hres := tvDist_stdLazyKernel_pow_cond_le K_bal μ_bal hrev_bal
      {z : MaskedState n V | isLeaf z} hz₀ (by positivity) hleaf_mass
      (by positivity) hP_gap' hδ hT'
    rw [hleaf_cond] at hres
    exact ⟨hres.1, le_trans (le_of_eq (by ring)) hres.2⟩
  exact ⟨⟨hK_bot, hP_bot'⟩, ⟨hP_gap', hP_abs'⟩, ⟨hleaf_mass, hroot_mass⟩,
    hleaf_cond, hmix_gen, hmix_root⟩

end CanonicalBalancedMixing

end Papers.arxiv_2606_28301

end
