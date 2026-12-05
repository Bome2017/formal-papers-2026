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

public import Papers.arxiv_2606_28301.BalancedAOAR
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.MarkovChain.LazyKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Balanced AOAR-VGB Markov Chain

Formalization of geometric balanced AOAR-VGB (`def:bg_aoar_edge_weights`,
`def:bg_aoar_edge_weights main` for `r = 1`), stationarity and exact leaf law
(`thm:bg_aoar_stationarity`), exact directional masses (`prop:bg_aoar_directional_masses`),
reference-target mismatch ratio (`rem:bg_reference_target_mismatch`), penultimate boundary masses
(`rem:bg_leaf_boundary_directional_masses`), and small-`λ` log-moment expansion
(`rem:bg_canonical_anchor`).

## Source correspondence

From `arXiv:2606.28301v1`:
- `appendix/aoar_vgb.tex`: `\label{def:bg_aoar_edge_weights}`,
  `\label{thm:bg_aoar_stationarity}`, `\label{prop:bg_aoar_directional_masses}`,
  `\label{rem:bg_reference_target_mismatch}`, `\label{rem:bg_leaf_boundary_directional_masses}`,
  `\label{rem:bg_canonical_anchor}`.
- `main/main_results.tex`: `\label{def:bg_aoar_edge_weights main}` (single-site `r = 1`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 4. Geometric Balanced AOAR-VGB -/

section GeometricBalancedAOAR

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric leaf-corrected edge weight `f_BG(u, v)` of geometric balanced AOAR-VGB. -/
noncomputable def bgEdgeWeight (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (u v : MaskedState n V) : ℝ≥0 :=
  if aoarAdj piRef u v then
    if depth u < depth v then
      Real.toNNReal (if isLeaf v then s (n - 1) * tiltedMass piRef tau v
        else s (depth u) * pluggedTiltedMass piRef vHat v * vHat u ^ lam)
    else
      Real.toNNReal (if isLeaf u then s (n - 1) * tiltedMass piRef tau u
        else s (depth v) * pluggedTiltedMass piRef vHat u * vHat v ^ lam)
  else 0

theorem bgEdgeWeight_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (u v : MaskedState n V) :
    bgEdgeWeight piRef tau vHat s lam u v =
      if aoarAdj piRef u v then
        if depth u < depth v then
          Real.toNNReal (if isLeaf v then s (n - 1) * tiltedMass piRef tau v
            else s (depth u) * pluggedTiltedMass piRef vHat v * vHat u ^ lam)
        else
          Real.toNNReal (if isLeaf u then s (n - 1) * tiltedMass piRef tau u
            else s (depth v) * pluggedTiltedMass piRef vHat u * vHat v ^ lam)
      else 0 := by rfl

theorem isConductanceNetwork_bgEdgeWeight (piRef tau : LeafSeq n V → ℝ)
    (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ) :
    ProbabilityTheory.IsConductanceNetwork (bgEdgeWeight piRef tau vHat s lam) :=
  aoar_isConductanceNetwork (fun _ _ ↦ rfl)

/-- At `λ = 0`, under terminal anchoring and `s_k = g_{k+1}` (`k < n`), `f_BG` recovers `f_BAL`. -/
theorem bgEdgeWeight_zero_eq_balEdgeWeight (piRef tau : LeafSeq n V → ℝ)
    {vHat : MaskedState n V → ℝ} (hanc : isTerminalAnchored vHat tau)
    {s g : ℕ → ℝ} (hsg : ∀ k, k < n → s k = g (k + 1)) :
    bgEdgeWeight piRef tau vHat s 0 = balEdgeWeight piRef vHat g := by
  ext u v
  by_cases hadj : aoarAdj piRef u v
  · have hpair : ∀ p c, aoarAdj piRef p c → depth p < depth c →
        (if isLeaf c then s (n - 1) * tiltedMass piRef tau c
          else s (depth p) * pluggedTiltedMass piRef vHat c * vHat p ^ (0 : ℝ)) =
        g (depth c) * pluggedTiltedMass piRef vHat c := fun p c hpc hlt ↦ by
      have hdc : depth c = depth p + 1 := (aoarAdj_depth_cases hpc).resolve_right (by omega)
      have hdp : depth p < n := by have := depth_le c; omega
      by_cases hleaf : isLeaf c
      · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
        have hdn : n = depth p + 1 := by simpa [depth_embedLeaf] using hdc
        simp only [hleaf, ↓reduceIte]
        rw [show n - 1 = depth p by omega, hsg (depth p) hdp, ← hdc,
          tiltedMass_embedLeaf, pluggedTiltedMass_embedLeaf piRef hanc y]
      · simp only [hleaf, ↓reduceIte]
        rw [Real.rpow_zero, mul_one, hsg (depth p) hdp, hdc]
    rw [bgEdgeWeight_def, balEdgeWeight_def]
    simp only [hadj, ↓reduceIte]
    by_cases hlt : depth u < depth v
    · simp only [hlt, ↓reduceIte]
      rw [hpair u v hadj hlt]
    · have hlt' : depth v < depth u := by
        rcases aoarAdj_depth_cases hadj with h | h <;> omega
      simp only [hlt, ↓reduceIte]
      rw [hpair v u (aoarAdj_symm.mp hadj) hlt']
  · simp [bgEdgeWeight_def, balEdgeWeight_def, hadj]

/-- Single-site (`r = 1`) specialization of `def:bg_aoar_edge_weights main`
(`main/main_results.tex`):
`s_{k, 1} = C(n - 1, k)^{-1}` satisfies `s_{k, 1} (n - k) = k s_{k-1, 1}` for `1 ≤ k ≤ n - 1`. -/
theorem bg_sCoeff_single_anchor {m k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ m) :
    sCoeff m k 1 * ((m - k : ℕ) : ℝ) = (k : ℝ) * sCoeff m (k - 1) 1 := by
  have h := choose_mul_sCoeff_eq (n := m) (k := k) (r := 1) hk1 hkn
  simpa [Nat.choose_one_right, mul_comm] using h

/-- Local transition weights `w_BG(z → u)` of geometric balanced AOAR-VGB. -/
noncomputable def bgLocalWeight (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z u : MaskedState n V) : ℝ :=
  if z ∈ reachableStates piRef then
    if u ∈ aoarChildren piRef z then
      if isLeaf u then s (n - 1) * (refMass piRef u / refMass piRef z) * idealValue piRef tau u
      else s (depth z) * vHat z ^ lam * (refMass piRef u / refMass piRef z) * vHat u
    else if u ∈ aoarParents z then
      if isLeaf z then s (n - 1) * idealValue piRef tau z
      else s (depth z - 1) * vHat z * vHat u ^ lam
    else 0
  else 0

theorem bgLocalWeight_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z u : MaskedState n V) :
    bgLocalWeight piRef tau vHat s lam z u =
      if z ∈ reachableStates piRef then
        if u ∈ aoarChildren piRef z then
          if isLeaf u then s (n - 1) * (refMass piRef u / refMass piRef z) * idealValue piRef tau u
          else s (depth z) * vHat z ^ lam * (refMass piRef u / refMass piRef z) * vHat u
        else if u ∈ aoarParents z then
          if isLeaf z then s (n - 1) * idealValue piRef tau z
          else s (depth z - 1) * vHat z * vHat u ^ lam
        else 0
      else 0 := by rfl

theorem bgLocalWeight_revealSite_leaf {piRef tau : LeafSeq n V → ℝ}
    (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) {j : Fin n} (hj : j ∉ revealedSet z)
    (a : V) {y : LeafSeq n V} (hleaf : revealSite z j a = embedLeaf y)
    (hy : embedLeaf y ∈ reachableStates piRef) :
    bgLocalWeight piRef tau vHat s lam z (embedLeaf y) =
      s (n - 1) * condRefSingle piRef z j a * tau y := by
  have hmem : embedLeaf y ∈ aoarChildren piRef z :=
    mem_aoarChildren_iff.mpr ⟨hz, hy, j, hj, a, hleaf.symm⟩
  have hpi_y : 0 < piRef y := by simpa [refMass_embedLeaf] using mem_reachableStates_iff.mp hy
  rw [bgLocalWeight_def]
  simp only [hz, hmem, isLeaf_embedLeaf, ↓reduceIte, idealValue_embedLeaf_of_pos hpi_y]
  rw [condRefSingle_eq_div hz, hleaf]

theorem bgLocalWeight_remaskSite_leaf {piRef tau : LeafSeq n V → ℝ}
    (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ)
    {y : LeafSeq n V} (hy : embedLeaf y ∈ reachableStates piRef) (i : Fin n) :
    bgLocalWeight piRef tau vHat s lam (embedLeaf y) (remaskSite (embedLeaf y) i) =
      s (n - 1) * tau y := by
  have hp : remaskSite (embedLeaf y) i ∈ aoarParents (embedLeaf y) :=
    mem_aoarParents_iff.mpr ⟨i, by simp, rfl⟩
  have hnotc : remaskSite (embedLeaf y) i ∉ aoarChildren piRef (embedLeaf y) := by
    rw [aoarChildren_embedLeaf]; exact Finset.notMem_empty _
  have hpi_y : 0 < piRef y := by simpa [refMass_embedLeaf] using mem_reachableStates_iff.mp hy
  simp only [bgLocalWeight_def, hy, hnotc, hp, isLeaf_embedLeaf, ↓reduceIte,
    idealValue_embedLeaf_of_pos hpi_y]

private lemma refMass_mul_bgLocalWeight {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 ≤ s k) (lam : ℝ) (z u : MaskedState n V) :
    refMass piRef z * bgLocalWeight piRef tau vHat s lam z u =
      (bgEdgeWeight piRef tau vHat s lam z u : ℝ) := by
  by_cases hz : z ∈ reachableStates piRef
  · have hzpos := mem_reachableStates_iff.mp hz
    by_cases huc : u ∈ aoarChildren piRef z
    · have hadj := (mem_aoarNeighbors_iff hpi).mp
        (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_left _ huc)
      have hur := (mem_aoarChildren_iff.mp huc).2.1
      have hupos := mem_reachableStates_iff.mp hur
      have hdc := depth_mem_aoarChildren huc
      have hlt : depth z < depth u := by omega
      have hdz : depth z < n := by have := depth_le u; omega
      simp only [bgLocalWeight_def, hz, huc, ↓reduceIte, bgEdgeWeight_def, hadj, hlt]
      by_cases hleaf : isLeaf u
      · have hn_pos : 0 < n := by omega
        have hnn := mul_nonneg (hs (n - 1) (by omega)) (tiltedMass_nonneg hpi htau u)
        simp only [hleaf, ↓reduceIte]
        rw [Real.coe_toNNReal _ hnn, idealValue_eq_div hupos.ne']
        field_simp [hzpos.ne', hupos.ne']
      · have hnn := mul_nonneg (mul_nonneg (hs (depth z) hdz)
          (pluggedTiltedMass_nonneg hpi (hv u hur))) (Real.rpow_nonneg (hv z hz) lam)
        simp only [hleaf, ↓reduceIte]
        rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_def]
        field_simp [hzpos.ne']
    · by_cases hup : u ∈ aoarParents z
      · have hadj := (mem_aoarNeighbors_iff hpi).mp
          (by rw [aoarNeighbors_eq_union hz]; exact Finset.mem_union_right _ hup)
        have hdu := depth_mem_aoarParents hup
        have hlt : ¬ depth z < depth u := by omega
        have hur : u ∈ reachableStates piRef := by
          rcases mem_aoarParents_iff.mp hup with ⟨i, _, rfl⟩
          exact remaskSite_mem_reachableStates hpi hz i
        have hdu_n : depth u < n := by have := depth_le z; omega
        simp only [bgLocalWeight_def, hz, huc, hup, ↓reduceIte, bgEdgeWeight_def, hadj, hlt]
        by_cases hleaf : isLeaf z
        · have hn_pos : 0 < n := by rw [← depth_eq_iff_isLeaf.mpr hleaf]; omega
          have hnn := mul_nonneg (hs (n - 1) (by omega)) (tiltedMass_nonneg hpi htau z)
          simp only [hleaf, ↓reduceIte]
          rw [Real.coe_toNNReal _ hnn, idealValue_eq_div hzpos.ne']
          field_simp [hzpos.ne']
        · have hnn := mul_nonneg (mul_nonneg (hs (depth u) hdu_n)
            (pluggedTiltedMass_nonneg hpi (hv z hz))) (Real.rpow_nonneg (hv u hur) lam)
          simp only [hleaf, ↓reduceIte]
          rw [Real.coe_toNNReal _ hnn, pluggedTiltedMass_def, show depth z - 1 = depth u by omega]
          ring
      · have hnadj : ¬ aoarAdj piRef z u := fun h ↦ by
          have := (mem_aoarNeighbors_iff hpi).mpr h
          rw [aoarNeighbors_eq_union hz, Finset.mem_union] at this; tauto
        simp [bgLocalWeight_def, hz, huc, hup, bgEdgeWeight_def, hnadj]
  · simp [bgLocalWeight_def, hz, bgEdgeWeight_def,
      show ¬ aoarAdj piRef z u from fun h ↦ hz ((aoarAdj_def _ _ _).mp h).1]

/-- Total local forward weight `F_λ(z)` of geometric balanced AOAR-VGB. -/
noncomputable def bgFwdWeight (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarChildren piRef z, bgLocalWeight piRef tau vHat s lam z u

theorem bgFwdWeight_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgFwdWeight piRef tau vHat s lam z =
      ∑ u ∈ aoarChildren piRef z, bgLocalWeight piRef tau vHat s lam z u := by rfl

/-- Total local backward weight `B_λ(z)` of geometric balanced AOAR-VGB. -/
noncomputable def bgBwdWeight (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarParents z, bgLocalWeight piRef tau vHat s lam z u

theorem bgBwdWeight_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgBwdWeight piRef tau vHat s lam z =
      ∑ u ∈ aoarParents z, bgLocalWeight piRef tau vHat s lam z u := by rfl

/-- Total local normalizing weight `W_BG(z)` of geometric balanced AOAR-VGB. -/
noncomputable def bgTotalWeight (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) : ℝ :=
  ∑ u ∈ aoarNeighbors piRef z, bgLocalWeight piRef tau vHat s lam z u

theorem bgTotalWeight_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgTotalWeight piRef tau vHat s lam z =
      ∑ u ∈ aoarNeighbors piRef z, bgLocalWeight piRef tau vHat s lam z u := by rfl

theorem bgTotalWeight_eq_add (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgTotalWeight piRef tau vHat s lam z =
      bgFwdWeight piRef tau vHat s lam z + bgBwdWeight piRef tau vHat s lam z := by
  by_cases hz : z ∈ reachableStates piRef
  · rw [bgTotalWeight_def, aoarNeighbors_eq_union hz, Finset.sum_union
      (aoarChildren_disjoint_aoarParents piRef z), bgFwdWeight_def, bgBwdWeight_def]
  · have hch : aoarChildren piRef z = ∅ := by ext u; simp [mem_aoarChildren_iff, hz]
    simp [bgTotalWeight_def, aoarNeighbors_of_notMem hz, bgFwdWeight_def, hch, bgBwdWeight_def,
      bgLocalWeight_def, hz]

/-- Non-self geometric balanced AOAR-VGB move kernel `K_BG`. -/
noncomputable def bgMoveKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
    if bgTotalWeight piRef tau vHat s lam z = 0 then Measure.dirac z
    else ∑ u ∈ aoarNeighbors piRef z,
      ENNReal.ofReal
        (bgLocalWeight piRef tau vHat s lam z u / bgTotalWeight piRef tau vHat s lam z) •
        Measure.dirac u

theorem bgMoveKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ) :
    bgMoveKernel piRef tau vHat s lam = ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
      if bgTotalWeight piRef tau vHat s lam z = 0 then Measure.dirac z
      else ∑ u ∈ aoarNeighbors piRef z,
        ENNReal.ofReal
          (bgLocalWeight piRef tau vHat s lam z u / bgTotalWeight piRef tau vHat s lam z) •
          Measure.dirac u := by rfl

/-- `γ`-held geometric balanced AOAR-VGB Markov kernel `P_BG^{(γ)}`. -/
noncomputable def bgLazyKernel
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam γ : ℝ) :
    ProbabilityTheory.Kernel (MaskedState n V) (MaskedState n V) :=
  (bgMoveKernel piRef tau vHat s lam).lazyKernel (γ / (1 + γ))

theorem bgLazyKernel_def
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam γ : ℝ) :
    bgLazyKernel piRef tau vHat s lam γ =
      (bgMoveKernel piRef tau vHat s lam).lazyKernel (γ / (1 + γ)) := by rfl

/-- Weighted vertex degree `D_BG(z)` in the geometric balanced AOAR-VGB network. -/
noncomputable def bgWeightedDegree (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) : ℝ :=
  ProbabilityTheory.vertexConductance (bgEdgeWeight piRef tau vHat s lam) z

theorem bgWeightedDegree_def (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    (s : ℕ → ℝ) (lam : ℝ) (z : MaskedState n V) :
    bgWeightedDegree piRef tau vHat s lam z =
      ProbabilityTheory.vertexConductance (bgEdgeWeight piRef tau vHat s lam) z := by rfl

/-- Normalized stationary distribution `μ_BG` of geometric balanced AOAR-VGB. -/
noncomputable def bgStationary [MeasurableSpace (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ) :
    Measure (MaskedState n V) :=
  (ENNReal.ofReal (ProbabilityTheory.totalConductance (bgEdgeWeight piRef tau vHat s lam)))⁻¹ •
    ProbabilityTheory.conductanceMeasure (bgEdgeWeight piRef tau vHat s lam)

theorem bgStationary_def [MeasurableSpace (MaskedState n V)]
    (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (s : ℕ → ℝ) (lam : ℝ) :
    bgStationary piRef tau vHat s lam =
      (ENNReal.ofReal (ProbabilityTheory.totalConductance (bgEdgeWeight piRef tau vHat s lam)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (bgEdgeWeight piRef tau vHat s lam) := by rfl

/-- **Theorem (`thm:bg_aoar_stationarity`)**: geometric balanced AOAR-VGB coincides with the
conductance random walk for `bgEdgeWeight`, is reversible and stationary with respect to
`bgStationary`, and has exact leaf-conditioned stationary law `tiltedTarget`. -/
theorem bg_aoar_stationarity
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hn : 0 < n) (hZ : 0 < normConst piRef tau) {s : ℕ → ℝ} (hs : ∀ k, k < n → 0 < s k)
    (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ProbabilityTheory.IsConductanceNetwork (bgEdgeWeight piRef tau vHat s lam) ∧
      bgMoveKernel piRef tau vHat s lam =
        ProbabilityTheory.conductanceKernel (bgEdgeWeight piRef tau vHat s lam) ∧
      bgLazyKernel piRef tau vHat s lam γ =
        (ProbabilityTheory.conductanceKernel (bgEdgeWeight piRef tau vHat s lam)).lazyKernel
          (γ / (1 + γ)) ∧
      IsProbabilityMeasure (bgStationary piRef tau vHat s lam) ∧
      (bgLazyKernel piRef tau vHat s lam γ).IsReversible (bgStationary piRef tau vHat s lam) ∧
      (bgLazyKernel piRef tau vHat s lam γ).Invariant (bgStationary piRef tau vHat s lam) ∧
      ∀ y : LeafSeq n V,
        (bgStationary piRef tau vHat s lam).real {embedLeaf y} /
            (∑ y' : LeafSeq n V, (bgStationary piRef tau vHat s lam).real {embedLeaf y'}) =
          tiltedTarget piRef tau y := by
  have hs_nn : ∀ k, k < n → 0 ≤ s k := fun k hk ↦ (hs k hk).le
  have hmove : bgMoveKernel piRef tau vHat s lam =
      ProbabilityTheory.conductanceKernel (bgEdgeWeight piRef tau vHat s lam) := by
    rw [bgMoveKernel_def]
    exact aoar_moveKernel_eq_conductanceKernel hpi
      (fun z u hnadj ↦ by rw [bgEdgeWeight_def]; simp [hnadj])
      (fun z _ u _ ↦ (refMass_mul_bgLocalWeight hpi htau hv hs_nn lam z u).symm)
      (fun z hz ↦ mem_reachableStates_iff.mp hz)
      (fun z hnot ↦ by simp [aoarNeighbors_of_notMem hnot])
  have hlazy : bgLazyKernel piRef tau vHat s lam γ =
      (ProbabilityTheory.conductanceKernel (bgEdgeWeight piRef tau vHat s lam)).lazyKernel
        (γ / (1 + γ)) := by rw [bgLazyKernel_def, hmove]
  have hsn1 : 0 < s (n - 1) := hs (n - 1) (by omega)
  have hleaf_deg : ∀ y : LeafSeq n V,
      bgWeightedDegree piRef tau vHat s lam (embedLeaf y) =
        (n : ℝ) * s (n - 1) * (piRef y * tau y) := fun y ↦ by
    rw [bgWeightedDegree_def, mul_assoc]
    exact aoar_weightedDegree_embedLeaf hpi tau (bgEdgeWeight piRef tau vHat s lam) (s (n - 1))
      (fun z u hnadj ↦ by rw [bgEdgeWeight_def]; simp [hnadj])
      (fun y' hy' p hp ↦ by
        have hadj := (mem_aoarNeighbors_iff hpi).mp
          (by rw [aoarNeighbors_eq_union hy', aoarChildren_embedLeaf, Finset.empty_union]; exact hp)
        have hdp : ¬ depth (embedLeaf y') < depth p := by
          have := depth_mem_aoarParents hp; omega
        have hnn : 0 ≤ s (n - 1) * (piRef y' * tau y') :=
          mul_nonneg hsn1.le (mul_nonneg (hpi y') (htau y'))
        rw [bgEdgeWeight_def]
        simp only [hadj, hdp, isLeaf_embedLeaf, ↓reduceIte, tiltedMass_embedLeaf,
          Real.coe_toNNReal _ hnn])
      (fun y' h0 ↦ by simp [h0]) y
  have htot := aoar_totalConductance_pos_of_leaf hn hZ hsn1 fun y ↦ by
    rw [← bgWeightedDegree_def, hleaf_deg y]
  have hc := isConductanceNetwork_bgEdgeWeight piRef tau vHat s lam
  refine ⟨hc, hmove, hlazy, ?_, ?_, ?_, fun y ↦ ?_⟩
  · rw [bgStationary_def]
    exact ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  · rw [bgStationary_def]; exact aoar_reversible_lazyKernel hc hmove γ rfl
  · rw [bgStationary_def]; exact aoar_invariant_lazyKernel hc hmove hγ rfl
  · exact aoar_leaf_cond_eq_tiltedTarget hZ htot
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hsn1.ne')
      (fun y' ↦ by rw [← bgWeightedDegree_def, hleaf_deg y']) y

/-- Parent-value ratio `r_i*(z) = V*(x, z^{-i}) / V*(x, z)`. -/
noncomputable def parentValueRatio (piRef tau : LeafSeq n V → ℝ)
    (z : MaskedState n V) (i : Fin n) : ℝ :=
  idealValue piRef tau (remaskSite z i) / idealValue piRef tau z

theorem parentValueRatio_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) (i : Fin n) :
    parentValueRatio piRef tau z i =
      idealValue piRef tau (remaskSite z i) / idealValue piRef tau z := by rfl

/-- **Proposition (`prop:bg_aoar_directional_masses`)**: under `V̂ = V*` at an interior state
`z` with `1 ≤ depth z ≤ n - 2` and `V*(x, z) > 0`, exact forward/backward masses and conditional
move probabilities are governed by `s_k (n - k)` and `s_{k-1} ∑_{i ∈ R(z)} r_i*(z)^λ`. -/
theorem bg_aoar_directional_masses
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (s : ℕ → ℝ) (lam : ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hk1 : 1 ≤ depth z) (hkn : depth z ≤ n - 2) (hVz : 0 < idealValue piRef tau z)
    (hsk : 0 < s (depth z)) (hsk1 : 0 < s (depth z - 1)) :
    let Vstar := idealValue piRef tau
    let Rsum := ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam
    bgFwdWeight piRef tau Vstar s lam z =
        s (depth z) * ((n - depth z : ℕ) : ℝ) * Vstar z ^ (1 + lam) ∧
      bgBwdWeight piRef tau Vstar s lam z =
        s (depth z - 1) * Vstar z ^ (1 + lam) * Rsum ∧
      (∑ u ∈ aoarChildren piRef z, (bgMoveKernel piRef tau Vstar s lam z).real {u}) =
        s (depth z) * ((n - depth z : ℕ) : ℝ) /
          (s (depth z) * ((n - depth z : ℕ) : ℝ) + s (depth z - 1) * Rsum) ∧
      (∑ u ∈ aoarParents z, (bgMoveKernel piRef tau Vstar s lam z).real {u}) =
        s (depth z - 1) * Rsum /
          (s (depth z) * ((n - depth z : ℕ) : ℝ) + s (depth z - 1) * Rsum) := by
  intro Vstar Rsum
  have hnotleaf_z : ¬ isLeaf z := not_isLeaf_iff_depth_lt.mpr (by omega)
  have hVz_pow : Vstar z * Vstar z ^ lam = Vstar z ^ (1 + lam) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Vstar z)]
    exact (Real.rpow_add hVz 1 lam).symm
  have hfwd : bgFwdWeight piRef tau Vstar s lam z =
      s (depth z) * ((n - depth z : ℕ) : ℝ) * Vstar z ^ (1 + lam) := by
    rw [bgFwdWeight_def]
    have hterm : ∀ c ∈ aoarChildren piRef z,
        bgLocalWeight piRef tau Vstar s lam z c =
          (s (depth z) * Vstar z ^ lam) * ((refMass piRef c / refMass piRef z) * Vstar c) :=
      fun c hc ↦ by
        have hnlc : ¬ isLeaf c := not_isLeaf_iff_depth_lt.mpr
          (by rw [depth_mem_aoarChildren hc]; omega)
        simp only [bgLocalWeight_def, hz, hc, hnlc, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, aoar_sum_children_idealValue hpi htau hz]
    calc (s (depth z) * Vstar z ^ lam) * (((n - depth z : ℕ) : ℝ) * Vstar z)
        = s (depth z) * ((n - depth z : ℕ) : ℝ) * (Vstar z * Vstar z ^ lam) := by ring
      _ = s (depth z) * ((n - depth z : ℕ) : ℝ) * Vstar z ^ (1 + lam) := by rw [hVz_pow]
  have hbwd : bgBwdWeight piRef tau Vstar s lam z =
      s (depth z - 1) * Vstar z ^ (1 + lam) * Rsum := by
    rw [bgBwdWeight_def, sum_aoarParents]
    have hterm : ∀ i ∈ revealedSet z,
        bgLocalWeight piRef tau Vstar s lam z (remaskSite z i) =
          s (depth z - 1) * Vstar z ^ (1 + lam) * parentValueRatio piRef tau z i ^ lam :=
      fun i hi ↦ by
        have hp : remaskSite z i ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
        have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hp
        simp only [bgLocalWeight_def, hz, hnotc, hp, hnotleaf_z, ↓reduceIte, parentValueRatio_def]
        rw [Real.div_rpow (idealValue_nonneg hpi htau _) hVz.le lam]
        have hpow_ne : Vstar z ^ lam ≠ 0 := (Real.rpow_pos_of_pos hVz lam).ne'
        rw [← hVz_pow]; dsimp only [Vstar] at hpow_ne ⊢; field_simp [hpow_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hR_nn : 0 ≤ Rsum := Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (div_nonneg (idealValue_nonneg hpi htau _) hVz.le) lam
  have hden_pos : 0 < s (depth z) * ((n - depth z : ℕ) : ℝ) + s (depth z - 1) * Rsum :=
    add_pos_of_pos_of_nonneg (mul_pos hsk (Nat.cast_pos.mpr (by omega))) (mul_nonneg hsk1.le hR_nn)
  have hVpow_pos : 0 < Vstar z ^ (1 + lam) := Real.rpow_pos_of_pos hVz (1 + lam)
  have hW_pos : 0 < (∑ c ∈ aoarChildren piRef z, bgLocalWeight piRef tau Vstar s lam z c) +
      ∑ p ∈ aoarParents z, bgLocalWeight piRef tau Vstar s lam z p := by
    rw [← bgFwdWeight_def, ← bgBwdWeight_def, hfwd, hbwd]
    nlinarith
  have hw_nn : ∀ u ∈ aoarNeighbors piRef z,
      0 ≤ bgLocalWeight piRef tau Vstar s lam z u := fun u hu ↦ by
    rw [aoarNeighbors_eq_union hz, Finset.mem_union] at hu
    rcases hu with hc | hp
    · have hnlc : ¬ isLeaf u := not_isLeaf_iff_depth_lt.mpr
        (by rw [depth_mem_aoarChildren hc]; omega)
      simp only [bgLocalWeight_def, hz, hc, hnlc, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (mul_nonneg hsk.le (Real.rpow_nonneg hVz.le lam))
        (div_nonneg (refMass_nonneg hpi _) (refMass_nonneg hpi _))) (idealValue_nonneg hpi htau _)
    · have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hp
      simp only [bgLocalWeight_def, hz, hnotc, hp, hnotleaf_z, ↓reduceIte]
      exact mul_nonneg (mul_nonneg hsk1.le hVz.le)
        (Real.rpow_nonneg (idealValue_nonneg hpi htau _) lam)
  obtain ⟨hpf0, hpb0⟩ := aoar_dir_probs_of_moveKernel hz hw_nn hW_pos
  refine ⟨hfwd, hbwd, ?_, ?_⟩
  · rw [bgMoveKernel_def]; simp_rw [bgTotalWeight_def]
    rw [hpf0, ← bgFwdWeight_def, ← bgBwdWeight_def, hfwd, hbwd]
    field_simp [hVpow_pos.ne', hden_pos.ne']
  · rw [bgMoveKernel_def]; simp_rw [bgTotalWeight_def]
    rw [hpb0, ← bgFwdWeight_def, ← bgBwdWeight_def, hfwd, hbwd]
    field_simp [hVpow_pos.ne', hden_pos.ne']

/-- **Remark (`rem:bg_reference_target_mismatch`)**: for `z ∈ posSupport piRef tau` and
`i ∈ revealedSet z`, `r_i*(z)` equals the reference-to-target single-site conditional ratio
`π_ref(Y_i = z_i | x, z^{-i}) / π*(Y_i = z_i | x, z^{-i})`. -/
theorem bg_reference_target_mismatch {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) {i : Fin n} (hi : i ∈ revealedSet z) :
    ∃ a : V, z i = some a ∧
      condTargetSingle piRef tau (remaskSite z i) i a =
        condRefSingle piRef (remaskSite z i) i a *
          (idealValue piRef tau z / idealValue piRef tau (remaskSite z i)) ∧
      parentValueRatio piRef tau z i =
        condRefSingle piRef (remaskSite z i) i a /
          condTargetSingle piRef tau (remaskSite z i) i a := by
  obtain ⟨a, hza, hrev⟩ := revealSite_remaskSite_of_mem hi
  have hp : remaskSite z i ∈ posSupport piRef tau := remaskSite_mem_posSupport hpi htau hz i
  have hpr : remaskSite z i ∈ reachableStates piRef := (mem_posSupport_iff.mp hp).1
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  obtain ⟨hct1, hct2⟩ := aoar_exact_target_conditional hpi htau hp (j := i) (by simp) a
  rw [hrev] at hct1 hct2
  have hct_eq := hct1.trans hct2
  have href_pos : 0 < condRefSingle piRef (remaskSite z i) i a := by
    rw [condRefSingle_eq_div hpr, hrev]
    exact div_pos (mem_reachableStates_iff.mp hzr) (mem_reachableStates_iff.mp hpr)
  have hVz_pos : 0 < idealValue piRef tau z :=
    (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hzr)).mpr
      (mem_posSupport_iff.mp hz).2
  have hVp_pos : 0 < idealValue piRef tau (remaskSite z i) :=
    (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hpr)).mpr
      (mem_posSupport_iff.mp hp).2
  refine ⟨a, hza, hct_eq, ?_⟩
  rw [parentValueRatio_def, hct_eq]
  field_simp [href_pos.ne', hVz_pos.ne', hVp_pos.ne']

/-- **Remark (`rem:bg_leaf_boundary_directional_masses`)**: at a penultimate reachable state
`z` (`depth z = n - 1`, `n > 0`) under `V̂ = V*`, leaf correction gives
`F_λ*(z) = s_{n-1} V*(x, z)` and `B_λ*(z) = s_{n-2} V*(x, z) ∑_{i ∈ R(z)} V*(x, z^{-i})^λ`. -/
theorem bg_leaf_boundary_directional_masses
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hn : 0 < n) (s : ℕ → ℝ) (lam : ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hdepth : depth z = n - 1) :
    bgFwdWeight piRef tau (idealValue piRef tau) s lam z = s (n - 1) * idealValue piRef tau z ∧
      bgBwdWeight piRef tau (idealValue piRef tau) s lam z =
        s (n - 2) * idealValue piRef tau z *
          ∑ i ∈ revealedSet z, idealValue piRef tau (remaskSite z i) ^ lam := by
  have hnlz : ¬ isLeaf z := not_isLeaf_iff_depth_lt.mpr (by omega)
  constructor
  · rw [bgFwdWeight_def]
    have hterm : ∀ c ∈ aoarChildren piRef z,
        bgLocalWeight piRef tau (idealValue piRef tau) s lam z c =
          s (n - 1) * ((refMass piRef c / refMass piRef z) * idealValue piRef tau c) :=
      fun c hc ↦ by
        have hlc : isLeaf c := depth_eq_iff_isLeaf.mp (by rw [depth_mem_aoarChildren hc]; omega)
        simp only [bgLocalWeight_def, hz, hc, hlc, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, aoar_sum_children_idealValue hpi htau hz,
      hdepth, show n - (n - 1) = 1 by omega, Nat.cast_one, one_mul]
  · rw [bgBwdWeight_def, sum_aoarParents]
    have hterm : ∀ i ∈ revealedSet z,
        bgLocalWeight piRef tau (idealValue piRef tau) s lam z (remaskSite z i) =
          s (n - 2) * idealValue piRef tau z * idealValue piRef tau (remaskSite z i) ^ lam :=
      fun i hi ↦ by
        have hp : remaskSite z i ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
        have hnotc := Finset.disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hp
        simp only [bgLocalWeight_def, hz, hnotc, hp, hnlz, ↓reduceIte, hdepth,
          show n - 1 - 1 = n - 2 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- First empirical log-moment `mbar₁(z) = (1 / k(z)) ∑_{i ∈ R(z)} log r_i*(z)`. -/
noncomputable def bgEmpLogMoment1 (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  (∑ i ∈ revealedSet z, Real.log (parentValueRatio piRef tau z i)) / (depth z : ℝ)

theorem bgEmpLogMoment1_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) :
    bgEmpLogMoment1 piRef tau z =
      (∑ i ∈ revealedSet z, Real.log (parentValueRatio piRef tau z i)) / (depth z : ℝ) := by rfl

/-- Second empirical log-moment `mbar₂(z) = (1 / k(z)) ∑_{i ∈ R(z)} (log r_i*(z))^2`. -/
noncomputable def bgEmpLogMoment2 (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  (∑ i ∈ revealedSet z, Real.log (parentValueRatio piRef tau z i) ^ 2) / (depth z : ℝ)

theorem bgEmpLogMoment2_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) :
    bgEmpLogMoment2 piRef tau z =
      (∑ i ∈ revealedSet z, Real.log (parentValueRatio piRef tau z i) ^ 2) / (depth z : ℝ) := by rfl

/-- **Remark (`rem:bg_canonical_anchor`)**: under the depth-neutral anchor
`s_k (n - k) = k s_{k-1}` at an interior state `z` (`1 ≤ depth z ≤ n - 2`, `V*(x, z) > 0`),
geometric gating deviates from `1/2` at leading order `± (λ / 4) mbar₁(z)` with explicit
second-order Taylor error bound and `O(λ^2 (mbar₂(z) + mbar₁(z)^2))` asymptotic as `λ → 0`. -/
theorem bg_canonical_anchor_small_lam
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (s : ℕ → ℝ) {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hk1 : 1 ≤ depth z) (hkn : depth z ≤ n - 2) (hVz : 0 < idealValue piRef tau z)
    (hanchor : s (depth z) * ((n - depth z : ℕ) : ℝ) = (depth z : ℝ) * s (depth z - 1))
    (hs1 : 0 < s (depth z - 1)) :
    let Vstar := idealValue piRef tau
    let pbwd := fun lam ↦ ∑ u ∈ aoarParents z, (bgMoveKernel piRef tau Vstar s lam z).real {u}
    let pfwd := fun lam ↦ ∑ u ∈ aoarChildren piRef z,
      (bgMoveKernel piRef tau Vstar s lam z).real {u}
    let m₁ := bgEmpLogMoment1 piRef tau z
    let m₂ := bgEmpLogMoment2 piRef tau z
    (∀ lam : ℝ,
      pbwd lam = (∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam) /
        ((depth z : ℝ) + ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam) ∧
      pfwd lam = (depth z : ℝ) /
        ((depth z : ℝ) + ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam)) ∧
    (∀ lam : ℝ, (∀ i ∈ revealedSet z, |lam * Real.log (parentValueRatio piRef tau z i)| ≤ 1) →
      |pbwd lam - (1 / 2 + (lam / 4) * m₁)| ≤ lam ^ 2 * (m₂ + m₁ ^ 2) ∧
      |pfwd lam - (1 / 2 - (lam / 4) * m₁)| ≤ lam ^ 2 * (m₂ + m₁ ^ 2)) ∧
    Asymptotics.IsBigO (nhds (0 : ℝ)) (fun lam ↦ pbwd lam - (1 / 2 + (lam / 4) * m₁))
      (fun lam ↦ lam ^ 2 * (m₂ + m₁ ^ 2)) ∧
    Asymptotics.IsBigO (nhds (0 : ℝ)) (fun lam ↦ pfwd lam - (1 / 2 - (lam / 4) * m₁))
      (fun lam ↦ lam ^ 2 * (m₂ + m₁ ^ 2)) := by
  intro Vstar pbwd pfwd m₁ m₂
  have hz_pos : z ∈ posSupport piRef tau := mem_posSupport_iff.mpr
    ⟨hz, (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hz)).mp hVz⟩
  have hr_pos : ∀ i ∈ revealedSet z, 0 < parentValueRatio piRef tau z i := fun i _ ↦ by
    have hp := remaskSite_mem_posSupport hpi htau hz_pos i
    have hpr := (mem_posSupport_iff.mp hp).1
    have hVp : 0 < idealValue piRef tau (remaskSite z i) :=
      (idealValue_pos_iff_tiltedMass_pos hpi htau (mem_reachableStates_iff.mp hpr)).mpr
        (mem_posSupport_iff.mp hp).2
    exact div_pos hVp hVz
  have hsk : 0 < s (depth z) := by
    have h1 : 0 < (depth z : ℝ) * s (depth z - 1) := mul_pos (Nat.cast_pos.mpr hk1) hs1
    rw [← hanchor] at h1
    exact pos_of_mul_pos_left h1 (Nat.cast_nonneg _)
  have hform : ∀ lam : ℝ,
      pbwd lam = (∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam) /
        ((depth z : ℝ) + ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam) ∧
      pfwd lam = (depth z : ℝ) /
        ((depth z : ℝ) + ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam) := fun lam ↦ by
    obtain ⟨_, _, hpf, hpb⟩ := bg_aoar_directional_masses hpi htau s lam hz hk1 hkn hVz hsk hs1
    rw [hanchor] at hpf hpb
    have hden_pos : 0 < (depth z : ℝ) +
        ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hk1)
        (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hr_pos i hi).le lam)
    refine ⟨?_, ?_⟩
    · change ∑ u ∈ aoarParents z, (bgMoveKernel piRef tau Vstar s lam z).real {u} = _
      rw [hpb]; field_simp [hs1.ne', hden_pos.ne']
    · change ∑ u ∈ aoarChildren piRef z, (bgMoveKernel piRef tau Vstar s lam z).real {u} = _
      rw [hpf]; field_simp [hs1.ne', hden_pos.ne']
  have hquant : ∀ lam : ℝ,
      (∀ i ∈ revealedSet z, |lam * Real.log (parentValueRatio piRef tau z i)| ≤ 1) →
      |pbwd lam - (1 / 2 + (lam / 4) * m₁)| ≤ lam ^ 2 * (m₂ + m₁ ^ 2) ∧
      |pfwd lam - (1 / 2 - (lam / 4) * m₁)| ≤ lam ^ 2 * (m₂ + m₁ ^ 2) := fun lam hbd ↦ by
    let k : ℝ := (depth z : ℝ)
    let x : Fin n → ℝ := fun i ↦ Real.log (parentValueRatio piRef tau z i)
    let S : ℝ := ∑ i ∈ revealedSet z, parentValueRatio piRef tau z i ^ lam
    have hk_pos : 0 < k := Nat.cast_pos.mpr hk1
    have hk_ne : k ≠ 0 := hk_pos.ne'
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hr_pos i hi) lam)
        (Finset.card_pos.mp (by rw [← depth_def]; omega))
    have hcard_R : ∑ _i ∈ revealedSet z, (1 : ℝ) = k := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← depth_def]
    have hsum_x : ∑ i ∈ revealedSet z, x i = k * m₁ := by
      dsimp only [m₁]; rw [bgEmpLogMoment1_def, mul_div_cancel₀ _ hk_ne]
    have hsum_x2 : ∑ i ∈ revealedSet z, x i ^ 2 = k * m₂ := by
      dsimp only [m₂]; rw [bgEmpLogMoment2_def, mul_div_cancel₀ _ hk_ne]
    let E : ℝ := S - (k + lam * k * m₁)
    have hE_eq : E = ∑ i ∈ revealedSet z, (Real.exp (lam * x i) - (1 + lam * x i)) := by
      have hS_exp : S = ∑ i ∈ revealedSet z, Real.exp (lam * x i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Real.rpow_def_of_pos (hr_pos i hi) lam, mul_comm]
      have hlin : k + lam * k * m₁ = ∑ i ∈ revealedSet z, (1 + lam * x i) := by
        rw [Finset.sum_add_distrib, hcard_R, ← Finset.mul_sum, hsum_x]; ring
      rw [show E = S - (k + lam * k * m₁) from rfl, hS_exp, hlin, ← Finset.sum_sub_distrib]
    have hE_bd : |E| ≤ (3 / 4) * lam ^ 2 * (k * m₂) := by
      have hterm : ∀ i ∈ revealedSet z,
          |Real.exp (lam * x i) - (1 + lam * x i)| ≤ (3 / 4) * lam ^ 2 * x i ^ 2 := fun i hi ↦ by
        have h := Real.exp_bound (hbd i hi) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, Nat.factorial_two] at h
        rw [sq_abs, mul_pow] at h
        nlinarith
      calc |E| ≤ ∑ i ∈ revealedSet z, |Real.exp (lam * x i) - (1 + lam * x i)| := by
            rw [hE_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ revealedSet z, (3 / 4) * lam ^ 2 * x i ^ 2 := Finset.sum_le_sum hterm
        _ = (3 / 4) * lam ^ 2 * (k * m₂) := by rw [← Finset.mul_sum, hsum_x2]
    have hlm1 : |lam * m₁| ≤ 1 := by
      have hsum_abs : |∑ i ∈ revealedSet z, lam * x i| ≤ k := by
        calc |∑ i ∈ revealedSet z, lam * x i|
            ≤ ∑ i ∈ revealedSet z, |lam * x i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ revealedSet z, (1 : ℝ) := Finset.sum_le_sum hbd
          _ = k := hcard_R
      have heq : lam * m₁ = (∑ i ∈ revealedSet z, lam * x i) / k := by
        rw [← Finset.mul_sum, hsum_x, mul_div_assoc, mul_div_cancel_left₀ _ hk_ne]
      rw [heq, abs_div, abs_of_pos hk_pos]
      exact (div_le_one hk_pos).mpr hsum_abs
    have h2sub : |2 - lam * m₁| ≤ 3 := by
      have h := abs_sub (2 : ℝ) (lam * m₁)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    have hid : pbwd lam - (1 / 2 + (lam / 4) * m₁) =
        ((2 - lam * m₁) * E - lam ^ 2 * k * m₁ ^ 2) / (4 * (k + S)) := by
      rw [(hform lam).1]
      change S / (k + S) - (1 / 2 + (lam / 4) * m₁) = _
      have hS_sub : S = k + lam * k * m₁ + E := by simp [E]
      have hkS_ne : k + S ≠ 0 := (add_pos hk_pos hS_pos).ne'
      field_simp [hkS_ne]
      rw [hS_sub]; ring
    have hm2_nn : 0 ≤ m₂ :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk_pos.le
    have hnum_bd : |(2 - lam * m₁) * E - lam ^ 2 * k * m₁ ^ 2| ≤
        4 * k * (lam ^ 2 * (m₂ + m₁ ^ 2)) := by
      have hE_nn : 0 ≤ (3 / 4) * lam ^ 2 * (k * m₂) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hk_pos.le hm2_nn)
      calc |(2 - lam * m₁) * E - lam ^ 2 * k * m₁ ^ 2|
          ≤ |(2 - lam * m₁) * E| + |lam ^ 2 * k * m₁ ^ 2| := abs_sub _ _
        _ = |2 - lam * m₁| * |E| + lam ^ 2 * k * m₁ ^ 2 := by
            rw [abs_mul, abs_of_nonneg
              (mul_nonneg (mul_nonneg (sq_nonneg _) hk_pos.le) (sq_nonneg _))]
        _ ≤ 3 * ((3 / 4) * lam ^ 2 * (k * m₂)) + lam ^ 2 * k * m₁ ^ 2 := by
            gcongr
        _ ≤ 4 * k * (lam ^ 2 * (m₂ + m₁ ^ 2)) := by nlinarith [mul_nonneg (sq_nonneg lam) hk_pos.le]
    have hpb_bd : |pbwd lam - (1 / 2 + (lam / 4) * m₁)| ≤ lam ^ 2 * (m₂ + m₁ ^ 2) := by
      rw [hid, abs_div, abs_of_pos (by positivity : 0 < 4 * (k + S))]
      calc |(2 - lam * m₁) * E - lam ^ 2 * k * m₁ ^ 2| / (4 * (k + S))
          ≤ (4 * k * (lam ^ 2 * (m₂ + m₁ ^ 2))) / (4 * (k + S)) :=
            div_le_div_of_nonneg_right hnum_bd (by positivity)
        _ ≤ (4 * k * (lam ^ 2 * (m₂ + m₁ ^ 2))) / (4 * k) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by positivity)
                (mul_nonneg (sq_nonneg _) (add_nonneg hm2_nn (sq_nonneg _))))
              (by positivity) (by linarith)
        _ = lam ^ 2 * (m₂ + m₁ ^ 2) := by field_simp [hk_ne]
    have hsum1 : pfwd lam + pbwd lam = 1 := by
      rw [(hform lam).1, (hform lam).2, ← add_div, div_self (add_pos hk_pos hS_pos).ne']
    have hpf_eq : pfwd lam - (1 / 2 - (lam / 4) * m₁) = -(pbwd lam - (1 / 2 + (lam / 4) * m₁)) := by
      linarith
    exact ⟨hpb_bd, by rw [hpf_eq, abs_neg]; exact hpb_bd⟩
  have hm2_nn : 0 ≤ m₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  let M : ℝ := 1 + ∑ i ∈ revealedSet z, |Real.log (parentValueRatio piRef tau z i)|
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hball : ∀ lam ∈ Metric.ball (0 : ℝ) M⁻¹,
      ∀ i ∈ revealedSet z, |lam * Real.log (parentValueRatio piRef tau z i)| ≤ 1 := by
    intro lam hlam i hi
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hlam
    have hxi : |Real.log (parentValueRatio piRef tau z i)| ≤ M := calc
      |Real.log (parentValueRatio piRef tau z i)|
          ≤ ∑ j ∈ revealedSet z, |Real.log (parentValueRatio piRef tau z j)| :=
        Finset.single_le_sum (f := fun j ↦ |Real.log (parentValueRatio piRef tau z j)|)
          (fun _ _ ↦ abs_nonneg _) hi
      _ ≤ 1 + ∑ j ∈ revealedSet z, |Real.log (parentValueRatio piRef tau z j)| :=
        le_add_of_nonneg_left zero_le_one
    rw [abs_mul]
    calc |lam| * |Real.log (parentValueRatio piRef tau z i)|
        ≤ M⁻¹ * M := mul_le_mul hlam.le hxi (abs_nonneg _) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  refine ⟨hform, hquant, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.mem_of_superset
      (Metric.ball_mem_nhds 0 (inv_pos.mpr hM_pos)) fun lam hlam ↦ ?_⟩
    change ‖pbwd lam - (1 / 2 + (lam / 4) * m₁)‖ ≤ 1 * ‖lam ^ 2 * (m₂ + m₁ ^ 2)‖
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hm2_nn (sq_nonneg _)))]
    exact (hquant lam (hball lam hlam)).1
  · refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.mem_of_superset
      (Metric.ball_mem_nhds 0 (inv_pos.mpr hM_pos)) fun lam hlam ↦ ?_⟩
    change ‖pfwd lam - (1 / 2 - (lam / 4) * m₁)‖ ≤ 1 * ‖lam ^ 2 * (m₂ + m₁ ^ 2)‖
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hm2_nn (sq_nonneg _)))]
    exact (hquant lam (hball lam hlam)).2

end GeometricBalancedAOAR

end Papers.arxiv_2606_28301
