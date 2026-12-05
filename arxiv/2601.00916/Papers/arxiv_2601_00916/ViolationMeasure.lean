module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2601_00916.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Openness and Measure Positivity of the Violation Set `I_n^m`

This module formalizes the subspace-topology openness and measure positivity results from Section 5
(`Non-solutions discussion`) of `arXiv:2601.00916v4`:
- Openness of the violation set `I_n^m` in the subspace topology of the constraint hypersurface
  `H_m` (Section 5, lines 500–501).
- Positive `(m - 1)`-dimensional Lebesgue measure of the preimage of `I_n^m` under the global
  logarithmic chart `logChart` (Section 5, line 502).
- Positive `(m - 1)`-dimensional Euclidean Hausdorff measure `μHE[m - 1]` and Hausdorff measure
  `μH[(m - 1 : ℝ)]` of the violation set `I_n^m` embedded in `EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `Papers.«arxiv-2601.00916».isOpen_violationSet_subtype`
- `Papers.«arxiv-2601.00916».logChart`
- `Papers.«arxiv-2601.00916».logChart_def`
- `Papers.«arxiv-2601.00916».logChart_mem_constraintHypersurface`
- `Papers.«arxiv-2601.00916».measure_pos_logChart_preimage_violationSet`
- `Papers.«arxiv-2601.00916».measure_pos_euclideanHausdorff_violationSet`
- `Papers.«arxiv-2601.00916».measure_pos_hausdorff_violationSet`
-/

public section

namespace Papers.arxiv_2601_00916

open scoped BigOperators

/-! ### Openness of `I_n^m` in `H_m` and logarithmic chart measure -/

/-- For every `m` and `n`, the violation set `I_n^m` is open in the subspace topology of the
constraint hypersurface `H_m` (Section 5, lines 500–501). -/
theorem isOpen_violationSet_subtype (m n : ℕ) :
    IsOpen {p : constraintHypersurface m | (p : Fin m → ℝ) ∈ violationSet m n} := by
  have heq : {p : constraintHypersurface m | (p : Fin m → ℝ) ∈ violationSet m n} =
      (fun p : constraintHypersurface m ↦ damascusSum m n p) ⁻¹' Set.Ioi 0 := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_violationSet_iff, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨p.2, h⟩⟩
  rw [heq]
  refine isOpen_Ioi.preimage ?_
  exact (continuousOn_damascusSum m n).comp_continuous continuous_subtype_val
    fun p j ↦ (p.2.1 j).le

/-- Global logarithmic chart `u ↦ (e^{u_0}, ..., e^{u_{k-1}}, e^{-∑ i, u_i})`
parameterizing the constraint hypersurface `H_{k+1}` from `Fin k → ℝ`. -/
@[expose] noncomputable def logChart (k : ℕ) (u : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun i ↦ Real.exp (u i)) (Real.exp (-∑ i, u i))

theorem logChart_def (k : ℕ) (u : Fin k → ℝ) :
    logChart k u = Fin.snoc (fun i ↦ Real.exp (u i)) (Real.exp (-∑ i, u i)) :=
  rfl

theorem logChart_mem_constraintHypersurface (k : ℕ) (u : Fin k → ℝ) :
    logChart k u ∈ constraintHypersurface (k + 1) := by
  rw [mem_constraintHypersurface_iff]
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [logChart, Real.exp_pos]
    · intro i
      simp [logChart, Real.exp_pos]
  · rw [Fin.prod_univ_castSucc]
    simp [logChart, ← Real.exp_sum, ← Real.exp_add]

/-- Section 5 (line 502): if `I_n^{k+1}` is nonempty, its preimage under `logChart k` is a
nonempty open subset of `Fin k → ℝ` and hence has positive `k`-dimensional Lebesgue measure. -/
theorem measure_pos_logChart_preimage_violationSet {k n : ℕ}
    (hne : (violationSet (k + 1) n).Nonempty) :
    0 < MeasureTheory.volume (logChart k ⁻¹' violationSet (k + 1) n) := by
  have hcont_log : Continuous (logChart k) := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ ?_ j
    · simp only [logChart, Fin.snoc_last]
      fun_prop
    · intro i
      simp only [logChart, Fin.snoc_castSucc]
      fun_prop
  have heq : logChart k ⁻¹' violationSet (k + 1) n =
      (fun u ↦ damascusSum (k + 1) n (logChart k u)) ⁻¹' Set.Ioi 0 := by
    ext u
    simp only [Set.mem_preimage, mem_violationSet_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨logChart_mem_constraintHypersurface k u, h⟩⟩
  have hopen : IsOpen (logChart k ⁻¹' violationSet (k + 1) n) := by
    rw [heq]
    refine isOpen_Ioi.preimage ?_
    exact (continuousOn_damascusSum (k + 1) n).comp_continuous hcont_log
      fun u j ↦ ((logChart_mem_constraintHypersurface k u).1 j).le
  obtain ⟨x, hx⟩ := hne
  let u : Fin k → ℝ := fun i ↦ Real.log (x i.castSucc)
  have hchart : logChart k u = x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [logChart, Fin.snoc_last, Real.exp_neg, Real.exp_sum]
      have hprod_cast : ∏ i : Fin k, Real.exp (u i) = ∏ i : Fin k, x i.castSucc :=
        Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hx.1.1 i.castSucc)
      rw [hprod_cast]
      have hprod := hx.1.2
      rw [Fin.prod_univ_castSucc] at hprod
      exact inv_eq_of_mul_eq_one_right hprod
    · intro i
      simp only [logChart, Fin.snoc_castSucc]
      exact Real.exp_log (hx.1.1 i.castSucc)
  have hu : u ∈ logChart k ⁻¹' violationSet (k + 1) n := by
    rw [Set.mem_preimage, hchart]
    exact hx
  exact hopen.measure_pos MeasureTheory.volume ⟨u, hu⟩

/-- For `1 ≤ m`, if `I_n^m` is nonempty, then `I_n^m` embedded in `EuclideanSpace ℝ (Fin m)`
has positive `(m - 1)`-dimensional Euclidean Hausdorff measure `μHE[m - 1]`
(Section 5, induced Lebesgue measure on `H_m`). -/
theorem measure_pos_euclideanHausdorff_violationSet {m n : ℕ} (hm : 1 ≤ m)
    (hne : (violationSet m n).Nonempty) :
    0 < MeasureTheory.Measure.euclideanHausdorffMeasure (m - 1)
      {x : EuclideanSpace ℝ (Fin m) | (x : Fin m → ℝ) ∈ violationSet m n} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change 0 < MeasureTheory.Measure.euclideanHausdorffMeasure k
    {x : EuclideanSpace ℝ (Fin (k + 1)) | (x : Fin (k + 1) → ℝ) ∈ violationSet (k + 1) n}
  let proj : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ x i.castSucc)
  have hproj_lip : LipschitzWith 1 proj := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin k, ‖(proj x - proj y).ofLp i‖ ^ 2 =
        ∑ i : Fin k, ‖(x - y).ofLp i.castSucc‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let S : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {x : EuclideanSpace ℝ (Fin (k + 1)) | (x : Fin (k + 1) → ℝ) ∈ violationSet (k + 1) n}
  let posOpen : Set (EuclideanSpace ℝ (Fin k)) := {y | ∀ i : Fin k, 0 < y i}
  let g : EuclideanSpace ℝ (Fin k) → Fin (k + 1) → ℝ :=
    fun y ↦ Fin.snoc (fun i ↦ y i) (∏ i : Fin k, y i)⁻¹
  let U : Set (EuclideanSpace ℝ (Fin k)) :=
    {y | (∀ i : Fin k, 0 < y i) ∧ 0 < damascusSum (k + 1) n (g y)}
  have hpos_open : IsOpen posOpen := by
    have hset : posOpen =
        ⋂ i : Fin k, (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) ⁻¹' Set.Ioi 0 := by
      ext y
      simp [posOpen]
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
  have hg_cont : ContinuousOn g posOpen := by
    rw [continuousOn_pi]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [g, Fin.snoc_last]
      refine ContinuousOn.inv₀ ?_ ?_
      · exact (continuous_finsetProd Finset.univ fun i _ ↦
          PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
      · intro y hy
        exact (Finset.prod_pos fun i _ ↦ hy i).ne'
    · intro i
      simp only [g, Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
  have hsum_cont : ContinuousOn (fun y ↦ damascusSum (k + 1) n (g y)) posOpen := by
    refine (continuousOn_damascusSum (k + 1) n).comp hg_cont fun y hy j ↦ ?_
    refine Fin.lastCases ?_ ?_ j
    · simp only [g, Fin.snoc_last]
      exact (inv_pos.mpr (Finset.prod_pos fun i _ ↦ hy i)).le
    · intro i
      simp only [g, Fin.snoc_castSucc]
      exact (hy i).le
  have hU_open : IsOpen U :=
    hsum_cont.isOpen_inter_preimage hpos_open isOpen_Ioi
  obtain ⟨x₀, hx₀⟩ := hne
  let y₀ : EuclideanSpace ℝ (Fin k) := proj (WithLp.toLp 2 x₀)
  have hy₀_pos : ∀ i : Fin k, 0 < y₀ i := fun i ↦ hx₀.1.1 i.castSucc
  have hgy₀ : g y₀ = x₀ := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [g, Fin.snoc_last, y₀, proj]
      have hprod := hx₀.1.2
      rw [Fin.prod_univ_castSucc] at hprod
      exact inv_eq_of_mul_eq_one_right hprod
    · intro i
      simp only [g, Fin.snoc_castSucc]
      rfl
  have hy₀_mem : y₀ ∈ U := ⟨hy₀_pos, by rw [hgy₀]; exact hx₀.2⟩
  have hU_sub : U ⊆ proj '' S := by
    intro y hy
    refine ⟨WithLp.toLp 2 (g y), ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, hy.2⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [g, Fin.snoc_last]
          exact inv_pos.mpr (Finset.prod_pos fun i _ ↦ hy.1 i)
        · intro i
          simp only [g, Fin.snoc_castSucc]
          exact hy.1 i
      · rw [Fin.prod_univ_castSucc]
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
        exact mul_inv_cancel₀ (Finset.prod_pos fun i _ ↦ hy.1 i).ne'
    · ext i
      simp only [proj, g, Fin.snoc_castSucc]
  have hvol_pos : 0 < MeasureTheory.volume U :=
    hU_open.measure_pos MeasureTheory.volume ⟨y₀, hy₀_mem⟩
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume k] at hvol_pos
  have hle1 : MeasureTheory.Measure.euclideanHausdorffMeasure k U ≤
      MeasureTheory.Measure.euclideanHausdorffMeasure k (proj '' S) :=
    MeasureTheory.measure_mono hU_sub
  have hle2 := hproj_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le k (s := S)
  simp only [ENNReal.coe_one, one_pow, one_mul] at hle2
  exact lt_of_lt_of_le hvol_pos (hle1.trans hle2)

/-- For `1 ≤ m`, if `I_n^m` is nonempty, then `I_n^m` embedded in `EuclideanSpace ℝ (Fin m)`
has positive `(m - 1)`-dimensional Hausdorff measure `μH[(m - 1 : ℝ)]`. -/
theorem measure_pos_hausdorff_violationSet {m n : ℕ} (hm : 1 ≤ m)
    (hne : (violationSet m n).Nonempty) :
    0 < MeasureTheory.Measure.hausdorffMeasure ((m - 1 : ℕ) : ℝ)
      {x : EuclideanSpace ℝ (Fin m) | (x : Fin m → ℝ) ∈ violationSet m n} := by
  rw [pos_iff_ne_zero]
  intro h
  rw [← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff] at h
  exact (measure_pos_euclideanHausdorff_violationSet hm hne).ne' h

end Papers.arxiv_2601_00916
