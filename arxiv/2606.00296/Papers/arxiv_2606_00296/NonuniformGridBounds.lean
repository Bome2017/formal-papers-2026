module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_00296.GridBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Non-Uniform Grid Coverage and Load-Balancing Generalization Bounds

This module formalizes the non-uniform nested grid coverage, volume-packing load-balancing bound,
and generalization bounds from Section 5.2 and Appendix E of Unique Subedi and Ambuj Tewari,
*"Is Zero-Shot Super-Resolution Possible in Operator Learning?"* (`arXiv:2606.00296v1`), stated
directly on canonical `Metric.directedHausdorffDist`, `Metric.fillDistance`, and
`Metric.separationRadius`:

1. **Coverage bound by fill distance** (Section 5.2):
   `Papers.arxiv_2606_00296.directedHausdorffDist_le_fillDistance`.
2. **Volume-packing fiber and load-balancing bounds** (Appendix E):
   `Papers.arxiv_2606_00296.card_filter_nn_le_fill_div_sep` and
   `Papers.arxiv_2606_00296.loadBalancingFactor_le_fill_div_sep`.
3. **Non-uniform grid generalization bounds** (Section 5.2):
   `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound` and
   `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound_of_meshRatio_le`.

## Main declarations

* `Papers.arxiv_2606_00296.directedHausdorffDist_le_fillDistance`
* `Papers.arxiv_2606_00296.card_filter_nn_le_fill_div_sep`
* `Papers.arxiv_2606_00296.loadBalancingFactor_le_fill_div_sep`
* `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound`
* `Papers.arxiv_2606_00296.nonuniformGrid_generalization_bound_of_meshRatio_le`

## Source correspondence

* Section 5.2 and Appendix E:
  `directedHausdorffDist_le_fillDistance`, `card_filter_nn_le_fill_div_sep`,
  `loadBalancingFactor_le_fill_div_sep`, `nonuniformGrid_generalization_bound`,
  `nonuniformGrid_generalization_bound_of_meshRatio_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### Non-Uniform Grid Coverage and Load-Balancing Bounds -/

/-- For nested finite grids `Yk ⊆ Yℓ` contained in a bounded domain `Y`, the directed Hausdorff
coverage from `Yℓ` to `Yk` is bounded above by the fill distance
`Metric.fillDistance (Yk : Set E) Y`. -/
theorem directedHausdorffDist_le_fillDistance {E : Type*} [PseudoMetricSpace E]
    {Y : Set E} {Yk Yℓ : Finset E} (hYk : Yk.Nonempty) (hSub : Yk ⊆ Yℓ)
    (hYℓ : (Yℓ : Set E) ⊆ Y) (hYbdd : Bornology.IsBounded Y) :
    Metric.directedHausdorffDist (Yℓ : Set E) (Yk : Set E) ≤
      Metric.fillDistance (Yk : Set E) Y := by
  rw [directedHausdorffDist_finset_eq Yk Yℓ hYk (hYk.mono hSub)]
  refine Finset.sup'_le (hYk.mono hSub) _ fun y hy ↦ ?_
  rw [← infDist_finset_eq_inf' Yk hYk y]
  exact Metric.le_fillDistance_of_mem hYbdd (hYℓ hy)

/-- Volume-packing fiber bound for nested finite grids `Yk ⊆ Yℓ` inside a bounded set `Y ⊆ ℝ^d`
with `1 < Yℓ.card`: any nearest-neighbor map `nn` from `Yℓ` to `Yk` assigns at most
`(1 + Metric.fillDistance (Yk : Set _) Y / Metric.separationRadius (Yℓ : Set _)) ^ d` points of
`Yℓ` to each `z ∈ Yk`. -/
theorem card_filter_nn_le_fill_div_sep {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {Yk Yℓ : Finset (EuclideanSpace ℝ (Fin d))}
    (hYk : Yk.Nonempty) (hSub : Yk ⊆ Yℓ)
    (hYℓ : (Yℓ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hYbdd : Bornology.IsBounded Y) (hcard : 1 < Yℓ.card)
    {nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnn : IsNearestNeighborMap Yk Yℓ nn) [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Yk) :
    ((Yℓ.filter (fun y ↦ nn y = z)).card : ℝ) ≤
      (1 + Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y /
        Metric.separationRadius (Yℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d := by
  have hd : 0 < d := by
    by_contra hd0
    obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd0
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
    exact hab (by ext j; exact j.elim0)
  have hNonemptyFin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set q : ℝ := Metric.separationRadius (Yℓ : Set (EuclideanSpace ℝ (Fin d)))
  set h : ℝ := Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y
  have hq_pos : 0 < q :=
    Metric.separationRadius_pos Yℓ.finite_toSet (Finset.one_lt_card_iff_nontrivial.mp hcard)
  have hh_nonneg : 0 ≤ h := Metric.fillDistance_nonneg (Yk : Set (EuclideanSpace ℝ (Fin d))) Y
  set A : Finset (EuclideanSpace ℝ (Fin d)) := Yℓ.filter (fun y ↦ nn y = z)
  have hdist_le : ∀ y ∈ A, dist y z ≤ h := by
    intro y hy
    obtain ⟨hyℓ, hyz⟩ := Finset.mem_filter.mp hy
    have hinf_le : dist y z ≤ Metric.infDist y (Yk : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [infDist_finset_eq_inf' Yk hYk y]
      refine Finset.le_inf' hYk _ fun w hw ↦ ?_
      rw [← hyz]
      exact hnn.dist_le hyℓ hw
    exact le_trans hinf_le (Metric.le_fillDistance_of_mem hYbdd (hYℓ hyℓ))
  have hdisj : Set.PairwiseDisjoint (A : Set (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ Metric.ball y q) := by
    intro y₁ hy₁ y₂ hy₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Metric.mem_ball] at hx₁ hx₂
    have hy₁ℓ : y₁ ∈ Yℓ := (Finset.mem_filter.mp hy₁).1
    have hy₂ℓ : y₂ ∈ Yℓ := (Finset.mem_filter.mp hy₂).1
    have hsep : 2 * q ≤ dist y₁ y₂ := two_mul_separationRadius_le hy₁ℓ hy₂ℓ hne
    have htri : dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
    rw [dist_comm y₁ x] at htri
    linarith
  have hsub_ball : (⋃ y ∈ A, Metric.ball y q) ⊆ Metric.ball z (h + q) := by
    intro x hx
    simp only [Set.mem_iUnion, Metric.mem_ball] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := hx
    have hlt : dist x y + dist y z < h + q := by
      rw [add_comm h q]
      exact add_lt_add_of_lt_of_le hxy (hdist_le y hy)
    exact lt_of_le_of_lt (dist_triangle x y z) hlt
  have hvol_le :
      ∑ y ∈ A, volume (Metric.ball y q) ≤ volume (Metric.ball z (h + q)) := by
    calc
      ∑ y ∈ A, volume (Metric.ball y q)
          = volume (⋃ y ∈ A, Metric.ball y q) :=
        (MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
      _ ≤ volume (Metric.ball z (h + q)) :=
        MeasureTheory.measure_mono hsub_ball
  set cVol : ℝ≥0∞ := ENNReal.ofReal
    (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hcVol_pos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hcVol_ne_zero : cVol ≠ 0 := (ENNReal.ofReal_pos.mpr hcVol_pos).ne'
  have hcVol_ne_top : cVol ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol_ball_eq : ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ,
      volume (Metric.ball x r) = ENNReal.ofReal r ^ d * cVol := by
    intro x r
    rw [EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin]
  simp_rw [hvol_ball_eq] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hpow_le_enn : (A.card : ℝ≥0∞) * ENNReal.ofReal q ^ d ≤ ENNReal.ofReal (h + q) ^ d :=
    (ENNReal.mul_le_mul_iff_left hcVol_ne_zero hcVol_ne_top).mp hvol_le
  have hmul_le_real : (A.card : ℝ) * q ^ d ≤ (h + q) ^ d := by
    have hhq_nonneg : 0 ≤ h + q := by linarith
    rw [← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_pow hq_pos.le d,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card), ← ENNReal.ofReal_pow hhq_nonneg d]
      at hpow_le_enn
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hhq_nonneg d)).mp hpow_le_enn
  have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
  calc
    (A.card : ℝ) = ((A.card : ℝ) * q ^ d) / q ^ d := by
      field_simp [hqd_pos.ne']
    _ ≤ (h + q) ^ d / q ^ d :=
      div_le_div_of_nonneg_right hmul_le_real hqd_pos.le
    _ = ((h + q) / q) ^ d := (div_pow (h + q) q d).symm
    _ = (1 + h / q) ^ d := by
      congr 1
      field_simp [hq_pos.ne']
      ring

/-- Volume-packing upper bound on the load-balancing factor for nested non-uniform grids `Yk ⊆ Yℓ`
in `ℝ^d`:
`loadBalancingFactor Yk Yℓ ≤ (1 + Metric.fillDistance Yk Y / Metric.separationRadius Yℓ) ^ d`. -/
theorem loadBalancingFactor_le_fill_div_sep {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {Yk Yℓ : Finset (EuclideanSpace ℝ (Fin d))}
    (hYk : Yk.Nonempty) (hSub : Yk ⊆ Yℓ)
    (hYℓ : (Yℓ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hYbdd : Bornology.IsBounded Y) (hcard : 1 < Yℓ.card) :
    (loadBalancingFactor Yk Yℓ hYk : ℝ) ≤
      (1 + Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y /
        Metric.separationRadius (Yℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d := by
  classical
  obtain ⟨nn, hnn, hload⟩ := exists_isNearestNeighborMap_nnLoad_eq Yk Yℓ hYk
  obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup' hYk
    (fun z ↦ (Yℓ.filter (fun y ↦ nn y = z)).card)
  rw [← hload, nnLoad_eq, hsup]
  exact card_filter_nn_le_fill_div_sep hYk hSub hYℓ hYbdd hcard hnn hz

/-- Zero-shot generalization bound for nested non-uniform grids `Yk ⊆ Yℓ` in `ℝ^d` expressed
directly in terms of `Metric.fillDistance (Yk : Set _) Y` and
`Metric.separationRadius (Yℓ : Set _)`. -/
theorem nonuniformGrid_generalization_bound {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {Yk Yℓ : Finset (EuclideanSpace ℝ (Fin d))}
    (hYk : Yk.Nonempty) (hSub : Yk ⊆ Yℓ)
    (hYℓ : (Yℓ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hYbdd : Bornology.IsBounded Y) (hcard : 1 < Yℓ.card)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Yk) μ)
    (hmeasTest : AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Yℓ) μ) :
    gridError μ Fhat G Yℓ ≤
      ((Yk.card : ℝ) / (Yℓ.card : ℝ)) *
        (2 * (1 + Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y /
          Metric.separationRadius (Yℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d - 1) *
        gridError μ Fhat G Yk +
      (1 - (Yk.card : ℝ) / (Yℓ.card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y ^ (2 * (α : ℝ))) := by
  have hYkY : (Yk : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y :=
    Set.Subset.trans (Finset.coe_subset.mpr hSub) hYℓ
  have hub := zeroShot_generalization_bound μ hYk hSub hYkY hYℓ hα hFhat hG hint hmeasTest
  have hload := loadBalancingFactor_le_fill_div_sep hYk hSub hYℓ hYbdd hcard
  have hcov := directedHausdorffDist_le_fillDistance hYk hSub hYℓ hYbdd
  have hterm1 :
      ((Yk.card : ℝ) / (Yℓ.card : ℝ)) *
          (2 * (loadBalancingFactor Yk Yℓ hYk : ℝ) - 1) *
          gridError μ Fhat G Yk ≤
        ((Yk.card : ℝ) / (Yℓ.card : ℝ)) *
          (2 * (1 + Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y /
            Metric.separationRadius (Yℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d - 1) *
          gridError μ Fhat G Yk := by
    have hE_nonneg : 0 ≤ gridError μ Fhat G Yk := gridError_nonneg μ Fhat G Yk
    have hcard_nonneg : 0 ≤ (Yk.card : ℝ) / (Yℓ.card : ℝ) := by positivity
    gcongr
  have hterm2 :
      (1 - (Yk.card : ℝ) / (Yℓ.card : ℝ)) *
          (8 * (c : ℝ) ^ 2 *
            Metric.directedHausdorffDist (Yℓ : Set (EuclideanSpace ℝ (Fin d)))
              (Yk : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) ≤
        (1 - (Yk.card : ℝ) / (Yℓ.card : ℝ)) *
          (8 * (c : ℝ) ^ 2 *
            Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y ^ (2 * (α : ℝ))) := by
    have h1_nonneg : 0 ≤ 1 - (Yk.card : ℝ) / (Yℓ.card : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (hYk.mono hSub).card_pos)]
      exact Nat.cast_le.mpr (Finset.card_le_card hSub)
    have hrpow :
        Metric.directedHausdorffDist (Yℓ : Set (EuclideanSpace ℝ (Fin d)))
            (Yk : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ)) ≤
          Metric.fillDistance (Yk : Set (EuclideanSpace ℝ (Fin d))) Y ^ (2 * (α : ℝ)) :=
      Real.rpow_le_rpow Metric.directedHausdorffDist_nonneg hcov (by positivity)
    gcongr
  linarith

/-- Uniform-ratio generalization bound for a nested sequence of grids `Yseq : ℕ → Finset _`
inside a bounded domain `Y ⊆ ℝ^d` satisfying
`Metric.fillDistance (Yseq k : Set _) Y / Metric.separationRadius (Yseq ℓ : Set _) ≤ C`
for all `k ≤ ℓ`. -/
theorem nonuniformGrid_generalization_bound_of_meshRatio_le {V : Type*} {d : ℕ}
    [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (Yseq : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (hMono : ∀ k, Yseq k ⊆ Yseq (k + 1))
    (hSubY : ∀ k, (Yseq k : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hYbdd : Bornology.IsBounded Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : ∀ k, Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (Yseq k)) μ)
    {C : ℝ}
    (hRatio : ∀ k ℓ, k ≤ ℓ →
      Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y /
        Metric.separationRadius (Yseq ℓ : Set (EuclideanSpace ℝ (Fin d))) ≤ C) :
    ∀ k ℓ, k ≤ ℓ → (Yseq k).Nonempty → 1 < (Yseq ℓ).card →
      gridError μ Fhat G (Yseq ℓ) ≤
        ((Yseq k).card : ℝ) / ((Yseq ℓ).card : ℝ) * (2 * (1 + C) ^ d - 1) *
          gridError μ Fhat G (Yseq k) +
        (1 - ((Yseq k).card : ℝ) / ((Yseq ℓ).card : ℝ)) *
          (8 * (c : ℝ) ^ 2 *
            Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y ^
              (2 * (α : ℝ))) := by
  intro k ℓ hkl hYk hcard
  have hSub : Yseq k ⊆ Yseq ℓ := monotone_nat_of_le_succ hMono hkl
  have hub := nonuniformGrid_generalization_bound μ hYk hSub (hSubY ℓ) hYbdd hcard
    hα hFhat hG (hint k) (hint ℓ).aestronglyMeasurable
  have hfill_nonneg : 0 ≤ Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y :=
    Metric.fillDistance_nonneg _ _
  have hsep_pos : 0 < Metric.separationRadius (Yseq ℓ : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.separationRadius_pos (Yseq ℓ).finite_toSet
      (Finset.one_lt_card_iff_nontrivial.mp hcard)
  have hratio_nonneg :
      0 ≤ Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y /
        Metric.separationRadius (Yseq ℓ : Set (EuclideanSpace ℝ (Fin d))) :=
    div_nonneg hfill_nonneg hsep_pos.le
  have hpow :
      (1 + Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y /
        Metric.separationRadius (Yseq ℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d ≤
        (1 + C) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith [hRatio k ℓ hkl]) d
  have hterm1 :
      ((Yseq k).card : ℝ) / ((Yseq ℓ).card : ℝ) *
          (2 * (1 + Metric.fillDistance (Yseq k : Set (EuclideanSpace ℝ (Fin d))) Y /
            Metric.separationRadius (Yseq ℓ : Set (EuclideanSpace ℝ (Fin d)))) ^ d - 1) *
          gridError μ Fhat G (Yseq k) ≤
        ((Yseq k).card : ℝ) / ((Yseq ℓ).card : ℝ) * (2 * (1 + C) ^ d - 1) *
          gridError μ Fhat G (Yseq k) := by
    have hE_nonneg : 0 ≤ gridError μ Fhat G (Yseq k) := gridError_nonneg μ Fhat G (Yseq k)
    have hcard_nonneg : 0 ≤ ((Yseq k).card : ℝ) / ((Yseq ℓ).card : ℝ) := by positivity
    gcongr
  linarith

end Papers.arxiv_2606_00296

end
