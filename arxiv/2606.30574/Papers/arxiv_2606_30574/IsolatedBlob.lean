module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Isolated-Blob Optimal Transport Matching

Formalization of Lemma 10 (`\label{lem:isolated-blob-matching}`) from Balakrishnan
(`arXiv:2606.30574v1`), together with uniform ball-mixture measures `blobMeasure` and piecewise
translations `blobMatchingMap`.

## Main declarations
* `Papers.«arxiv-2606.30574».blobMeasure`, `blobMeasure_def`, `blobMeasure_apply`,
  `isProbabilityMeasure_blobMeasure`, `blobMeasure_ball_eq`,
  `blobMeasure_compl_iUnion_ball_eq_zero`, `blobMeasure_absolutelyContinuous_volume`,
  `blobMeasure_eq_withDensity`
* `Papers.«arxiv-2606.30574».blobMatchingMap`, `blobMatchingMap_def`, `measurable_blobMatchingMap`,
  `blobMatchingMap_apply_of_mem`, `blobMatchingMap_apply_of_notMem`,
  `map_blobMatchingMap_blobMeasure`
* `Papers.«arxiv-2606.30574».isOptimalCoupling_isolated_blob_off_diag_eq_zero`,
  `isQuadraticOTMap_blobMatchingMap`, `ae_eq_blobMatchingMap_of_isQuadraticOTMap`,
  `otLoss_blobMeasure_eq_lot`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_30574

section IsolatedBlobMatching

private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (le_of_eq (congrArg norm (by abel))).trans
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))

private lemma sum_ofReal_mul_ne_top {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {p : ι → ℝ≥0∞} (hp : ∑ i, p i = 1) :
    ∑ i : ι, ENNReal.ofReal (‖y i - x i‖ ^ 2) * p i ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq hp))

/-- Positivity and finiteness of Lebesgue volume of an open Euclidean ball of positive radius. -/
theorem ball_volume_pos_ne_top {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : volume (Metric.ball c r) ≠ 0 ∧ volume (Metric.ball c r) ≠ ⊤ :=
  ⟨(Metric.measure_ball_pos volume c hr).ne', (measure_ball_lt_top (x := c) (r := r)).ne⟩

private lemma map_add_restrict_ball {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume.restrict (Metric.ball a r)).map (· + (b - a)) = volume.restrict (Metric.ball b r) := by
  ext s hs
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z + (b - a)) :=
    measurable_id.add_const (b - a)
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
    show (· + (b - a)) ⁻¹' s ∩ Metric.ball a r = (· + (b - a)) ⁻¹' (s ∩ Metric.ball b r) by
      ext z; simp [Metric.mem_ball, dist_eq_norm],
    ← Measure.map_apply hm (hs.inter measurableSet_ball), map_add_right_eq_self volume (b - a)]

/-- Translation invariance of Lebesgue volume of open balls in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_ball_eq_volume_ball {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.ball a r) = volume (Metric.ball b r) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z + (b - a)) :=
    measurable_id.add_const (b - a)
  have h := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m Set.univ)
    (map_add_restrict_ball a b r)
  simpa [Measure.map_apply hm MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ] using h

/-- Uniform mixture over `Fintype`-indexed open balls `Metric.ball (x i) r` with weights `p i`. -/
def blobMeasure {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (p : ι → ℝ≥0∞) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : ι, (p i / volume (Metric.ball (x i) r)) • volume.restrict (Metric.ball (x i) r)

/-- Definitional unfolding of `blobMeasure`. -/
theorem blobMeasure_def {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (p : ι → ℝ≥0∞) : blobMeasure x r p =
      ∑ i : ι, (p i / volume (Metric.ball (x i) r)) • volume.restrict (Metric.ball (x i) r) := by
  rfl

/-- Evaluation of `blobMeasure` on any measurable set. -/
theorem blobMeasure_apply {d : ℕ} {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (p : ι → ℝ≥0∞) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    blobMeasure x r p s =
      ∑ i : ι, (p i / volume (Metric.ball (x i) r)) * volume (s ∩ Metric.ball (x i) r) := by
  rw [blobMeasure_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- `blobMeasure x r p` is a probability measure whenever `0 < r` and `∑ i, p i = 1`. -/
theorem isProbabilityMeasure_blobMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞)
    (hp : ∑ i, p i = 1) : IsProbabilityMeasure (blobMeasure x r p) := ⟨by
  rw [blobMeasure_apply x r p MeasurableSet.univ]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    have ⟨h0, htop⟩ := ball_volume_pos_ne_top (x i) hr
    rw [Set.univ_inter, ENNReal.div_mul_cancel h0 htop]).trans hp⟩

/-- Each ball `Metric.ball (x i) r` carries mass `p i` under `blobMeasure x r p`. -/
theorem blobMeasure_ball_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞)
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r)) (i : ι) :
    blobMeasure x r p (Metric.ball (x i) r) = p i := by
  classical
  rw [blobMeasure_apply x r p measurableSet_ball, Finset.sum_eq_single i (fun k _ hki ↦ by
      simp [(hdisj hki.symm).inter_eq]) (fun hi ↦ absurd (Finset.mem_univ i) hi), Set.inter_self,
    ENNReal.div_mul_cancel (ball_volume_pos_ne_top (x i) hr).1 (ball_volume_pos_ne_top _ hr).2]

/-- The complement of the union of all balls `Metric.ball (x i) r` is `blobMeasure`-null. -/
theorem blobMeasure_compl_iUnion_ball_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (p : ι → ℝ≥0∞) :
    blobMeasure x r p (⋃ i : ι, Metric.ball (x i) r)ᶜ = 0 := by
  rw [blobMeasure_apply x r p (MeasurableSet.iUnion fun _ ↦ measurableSet_ball).compl]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [(Set.disjoint_compl_left_iff_subset.mpr (Set.subset_iUnion _ i)).inter_eq,
      measure_empty, mul_zero]

/-- `blobMeasure x r p` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem blobMeasure_absolutelyContinuous_volume {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (p : ι → ℝ≥0∞) : blobMeasure x r p ≪ volume :=
  Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ by
    rw [blobMeasure_apply x r p hs]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [measure_mono_null Set.inter_subset_left hvol]

/-- Lebesgue density representation of `blobMeasure x r p`. -/
theorem blobMeasure_eq_withDensity {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (p : ι → ℝ≥0∞) :
    blobMeasure x r p = volume.withDensity fun z ↦ ∑ i : ι, (Metric.ball (x i) r).indicator
      (fun _ ↦ p i / volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) z := by
  ext s hs; rw [blobMeasure_apply x r p hs, withDensity_apply _ hs, lintegral_finsetSum _
    fun _ _ ↦ measurable_const.indicator measurableSet_ball]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [setLIntegral_indicator measurableSet_ball, setLIntegral_const,
      volume_ball_eq_volume_ball (x i) 0 r, Set.inter_comm]

private theorem restrict_ball_blobMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (p : ι → ℝ≥0∞)
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r)) (i : ι) :
    (blobMeasure x r p).restrict (Metric.ball (x i) r) =
      (p i / volume (Metric.ball (x i) r)) • volume.restrict (Metric.ball (x i) r) := by
  classical
  ext s hs; rw [Measure.restrict_apply hs, blobMeasure_apply x r p (hs.inter measurableSet_ball),
    smul_apply, smul_eq_mul, Measure.restrict_apply hs, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [Set.inter_assoc, (hdisj hki.symm).inter_eq])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Set.inter_assoc, Set.inter_self]

/-- Piecewise translation sending `Metric.ball (x i) r` to `Metric.ball (y i) r`. -/
def blobMatchingMap {d : ℕ} {ι : Type*} [Fintype ι] (x y : ι → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z + ∑ i : ι, (Metric.ball (x i) r).indicator (fun _ ↦ y i - x i) z

/-- Definitional unfolding of `blobMatchingMap`. -/
theorem blobMatchingMap_def {d : ℕ} {ι : Type*} [Fintype ι] (x y : ι → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) : blobMatchingMap x y r z =
      z + ∑ i : ι, (Metric.ball (x i) r).indicator (fun _ ↦ y i - x i) z := by rfl

/-- `blobMatchingMap` is Borel measurable. -/
theorem measurable_blobMatchingMap {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) : Measurable (blobMatchingMap x y r) :=
  measurable_id.add
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_ball)

/-- On each source ball `Metric.ball (x i) r`, `blobMatchingMap` translates by `y i - x i`. -/
theorem blobMatchingMap_apply_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {x y : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    {i : ι} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball (x i) r) :
    blobMatchingMap x y r z = z + (y i - x i) := by
  classical
  rw [blobMatchingMap_def, Finset.sum_eq_single i (fun k _ hki ↦ Set.indicator_of_notMem
    ((Set.disjoint_left.mp (hdisj hki.symm)) hz) _) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Set.indicator_of_mem hz]

/-- Outside all source balls `Metric.ball (x i) r`, `blobMatchingMap` is the identity. -/
theorem blobMatchingMap_apply_of_notMem {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ i : ι, z ∉ Metric.ball (x i) r) :
    blobMatchingMap x y r z = z := by
  rw [blobMatchingMap_def, Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hz i) _, add_zero]

/-- `blobMatchingMap x y r` pushes `blobMeasure x r p` forward to `blobMeasure y r p`. -/
theorem map_blobMatchingMap_blobMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    {x y : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (p : ι → ℝ≥0∞) :
    Measure.map (blobMatchingMap x y r) (blobMeasure x r p) = blobMeasure y r p := by
  have hm := measurable_blobMatchingMap x y r; ext s hs
  rw [Measure.map_apply hm hs, blobMeasure_apply x r p (hm hs), blobMeasure_apply y r p hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmt : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z + (y i - x i)) :=
    measurable_id.add_const (y i - x i)
  have hmap := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m s)
    (map_add_restrict_ball (x i) (y i) r)
  rw [Measure.map_apply hmt hs, Measure.restrict_apply (hmt hs),
    Measure.restrict_apply hs] at hmap
  rw [volume_ball_eq_volume_ball (x i) (y i) r, ← hmap]; congr 2; ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_left fun hz ↦ by rw [blobMatchingMap_apply_of_mem hSdisj hz]

private lemma reflTransGen_exists_fin_path {ι : Type*} (R : ι → ι → Prop) {a b : ι}
    (h : Relation.ReflTransGen R a b) : ∃ (m : ℕ) (f : Fin (m + 1) → ι),
      f 0 = a ∧ f (Fin.last m) = b ∧ ∀ t : Fin m, R (f t.castSucc) (f t.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun t ↦ Fin.elim0 t⟩
  | @tail c d _ hbc ih =>
    obtain ⟨m, f, hf0, hflast, hfstep⟩ := ih
    refine ⟨m + 1, Fin.snoc f d, by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0], by simp,
      fun t ↦ ?_⟩
    by_cases ht : t.val < m
    · let k : Fin m := ⟨t.val, ht⟩
      rw [show t.castSucc = k.castSucc.castSucc from Fin.ext rfl,
        show t.succ = k.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hfstep k
    · have htm : t = Fin.last m := Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp ht) t.isLt)
      subst htm; rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_castSucc,
        Fin.snoc_last, hflast]; exact hbc

private lemma coupling_prod_iUnion_right {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    {π : Measure (E × E)} {μ ν : Measure E} (hπ : IsCoupling π μ ν) {C : ι → Set E}
    (hCm : ∀ k, MeasurableSet (C k)) (hCdisj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hCnull : ν (⋃ k, C k)ᶜ = 0) {A : Set E} (hA : MeasurableSet A) :
    π (A ×ˢ Set.univ) = ∑ k : ι, π (A ×ˢ C k) := by
  have hsum : ∑ k : ι, π (A ×ˢ C k) = π (A ×ˢ ⋃ k, C k) := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hk ↦ Set.disjoint_prod.mpr (Or.inr (hCdisj hk)))
      fun k _ ↦ hA.prod (hCm k)]; congr 1; ext ⟨_, _⟩; simp
  have hpre : (Set.univ : Set E) ×ˢ (⋃ k, C k)ᶜ = Prod.snd ⁻¹' (⋃ k, C k)ᶜ := by ext ⟨_, _⟩; simp
  have hcompl0 : π (A ×ˢ (⋃ k, C k)ᶜ) = 0 := measure_mono_null
    (Set.prod_mono_left (Set.subset_univ _)) (by
      rw [hpre, ← Measure.snd_apply (MeasurableSet.iUnion hCm).compl, hπ.snd_eq]; exact hCnull)
  rw [← Set.union_compl_self (⋃ k, C k), Set.prod_union, measure_union (Set.disjoint_prod.mpr
    (Or.inr disjoint_compl_right)) (hA.prod (MeasurableSet.iUnion hCm).compl),
    hcompl0, add_zero, hsum]

private lemma coupling_prod_iUnion_left {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    {π : Measure (E × E)} {μ ν : Measure E} (hπ : IsCoupling π μ ν) {S : ι → Set E}
    (hSm : ∀ i, MeasurableSet (S i)) (hSdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂))
    (hSnull : μ (⋃ i, S i)ᶜ = 0) {B : Set E} (hB : MeasurableSet B) :
    π (Set.univ ×ˢ B) = ∑ i : ι, π (S i ×ˢ B) := by
  have hswap (A : Set E) (hA : MeasurableSet A) : (π.map Prod.swap) (B ×ˢ A) = π (A ×ˢ B) := by
    rw [Measure.map_apply measurable_swap (hB.prod hA)]; congr 1; ext ⟨_, _⟩; simp [and_comm]
  rw [← hswap Set.univ MeasurableSet.univ, coupling_prod_iUnion_right hπ.swap hSm hSdisj hSnull hB]
  exact Finset.sum_congr rfl fun i _ ↦ hswap (S i) (hSm i)

private lemma coupling_ae_mem_diag {d : ℕ} {ι : Type*} [Fintype ι]
    {x y : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ} {p : ι → ℝ≥0∞}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (blobMeasure x r p) (blobMeasure y r p))
    (hoff : ∀ i k, i ≠ k → π (Metric.ball (x i) r ×ˢ Metric.ball (y k) r) = 0) :
    ∀ᵐ z ∂π, z ∈ ⋃ i : ι, Metric.ball (x i) r ×ˢ Metric.ball (y i) r := by
  classical
  let S := fun i ↦ Metric.ball (x i) r; let C := fun i ↦ Metric.ball (y i) r
  have hsub : (⋃ i : ι, S i ×ˢ C i)ᶜ ⊆ ((⋃ i : ι, S i)ᶜ ×ˢ Set.univ) ∪
      (Set.univ ×ˢ (⋃ k : ι, C k)ᶜ) ∪ ⋃ i : ι, ⋃ k ∈ (Finset.univ.erase i), S i ×ˢ C k := by
    rintro ⟨a, b⟩ hab
    by_cases ha : a ∈ ⋃ i : ι, S i; swap; · exact Or.inl (Or.inl ⟨ha, Set.mem_univ _⟩)
    by_cases hb : b ∈ ⋃ k : ι, C k; swap; · exact Or.inl (Or.inr ⟨Set.mem_univ _, hb⟩)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h ↦ hab (Set.mem_iUnion.mpr ⟨i, hi, h ▸ hk⟩),
        Finset.mem_univ _⟩, hi, hk⟩⟩⟩)
  have hmS : MeasurableSet (⋃ i : ι, S i)ᶜ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_ball).compl
  have hmC : MeasurableSet (⋃ k : ι, C k)ᶜ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_ball).compl
  have h1 : π ((⋃ i : ι, S i)ᶜ ×ˢ Set.univ) = 0 := by
    rw [show (⋃ i : ι, S i)ᶜ ×ˢ Set.univ = Prod.fst ⁻¹' (⋃ i : ι, S i)ᶜ by ext ⟨_, _⟩; simp,
      ← Measure.fst_apply hmS, hπ.fst_eq]; exact blobMeasure_compl_iUnion_ball_eq_zero x r p
  have h2 : π (Set.univ ×ˢ (⋃ k : ι, C k)ᶜ) = 0 := by
    rw [show Set.univ ×ˢ (⋃ k : ι, C k)ᶜ = Prod.snd ⁻¹' (⋃ k : ι, C k)ᶜ by ext ⟨_, _⟩; simp,
      ← Measure.snd_apply hmC, hπ.snd_eq]; exact blobMeasure_compl_iUnion_ball_eq_zero y r p
  have h3 : π (⋃ i : ι, ⋃ k ∈ (Finset.univ.erase i), S i ×ˢ C k) = 0 := by
    simp_rw [measure_iUnion_null_iff]; exact fun i k hk ↦ hoff i k (Finset.mem_erase.mp hk).1.symm
  rw [ae_iff]; simpa only [Set.compl_def, Set.mem_ofPred_eq] using
    measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)

private lemma blobMatchingMap_lintegral_cost_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r)) :
    ∫⁻ a, edist a (blobMatchingMap x y r a) ^ (2 : ℝ) ∂(blobMeasure x r p) =
      ∑ i : ι, ENNReal.ofReal (‖y i - x i‖ ^ 2) * p i := by
  let μ := blobMeasure x r p
  have hsum : μ = Measure.sum (fun i : ι ↦ μ.restrict (Metric.ball (x i) r)) := by
    rw [← Measure.restrict_iUnion hSdisj fun _ ↦ measurableSet_ball]
    exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      (by simpa only [Set.compl_def] using blobMeasure_compl_iUnion_ball_eq_zero x r p))).symm
  change ∫⁻ a, edist a (blobMatchingMap x y r a) ^ (2 : ℝ) ∂μ = _
  rw [hsum, lintegral_sum_measure, tsum_fintype]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : (fun a ↦ edist a (blobMatchingMap x y r a) ^ (2 : ℝ)) =ᵐ[μ.restrict
      (Metric.ball (x i) r)] fun _ ↦ ENNReal.ofReal (‖y i - x i‖ ^ 2) :=
    (ae_restrict_mem measurableSet_ball).mono fun a ha ↦ by
      dsimp only; rw [blobMatchingMap_apply_of_mem hSdisj ha, edist_dist, dist_eq_norm,
        sub_add_cancel_left, norm_neg, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, blobMeasure_ball_eq x hr p hSdisj i]

/-- **Isolated blob matching, off-diagonal vanishing** (`\label{lem:isolated-blob-matching}`):
every quadratic optimal coupling `π` between `blobMeasure x r p` and `blobMeasure y r p` assigns
zero mass to `S i ×ˢ C k` for all `i ≠ k`. -/
theorem isOptimalCoupling_isolated_blob_off_diag_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞) (hp : ∑ i, p i = 1)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    (hmargin : ∃ M_in M_out : ℝ, M_in < M_out ∧
      (∀ i, ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y i) r, ‖a - b‖ ≤ M_in) ∧
      (∀ i k, i ≠ k → ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y k) r, M_out ≤ ‖a - b‖))
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      (blobMeasure x r p) (blobMeasure y r p))
    {i₀ k₀ : ι} (hik : i₀ ≠ k₀) : π (Metric.ball (x i₀) r ×ˢ Metric.ball (y k₀) r) = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let S := fun i ↦ Metric.ball (x i) r
  let C := fun i ↦ Metric.ball (y i) r; let μ := blobMeasure x r p; let ν := blobMeasure y r p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_blobMeasure x hr p hp
  have : IsProbabilityMeasure ν := isProbabilityMeasure_blobMeasure y hr p hp
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  obtain ⟨M_in, M_out, hM_lt, hMin, hMout⟩ := hmargin
  let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hc_cont : Continuous c := (show c = fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2) by
    ext z; simp [c, edist_dist, ENNReal.ofReal_pow dist_nonneg]) ▸
      ENNReal.continuous_ofReal.comp ((continuous_dist).pow 2)
  have hfin : transportCost c μ ν ≠ ∞ := ne_top_of_le_ne_top (sum_ofReal_mul_ne_top x y hp)
    ((transportCost_le_lintegral_of_hasLaw ⟨(measurable_blobMatchingMap x y r).aemeasurable,
      map_blobMatchingMap_blobMeasure hSdisj p⟩ c).trans_eq
      (blobMatchingMap_lintegral_cost_eq x y hr p hSdisj))
  have hcyc : IsCyclicallyMonotone (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π.support :=
    (isCyclicallyMonotone_ofReal_iff (fun z ↦ sq_nonneg ‖z.1 - z.2‖)).mp <|
      (show (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) = c by
        ext z; simp [c, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]) ▸
        hπ.isCyclicallyMonotone_support hc_cont hfin
  by_contra hpos; let R : ι → ι → Prop := fun a b ↦ a ≠ b ∧ π (S a ×ˢ C b) ≠ 0
  have hR0 : R i₀ k₀ := ⟨hik, hpos⟩
  have hrow (v : ι) : ∑ k : ι, π (S v ×ˢ C k) = p v := by
    rw [← coupling_prod_iUnion_right hπ.toIsCoupling (fun _ ↦ measurableSet_ball) hCdisj
        (blobMeasure_compl_iUnion_ball_eq_zero y r p) measurableSet_ball,
      show S v ×ˢ Set.univ = Prod.fst ⁻¹' S v by ext ⟨_, _⟩; simp,
      ← Measure.fst_apply measurableSet_ball, hπ.fst_eq, blobMeasure_ball_eq x hr p hSdisj v]
  have hcol (v : ι) : ∑ i : ι, π (S i ×ˢ C v) = p v := by
    rw [← coupling_prod_iUnion_left hπ.toIsCoupling (fun _ ↦ measurableSet_ball) hSdisj
        (blobMeasure_compl_iUnion_ball_eq_zero x r p) measurableSet_ball,
      show Set.univ ×ˢ C v = Prod.snd ⁻¹' C v by ext ⟨_, _⟩; simp,
      ← Measure.snd_apply measurableSet_ball, hπ.snd_eq, blobMeasure_ball_eq y hr p hCdisj v]
  have hreach : Relation.ReflTransGen R k₀ i₀ := by
    by_contra hnot; let A := Finset.univ.filter (fun v ↦ Relation.ReflTransGen R k₀ v)
    have hbal : ∑ v ∈ A, ∑ k : ι, π (S v ×ˢ C k) = ∑ v ∈ A, ∑ i : ι, π (S i ×ˢ C v) :=
      Finset.sum_congr rfl fun v _ ↦ (hrow v).trans (hcol v).symm
    have hsplit (g : ι → ι → ℝ≥0∞) : ∑ v ∈ A, ∑ k : ι, g v k =
        (∑ v ∈ A, ∑ k ∈ A, g v k) + ∑ v ∈ A, ∑ k ∈ Aᶜ, g v k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_add_sum_compl A _).symm
    have hL0 : ∑ v ∈ A, ∑ k ∈ Aᶜ, π (S v ×ˢ C k) = 0 := Finset.sum_eq_zero fun v hv ↦
      Finset.sum_eq_zero fun k hk ↦ by
        have hkR : ¬ Relation.ReflTransGen R k₀ k := fun hr ↦
          (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        by_contra hne0; exact hkR ((Finset.mem_filter.mp hv).2.tail
          ⟨fun h ↦ hkR (h ▸ (Finset.mem_filter.mp hv).2), hne0⟩)
    rw [hsplit (fun v k ↦ π (S v ×ˢ C k)), hsplit (fun v i ↦ π (S i ×ˢ C v)),
      Finset.sum_comm (s := A) (t := A), hL0, add_zero] at hbal
    have hR0' := (ENNReal.add_right_inj (ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top π _)).mp (hbal.symm.trans (add_zero _).symm)
    exact hpos (Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hR0' k₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩))
      i₀ (Finset.mem_compl.mpr fun hm ↦ hnot (Finset.mem_filter.mp hm).2))
  obtain ⟨m, f, hf0, hflast, hfstep⟩ := reflTransGen_exists_fin_path R hreach
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact absurd (hf0.symm.trans hflast) hik.symm
  have h1m : (1 : ℕ) % (m + 1) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hmpos)
  have hw_step (q : Fin (m + 1)) : R (f q) (f (q + 1)) := by
    by_cases hqm : q.val < m
    · let k : Fin m := ⟨q.val, hqm⟩
      have hq1 : q + 1 = k.succ := Fin.ext (by
        change (q.val + 1 % (m + 1)) % (m + 1) = q.val + 1
        rw [h1m, Nat.mod_eq_of_lt (Nat.succ_lt_succ hqm)])
      rw [hq1, show q = k.castSucc from Fin.ext rfl]
      exact hfstep k
    · have hqm_eq : q = Fin.last m := Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hqm) q.isLt)
      have hq1 : q + 1 = 0 := Fin.ext (by
        change (q.val + 1 % (m + 1)) % (m + 1) = 0
        rw [hqm_eq, Fin.val_last, h1m, Nat.mod_self])
      rw [hq1, hqm_eq, hflast, hf0]
      exact hR0
  have hpt_exists (q : Fin (m + 1)) : ∃ z ∈ π.support ∩ (S (f q) ×ˢ C (f (q + 1))), True := by
    by_contra hnone
    exact (hw_step q).2 (measure_mono_null (show S (f q) ×ˢ C (f (q + 1)) ⊆ π.supportᶜ from
      fun z hz hsup ↦ hnone ⟨z, ⟨hsup, hz⟩, trivial⟩) (Measure.measure_compl_support (μ := π)))
  choose z hz _ using hpt_exists
  have hperm := hcyc.sum_le (m + 1) (fun q ↦ (z q).1) (fun q ↦ (z q).2) (fun q ↦ (hz q).1)
    (Equiv.subRight (1 : Fin (m + 1)))
  have hlt (q : Fin (m + 1)) :
      ‖(z q).1 - (z ((Equiv.subRight (1 : Fin (m + 1))) q)).2‖ ^ 2 < ‖(z q).1 - (z q).2‖ ^ 2 := by
    have hbq1 : (z (q - 1)).2 ∈ C (f q) := by
      have hmem := (hz (q - 1)).2.2; rwa [sub_add_cancel] at hmem
    have hstrict : ‖(z q).1 - (z (q - 1)).2‖ < ‖(z q).1 - (z q).2‖ :=
      (hMin (f q) (z q).1 (hz q).2.1 (z (q - 1)).2 hbq1).trans_lt (hM_lt.trans_le
        (hMout (f q) (f (q + 1)) (hw_step q).1 (z q).1 (hz q).2.1 (z q).2 (hz q).2.2))
    have hsq : ‖(z q).1 - (z (q - 1)).2‖ ^ 2 < ‖(z q).1 - (z q).2‖ ^ 2 := by
      nlinarith [norm_nonneg ((z q).1 - (z (q - 1)).2), norm_nonneg ((z q).1 - (z q).2)]
    simpa [Equiv.subRight_apply] using hsq
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  exact (Finset.sum_lt_sum (fun q _ ↦ (hlt q).le) ⟨0, Finset.mem_univ _, hlt 0⟩).not_ge hperm

private lemma coupling_restrict_fst {d : ℕ} {ι : Type*} [Fintype ι]
    {x y : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ} {p : ι → ℝ≥0∞}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (blobMeasure x r p) (blobMeasure y r p))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    (hoff : ∀ i k, i ≠ k → π (Metric.ball (x i) r ×ˢ Metric.ball (y k) r) = 0) (i : ι) :
    (π.restrict (Metric.ball (x i) r ×ˢ Metric.ball (y i) r)).fst =
      (blobMeasure x r p).restrict (Metric.ball (x i) r) := by
  classical
  ext A hA; have hSiA : MeasurableSet (Metric.ball (x i) r ∩ A) := measurableSet_ball.inter hA
  have hsum := coupling_prod_iUnion_right hπ (fun _ ↦ measurableSet_ball) hCdisj
    (blobMeasure_compl_iUnion_ball_eq_zero y r p) hSiA
  rw [Finset.sum_eq_single i (fun k _ hki ↦ measure_mono_null
      (Set.prod_mono_left Set.inter_subset_left) (hoff i k hki.symm))
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    show (Metric.ball (x i) r ∩ A) ×ˢ Set.univ = Prod.fst ⁻¹' (Metric.ball (x i) r ∩ A) by
      ext ⟨_, _⟩; simp, ← Measure.fst_apply hSiA, hπ.fst_eq] at hsum
  rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA),
    show Prod.fst ⁻¹' A ∩ Metric.ball (x i) r ×ˢ Metric.ball (y i) r =
      (Metric.ball (x i) r ∩ A) ×ˢ Metric.ball (y i) r by ext ⟨_, _⟩; simp; tauto,
    ← hsum, Measure.restrict_apply hA, Set.inter_comm A (Metric.ball (x i) r)]

private lemma isolated_blob_coupling_cost_eq {d : ℕ} {ι : Type*} [Fintype ι]
    {x y : ι → EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) {p : ι → ℝ≥0∞} (hp : ∑ i, p i = 1)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π (blobMeasure x r p) (blobMeasure y r p))
    (hoff : ∀ i k, i ≠ k → π (Metric.ball (x i) r ×ˢ Metric.ball (y k) r) = 0) :
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = (∑ i : ι, ENNReal.ofReal (‖y i - x i‖ ^ 2) * p i) +
      ∑ i : ι, ∫⁻ z in Metric.ball (x i) r ×ˢ Metric.ball (y i) r,
        edist (z.1 + (y i - x i)) z.2 ^ (2 : ℝ) ∂π := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let S := fun i ↦ Metric.ball (x i) r
  let C := fun i ↦ Metric.ball (y i) r; let μ := blobMeasure x r p; let ν := blobMeasure y r p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_blobMeasure x hr p hp
  have : IsProbabilityMeasure ν := isProbabilityMeasure_blobMeasure y hr p hp
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hpi_sum : π = Measure.sum (fun i : ι ↦ π.restrict (S i ×ˢ C i)) := by
    rw [← Measure.restrict_iUnion (fun _ _ hij ↦ Set.disjoint_prod.mpr (Or.inl (hSdisj hij)))
      fun _ ↦ measurableSet_ball.prod measurableSet_ball]
    exact (Measure.restrict_eq_self_of_ae_mem (coupling_ae_mem_diag hπ hoff)).symm
  have hterm (i : ι) : ∫⁻ z in S i ×ˢ C i, edist z.1 z.2 ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (‖y i - x i‖ ^ 2) * p i +
        ∫⁻ z in S i ×ˢ C i, edist (z.1 + (y i - x i)) z.2 ^ (2 : ℝ) ∂π := by
    let πi := π.restrict (S i ×ˢ C i); let v := y i - x i
    have : IsFiniteMeasure πi := inferInstance
    have hfst_i : πi.fst = μ.restrict (S i) := coupling_restrict_fst hπ hCdisj hoff i
    have hsnd_i : πi.snd = ν.restrict (C i) := by
      ext B hB; have hCiB : MeasurableSet (C i ∩ B) := measurableSet_ball.inter hB
      have hsum := coupling_prod_iUnion_left hπ (fun _ ↦ measurableSet_ball) hSdisj
        (blobMeasure_compl_iUnion_ball_eq_zero x r p) hCiB
      rw [Finset.sum_eq_single i (fun k _ hki ↦ measure_mono_null
          (Set.prod_mono_right Set.inter_subset_left) (hoff k i hki))
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
        show Set.univ ×ˢ (C i ∩ B) = Prod.snd ⁻¹' (C i ∩ B) by ext ⟨_, _⟩; simp,
        ← Measure.snd_apply hCiB, hπ.snd_eq] at hsum
      rw [Measure.snd_apply hB, Measure.restrict_apply (measurable_snd hB),
        show Prod.snd ⁻¹' B ∩ S i ×ˢ C i = S i ×ˢ (C i ∩ B) by ext ⟨_, _⟩; simp; tauto,
        ← hsum, Measure.restrict_apply hB, Set.inter_comm B]
    have hmap_i : (μ.restrict (S i)).map (· + v) = ν.restrict (C i) := by
      rw [restrict_ball_blobMeasure x r p hSdisj i, restrict_ball_blobMeasure y r p hCdisj i,
        Measure.map_smul, map_add_restrict_ball (x i) (y i) r,
        volume_ball_eq_volume_ball (x i) (y i) r]; fun_prop
    have h_bnd {f : E × E → ℝ} (hf : Continuous f) (K : ℝ)
        (hK : ∀ z : E × E, z.1 ∈ S i → z.2 ∈ C i → ‖f z‖ ≤ K) : Integrable f πi :=
      Integrable.of_bound hf.aestronglyMeasurable K ((ae_restrict_mem
        (measurableSet_ball.prod measurableSet_ball)).mono fun z hz ↦ hK z hz.1 hz.2)
    have h_int_sub : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) πi :=
      h_bnd (by fun_prop) ((r + ‖x i - y i‖ + r) ^ 2) fun z h1 h2 ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have ht := norm_sub_le_three z.1 (x i) (y i) z.2
        rw [norm_sub_rev (y i) z.2] at ht; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h_int_shift : Integrable (fun z : E × E ↦ ‖(z.1 + v) - z.2‖ ^ 2) πi :=
      h_bnd (by fun_prop) ((2 * r) ^ 2) fun z h1 h2 ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          show (z.1 + v) - z.2 = (z.1 - x i) + (y i - z.2) by dsimp [v]; abel]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_add_le _ _).trans (by rw [norm_sub_rev (y i) z.2]; linarith)) 2
    have h_in_bnd (g : E × E → E) (hg : Continuous g)
        (hgr : ∀ z : E × E, z.1 ∈ S i → z.2 ∈ C i → ‖g z‖ < r) :
        Integrable (fun z : E × E ↦ ⟪g z, v⟫) πi :=
      h_bnd (by fun_prop) (r * ‖v‖) fun z h1 h2 ↦ (Real.norm_eq_abs _).trans_le
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgr z h1 h2).le
          (norm_nonneg _)))
    have h_in1 := h_in_bnd (fun z ↦ z.1 - x i) (by fun_prop)
      fun z h1 _ ↦ by simpa [S, Metric.mem_ball, dist_eq_norm] using h1
    have h_in2 := h_in_bnd (fun z ↦ z.2 - y i) (by fun_prop)
      fun z _ h2 ↦ by simpa [C, Metric.mem_ball, dist_eq_norm] using h2
    have h_inner_eq : ∫ z : E × E, ⟪z.1 - x i, v⟫ ∂πi = ∫ z : E × E, ⟪z.2 - y i, v⟫ ∂πi := by
      have hm2 : AEStronglyMeasurable (fun b : E ↦ ⟪b - y i, v⟫) (ν.restrict (C i)) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      rw [show ∫ z, ⟪z.1 - x i, v⟫ ∂πi = ∫ a, ⟪a - x i, v⟫ ∂(μ.restrict (S i)) by
          rw [← hfst_i, Measure.fst, integral_map measurable_fst.aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))],
        show ∫ z, ⟪z.2 - y i, v⟫ ∂πi = ∫ b, ⟪b - y i, v⟫ ∂(ν.restrict (C i)) by
          rw [← hsnd_i, Measure.snd, integral_map measurable_snd.aemeasurable
            (by rwa [← Measure.snd, hsnd_i])],
        ← hmap_i, integral_map (Measurable.aemeasurable (by fun_prop)) (hmap_i ▸ hm2)]
      exact integral_congr_ae (ae_of_all _ fun a ↦ congrArg (fun u ↦ ⟪u, v⟫) (by dsimp [v]; abel))
    have hpt_alg (z : E × E) : ‖z.1 - z.2‖ ^ 2 =
        ((‖(z.1 + v) - z.2‖ ^ 2 + ‖v‖ ^ 2) - 2 * ⟪z.1 - x i, v⟫) + 2 * ⟪z.2 - y i, v⟫ := by
      have h1 : ‖(z.1 + v) - z.2‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 + 2 * ⟪z.1 - z.2, v⟫ + ‖v‖ ^ 2 := by
        rw [show (z.1 + v) - z.2 = (z.1 - z.2) - (-v) by abel,
          norm_sub_sq_real, inner_neg_right, norm_neg]; ring
      have h2 : ⟪z.1 - z.2, v⟫ = ⟪z.1 - x i, v⟫ - ⟪z.2 - y i, v⟫ - ‖v‖ ^ 2 := by
        rw [show z.1 - z.2 = (z.1 - x i) - (z.2 - y i) - v by dsimp [v]; abel,
          inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have h_int_eq : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂πi =
        ‖v‖ ^ 2 * (πi Set.univ).toReal + ∫ z : E × E, ‖(z.1 + v) - z.2‖ ^ 2 ∂πi := by
      have hi1 : Integrable (fun z : E × E ↦ ‖(z.1 + v) - z.2‖ ^ 2 + ‖v‖ ^ 2) πi :=
        h_int_shift.add (integrable_const _)
      have hi2 : Integrable (fun z : E × E ↦
          (‖(z.1 + v) - z.2‖ ^ 2 + ‖v‖ ^ 2) - 2 * ⟪z.1 - x i, v⟫) πi := hi1.sub (h_in1.const_mul 2)
      rw [show (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) = fun z ↦
          ((‖(z.1 + v) - z.2‖ ^ 2 + ‖v‖ ^ 2) - 2 * ⟪z.1 - x i, v⟫) + 2 * ⟪z.2 - y i, v⟫
          from funext hpt_alg, integral_add hi2 (h_in2.const_mul 2),
        integral_sub hi1 (h_in1.const_mul 2), integral_add h_int_shift (integrable_const _),
        integral_const_mul, integral_const_mul, h_inner_eq, integral_const, smul_eq_mul,
        Measure.real_def]; ring
    have h_mass : πi Set.univ = p i := by
      have h0 := congr_arg (fun m : Measure E ↦ m Set.univ) hfst_i
      simp only [Measure.fst_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter] at h0; exact h0.trans (blobMeasure_ball_eq x hr p hSdisj i)
    have hp_top : p i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq hp)
    have hl {f g : E × E → E} (h : Integrable (fun z ↦ ‖f z - g z‖ ^ 2) πi) :
        ∫⁻ z, edist (f z) (g z) ^ (2 : ℝ) ∂πi = ENNReal.ofReal (∫ z, ‖f z - g z‖ ^ 2 ∂πi) := by
      rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun z ↦ by
        rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    change ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂πi =
      ENNReal.ofReal (‖v‖ ^ 2) * p i + ∫⁻ z, edist (z.1 + v) z.2 ^ (2 : ℝ) ∂πi
    rw [hl h_int_sub, hl h_int_shift, h_int_eq, h_mass, ENNReal.ofReal_add
      (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hp_top]
  conv_lhs => rw [hpi_sum, lintegral_sum_measure, tsum_fintype]
  simp_rw [hterm, Finset.sum_add_distrib]; dsimp [S, C]

/-- **Isolated blob matching, optimality** (`\label{lem:isolated-blob-matching}`):
`blobMatchingMap x y r` is a quadratic OT map from `blobMeasure x r p` to `blobMeasure y r p`. -/
theorem isQuadraticOTMap_blobMatchingMap {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞) (hp : ∑ i, p i = 1)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    (hmargin : ∃ M_in M_out : ℝ, M_in < M_out ∧
      (∀ i, ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y i) r, ‖a - b‖ ≤ M_in) ∧
      (∀ i k, i ≠ k → ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y k) r, M_out ≤ ‖a - b‖)) :
    IsQuadraticOTMap (blobMeasure x r p) (blobMeasure y r p) (blobMatchingMap x y r) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := blobMeasure x r p; let ν := blobMeasure y r p; let T₀ := blobMatchingMap x y r
  have : IsProbabilityMeasure μ := isProbabilityMeasure_blobMeasure x hr p hp
  have : IsProbabilityMeasure ν := isProbabilityMeasure_blobMeasure y hr p hp
  have hTm : Measurable T₀ := measurable_blobMatchingMap x y r
  have hLaw : HasLaw T₀ ν μ := ⟨hTm.aemeasurable, map_blobMatchingMap_blobMeasure hSdisj p⟩
  have hcm : AEMeasurable (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) (graphPlan T₀ μ) :=
    (measurable_edist.pow_const (2 : ℝ)).aemeasurable
  rw [isQuadraticOTMap_iff]; refine ⟨hTm, ?_⟩
  rw [isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hLaw hcm,
    isOptimalCoupling_graphPlan_iff hLaw hcm]
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalCoupling_edist_rpow μ ν (2 : ℝ)
  have hoff : ∀ i k, i ≠ k → π₀ (Metric.ball (x i) r ×ˢ Metric.ball (y k) r) = 0 :=
    fun i k hik ↦ isOptimalCoupling_isolated_blob_off_diag_eq_zero x y hr p hp hSdisj hCdisj
      hmargin hπ₀ hik
  refine le_antisymm (transportCost_le_lintegral_of_hasLaw hLaw _) ?_
  rw [blobMatchingMap_lintegral_cost_eq x y hr p hSdisj, ← hπ₀.lintegral_eq,
    isolated_blob_coupling_cost_eq hr hp hSdisj hCdisj hπ₀.toIsCoupling hoff]; exact le_self_add

/-- **Isolated blob matching, `μ`-a.e. uniqueness** (`\label{lem:isolated-blob-matching}`):
every quadratic OT map from `blobMeasure x r p` to `blobMeasure y r p` agrees `μ`-almost everywhere
with `blobMatchingMap x y r`. -/
theorem ae_eq_blobMatchingMap_of_isQuadraticOTMap {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞) (hp : ∑ i, p i = 1)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    (hmargin : ∃ M_in M_out : ℝ, M_in < M_out ∧
      (∀ i, ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y i) r, ‖a - b‖ ≤ M_in) ∧
      (∀ i k, i ≠ k → ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y k) r, M_out ≤ ‖a - b‖))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : IsQuadraticOTMap (blobMeasure x r p) (blobMeasure y r p) T) :
    T =ᵐ[blobMeasure x r p] blobMatchingMap x y r := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := blobMeasure x r p; let ν := blobMeasure y r p; let T₀ := blobMatchingMap x y r
  have : IsProbabilityMeasure μ := isProbabilityMeasure_blobMeasure x hr p hp
  have : IsProbabilityMeasure ν := isProbabilityMeasure_blobMeasure y hr p hp
  obtain ⟨hTm, hTK⟩ := isQuadraticOTMap_iff.mp hT
  have hT₀ := (isQuadraticOTMap_iff.mp
    (isQuadraticOTMap_blobMatchingMap x y hr p hp hSdisj hCdisj hmargin)).2
  have hLawT : HasLaw T ν μ := ⟨hTm.aemeasurable, hTK.map_eq⟩
  have hLaw₀ : HasLaw T₀ ν μ :=
    ⟨(measurable_blobMatchingMap x y r).aemeasurable, map_blobMatchingMap_blobMeasure hSdisj p⟩
  have hcm (S : E → E) : AEMeasurable (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) (graphPlan S μ) :=
    (measurable_edist.pow_const (2 : ℝ)).aemeasurable
  have hopt_gp :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hLawT (hcm T)).mp hTK
  have hopt₀ :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hLaw₀ (hcm T₀)).mp hT₀
  have hoff : ∀ i k, i ≠ k → (graphPlan T μ) (Metric.ball (x i) r ×ˢ Metric.ball (y k) r) = 0 :=
    fun i k hik ↦ isOptimalCoupling_isolated_blob_off_diag_eq_zero x y hr p hp hSdisj hCdisj
      hmargin hopt_gp hik
  have heq_costs := hopt_gp.lintegral_eq.trans hopt₀.lintegral_eq.symm
  rw [isolated_blob_coupling_cost_eq hr hp hSdisj hCdisj hopt_gp.toIsCoupling hoff,
    (lintegral_graphPlan hLaw₀.aemeasurable (hcm T₀)).trans
      (blobMatchingMap_lintegral_cost_eq x y hr p hSdisj)] at heq_costs
  have hrem0 : ∑ i : ι, ∫⁻ z in Metric.ball (x i) r ×ˢ Metric.ball (y i) r,
      edist (z.1 + (y i - x i)) z.2 ^ (2 : ℝ) ∂(graphPlan T μ) = 0 :=
    (ENNReal.add_right_inj (sum_ofReal_mul_ne_top x y hp)).mp (heq_costs.trans (add_zero _).symm)
  have hae_each : ∀ᵐ z ∂(graphPlan T μ),
      ∀ i : ι, z ∈ Metric.ball (x i) r ×ˢ Metric.ball (y i) r → z.2 = z.1 + (y i - x i) := by
    rw [ae_all_iff]; intro i
    have hm_f : Measurable (fun z : E × E ↦ edist (z.1 + (y i - x i)) z.2 ^ (2 : ℝ)) :=
      (measurable_edist.comp ((measurable_fst.add_const _).prodMk measurable_snd)).pow_const 2
    have hae_gp :=
      (lintegral_eq_zero_iff hm_f).mp (Finset.sum_eq_zero_iff.mp hrem0 i (Finset.mem_univ i))
    filter_upwards [(ae_restrict_iff' (measurableSet_ball.prod measurableSet_ball)).mp hae_gp]
      with z hz hmem
    refine (edist_eq_zero.mp ?_).symm; by_contra hne
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne)
      (edist_ne_top (z.1 + (y i - x i)) z.2)).ne' (hz hmem)
  have hae_gp_eq : ∀ᵐ z ∂(graphPlan T μ), z.2 = T₀ z.1 := by
    filter_upwards [coupling_ae_mem_diag hopt_gp.toIsCoupling hoff, hae_each] with z hz_diag hz_eq
    obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hz_diag
    dsimp only [T₀]; rw [hz_eq k ⟨hk1, hk2⟩, blobMatchingMap_apply_of_mem hSdisj hk1]
  exact (ae_graphPlan_iff hTm.aemeasurable (measurableSet_eq_fun measurable_snd
    ((measurable_blobMatchingMap x y r).comp measurable_fst))).mp hae_gp_eq

/-- Because `blobMatchingMap x y r` is `μ`-a.e. unique, `otLoss` equals `lot`. -/
theorem otLoss_blobMeasure_eq_lot {d : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (p : ι → ℝ≥0∞) (hp : ∑ i, p i = 1)
    (hSdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r))
    (hCdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (y i) r) (Metric.ball (y j) r))
    (hmargin : ∃ M_in M_out : ℝ, M_in < M_out ∧
      (∀ i, ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y i) r, ‖a - b‖ ≤ M_in) ∧
      (∀ i k, i ≠ k → ∀ a ∈ Metric.ball (x i) r, ∀ b ∈ Metric.ball (y k) r, M_out ≤ ‖a - b‖))
    (T_hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    otLoss (blobMeasure x r p) (blobMeasure y r p) T_hat =
      lot (blobMeasure x r p) (blobMatchingMap x y r) T_hat :=
  otLoss_eq_lot T_hat
    (isQuadraticOTMap_blobMatchingMap x y hr p hp hSdisj hCdisj hmargin)
    (fun _ hT ↦ ae_eq_blobMatchingMap_of_isQuadraticOTMap x y hr p hp hSdisj hCdisj hmargin hT)

end IsolatedBlobMatching

end Papers.arxiv_2606_30574

end
