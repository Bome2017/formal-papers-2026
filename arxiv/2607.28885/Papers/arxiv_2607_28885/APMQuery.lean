module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.APMGraph

import Mathlib.Data.List.Nodup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

/-!
# APM Query-Time and Storage Complexity Bounds (Lemmas 4.3–4.4)

This module completes the analysis of the APM intersection graph `G_ε(K)` from Section 4 of
Abdelkader and Mount, *"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`):

- **Lemma 4.3 (`apm_query_time`, `apm-query-time.lem`)**: `O_{d,γ}(1 + log (1 / ε))` worst-case
  query time for arbitrary `q ∈ ℝᵈ` starting from a root covering `0`, together with the parametric
  version `apm_query_time_parametric` for `κ`-approximate ellipsoids (including a rigorous
  `O_{d,γ}(1)` volume-packing bound on all post-`∂K_ε` iterations).
- **Lemma 4.4 (`apm_space_bound`, `apm-space-bound.lem`)**: `O_{d,γ}(1 / ε^{(d-1)/2})` storage
  complexity for `d ≥ 2`, plus the sharp `d = 1` bound `apm_space_bound_dim_one`
  (`O_γ(1 + log (1 / ε))`).

## Main definitions

* `Papers.arxiv_2607_28885.apmStorageSize`

## Main results

* `Papers.arxiv_2607_28885.apm_query_time_parametric`
* `Papers.arxiv_2607_28885.apm_query_time`
* `Papers.arxiv_2607_28885.apm_space_bound`
* `Papers.arxiv_2607_28885.apm_space_bound_dim_one`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal

/-- Storage size (in real-RAM words) of an APM graph on `X ⊆ ℝᵈ`: for each vertex `v ∈ X`,
stores its `d` center coordinates, its `d × d` ellipsoid matrix, and its adjacency list. -/
def apmStorageSize {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph { x // x ∈ X }) [DecidableRel G.Adj] : ℕ :=
  ∑ v : { x // x ∈ X }, (d + d * d + G.degree v)

/-- Formula for `apmStorageSize` as a sum over vertices. -/
theorem apmStorageSize_eq {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph { x // x ∈ X }) [DecidableRel G.Adj] :
    apmStorageSize G = ∑ v : { x // x ∈ X }, (d + d * d + G.degree v) := by rfl

/-! ### Lemma 4.3 (`apm-query-time.lem`): Worst-Case `O(1 + log (1/ε))` Query Time -/

/-- One-step Macbeath expansion from Hilbert proximity `d_K(a, b) ≤ (1 / 2) log (3 / 2)`:
for every `r ≥ 0`, `M^r_K(b) ⊆ M^{2 + 3 r}_K(a)`. -/
private theorem macbeathRegion_subset_of_hilbertDist_le_step {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {a b : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ interior (K : Set _)) (hb : b ∈ interior (K : Set _))
    (hd : hilbertDist K a b ≤ (1 / 2) * Real.log (3 / 2)) {r : ℝ} (hr : 0 ≤ r) :
    macbeathRegion K r b ⊆ macbeathRegion K (2 + 3 * r) a := by
  have hb_M : b ∈ macbeathRegion K (1 / 2) a := by
    have h1 := hilbertBall_subset_macbeathRegion ha ((1 / 2 : ℝ) * Real.log (3 / 2))
      (mem_hilbertBall_iff.2 ⟨hb, hd⟩)
    have heq : Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 / 2))) - 1 = 1 / 2 := by
      have : 2 * ((1 / 2 : ℝ) * Real.log (3 / 2)) = Real.log (3 / 2) := by ring
      rw [this, Real.exp_log (by norm_num)]; norm_num
    rwa [heq] at h1
  have hinter : (macbeathRegion K (1 / 2) a ∩ macbeathRegion K (1 / 2) b).Nonempty :=
    ⟨b, hb_M, center_mem_macbeathRegion (interior_subset hb) (1 / 2)⟩
  have hexp := expansion_containment (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (interior_subset ha) hinter (α := 2 * r) (by linarith)
  dsimp only at hexp
  have h1 : 2 * r * (1 / 2 : ℝ) = r := by ring
  have h2 : (2 + 2 * r * (1 + 1 / 2 : ℝ)) / (1 - 1 / 2) * (1 / 2) = 2 + 3 * r := by ring
  rwa [h1, h2] at hexp

/-- Inductive Macbeath expansion along a Hilbert geodesic: if `d_K(a, b) ≤ k * (1/2) log (3/2)`,
then for every `r ≥ 0`, `M^r_K(b) ⊆ M^{3^k * (r + 1)}_K(a)`. -/
private theorem macbeathRegion_subset_of_hilbertDist_le_nat {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} :
    ∀ (k : ℕ) {a b : EuclideanSpace ℝ (Fin d)},
      a ∈ interior (K : Set _) → b ∈ interior (K : Set _) →
      hilbertDist K a b ≤ (k : ℝ) * ((1 / 2) * Real.log (3 / 2)) →
      ∀ {r : ℝ}, 0 ≤ r →
        macbeathRegion K r b ⊆ macbeathRegion K ((3 : ℝ) ^ k * (r + 1)) a := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb hd r hr
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul] at hd ⊢
    have hab : a = b :=
      (hilbertDist_eq_zero_iff ha hb).1 (le_antisymm hd (hilbertDist_nonneg ha hb))
    subst hab
    exact macbeathRegion_mono hr (by linarith) (interior_subset ha)
  | succ k ih =>
    intro a b ha hb hd r hr
    set r₀ : ℝ := (1 / 2) * Real.log (3 / 2)
    have hr₀_pos : 0 < r₀ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    by_cases hle : hilbertDist K a b ≤ (k : ℝ) * r₀
    · refine (ih ha hb hle hr).trans (macbeathRegion_mono (by positivity) ?_ (interior_subset ha))
      rw [pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) k]
    · push Not at hle
      have hab : a ≠ b := by
        rintro rfl
        rw [hilbertDist_self] at hle
        linarith [mul_nonneg (Nat.cast_nonneg k) hr₀_pos.le]
      have hcont : ContinuousOn (fun t : ℝ => hilbertDist K a ((1 - t) • a + t • b))
          (Set.Icc 0 1) := by
        have hv : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
        have hbase := continuousOn_hilbertDist_ray ha hv
        have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ico 0 (rayExit K a (b - a)) := by
          intro t ht
          refine ⟨ht.1, ?_⟩
          have h1 : (1 : ℝ) < rayExit K a (b - a) :=
            (add_smul_mem_interior_iff_lt_rayExit ha hv zero_le_one).1 (by simpa using hb)
          linarith [ht.2]
        have heq : ∀ t : ℝ, a + t • (b - a) = (1 - t) • a + t • b := fun t => by module
        simpa only [heq] using hbase.mono hsub
      have hmem_ivt : (k : ℝ) * r₀ ∈
          Set.Icc (hilbertDist K a (((1 : ℝ) - 0) • a + (0 : ℝ) • b))
            (hilbertDist K a (((1 : ℝ) - 1) • a + (1 : ℝ) • b)) := by
        have h0 : ((1 : ℝ) - 0) • a + (0 : ℝ) • b = a := by module
        have h1 : ((1 : ℝ) - 1) • a + (1 : ℝ) • b = b := by module
        rw [h0, h1, hilbertDist_self]
        exact ⟨mul_nonneg (Nat.cast_nonneg k) hr₀_pos.le, hle.le⟩
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem_ivt
      set m := (1 - t) • a + t • b
      have hm_int : m ∈ interior (K : Set _) :=
        K.convex.interior ha hb (sub_nonneg.2 ht1) ht0 (by ring)
      have hadd : hilbertDist K a m + hilbertDist K m b = hilbertDist K a b :=
        hilbertDist_add_of_mem_segment ha hb ht0 ht1
      have hmb_le : hilbertDist K m b ≤ r₀ := by
        have : ((k + 1 : ℕ) : ℝ) * r₀ = (k : ℝ) * r₀ + r₀ := by push_cast; ring
        linarith
      have hstep := macbeathRegion_subset_of_hilbertDist_le_step hm_int hb hmb_le hr
      have hprev := ih ha hm_int ht_eq.le (r := 2 + 3 * r) (by linarith)
      have heq_rad : (3 : ℝ) ^ k * (2 + 3 * r + 1) = (3 : ℝ) ^ (k + 1) * (r + 1) := by
        rw [pow_succ]; ring
      rw [heq_rad] at hprev
      exact hstep.trans hprev

/-- Packing bound on the number of pairwise-disjoint packing ellipsoids whose centers lie inside
a Hilbert ball `B_K(q', R_post)` of constant radius `R_post`: independent of `ε`. -/
private theorem card_centers_in_hilbertBall_le {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {κ lamP' R_post : ℝ} (hκ : 1 ≤ κ) (hlamP0 : 0 < lamP')
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    {q' : EuclideanSpace ℝ (Fin d)} (hq'_int : q' ∈ interior (K : Set _))
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF_int : ∀ x ∈ F, x ∈ interior (K : Set _))
    (hE_sub : ∀ x ∈ F, ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x)
    (hE_sup : ∀ x ∈ F, ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1)
    (hF_disj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1))
    (hF_ball : ∀ x ∈ F, x ∈ hilbertBall K q' R_post) :
    let k := Nat.ceil (R_post / ((1 / 2) * Real.log (3 / 2)))
    let B1 := (3 : ℝ) ^ k * (lamP' + 1)
    let B2 := (3 : ℝ) ^ k * 2
    (F.card : ℝ) ≤ (B1 * B2 * κ / lamP') ^ d := by
  intro k B1 B2
  have hr0_pos : 0 < (1 / 2 : ℝ) * Real.log (3 / 2) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hR_le_k : R_post ≤ (k : ℝ) * ((1 / 2) * Real.log (3 / 2)) :=
    (div_le_iff₀ hr0_pos).1 (Nat.le_ceil _)
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  let Ep : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1
  have hvol_M_scale : ∀ r : ℝ, 0 ≤ r →
      volume (macbeathRegion K r q') =
        ENNReal.ofReal (r ^ d) * volume (macbeathRegion K 1 q') := by
    intro r hr
    set M := { v : EuclideanSpace ℝ (Fin d) | q' + v ∈ (K : Set _) ∧ q' - v ∈ (K : Set _) }
    have htrans (s : Set (EuclideanSpace ℝ (Fin d))) :
        volume ((fun v => q' + v) '' s) = volume s := by
      have hpre : (fun v => q' + v) '' s = (fun v => -q' + v) ⁻¹' s := by
        ext y; constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hy; exact ⟨-q' + y, hy, by abel_nf⟩
      rw [hpre, MeasureTheory.measure_preimage_add]
    have hMr : macbeathRegion K r q' = (fun v => q' + v) '' (r • M) := by
      ext y; rw [mem_macbeathRegion_iff]
      constructor
      · rintro ⟨v, h1, h2, rfl⟩; exact ⟨r • v, ⟨v, ⟨h1, h2⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨v, h1, h2, rfl⟩
    have hM1 : macbeathRegion K 1 q' = (fun v => q' + v) '' M := by
      ext y; rw [mem_macbeathRegion_iff]
      constructor
      · rintro ⟨v, h1, h2, rfl⟩; exact ⟨v, ⟨h1, h2⟩, by simp⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨v, h1, h2, by simp⟩
    rw [hMr, hM1, htrans, htrans, Measure.addHaar_smul_of_nonneg volume hr,
      finrank_euclideanSpace_fin]
  have hM1_pos : volume (macbeathRegion K 1 q') ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq'_int)
    have hsub : Metric.closedBall q' (r / 2) ⊆ macbeathRegion K 1 q' := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      refine mem_macbeathRegion_iff.2 ⟨y - q', ?_, ?_, by simp⟩
      · apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel]; linarith
      · apply hball; rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    exact (lt_of_lt_of_le (Metric.measure_closedBall_pos volume q' (half_pos hr))
      (measure_mono hsub)).ne'
  have hM1_top : volume (macbeathRegion K 1 q') ≠ ⊤ :=
    (isCompact_macbeathRegion K 1 q').measure_lt_top.ne
  have hsub_all : ∀ x ∈ F, Ep x ⊆ macbeathRegion K B1 q' ∧
      ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) * volume (macbeathRegion K 1 q') ≤
        volume (Ep x) := by
    intro x hx
    have hx_int := hF_int x hx
    have hdx : hilbertDist K q' x ≤ (k : ℝ) * ((1 / 2) * Real.log (3 / 2)) :=
      (mem_hilbertBall_iff.1 (hF_ball x hx)).2.trans hR_le_k
    have hexp1 : macbeathRegion K lamP' x ⊆ macbeathRegion K B1 q' :=
      macbeathRegion_subset_of_hilbertDist_le_nat k hq'_int hx_int hdx hlamP0.le
    have hdx_sym : hilbertDist K x q' ≤ (k : ℝ) * ((1 / 2) * Real.log (3 / 2)) := by
      rwa [hilbertDist_comm]
    have hexp2 : macbeathRegion K 1 q' ⊆ macbeathRegion K B2 x := by
      have h := macbeathRegion_subset_of_hilbertDist_le_nat k hx_int hq'_int hdx_sym zero_le_one
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rwa [h11] at h
    have hM1_sub : macbeathRegion K 1 q' ⊆
        (fun u => x + (B2 * κ) • L x u) '' Metric.closedBall 0 1 :=
      hexp2.trans (hE_sup x hx B2 hB2_pos.le)
    have hvol_lb : ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) * volume (macbeathRegion K 1 q') ≤
        volume (Ep x) := by
      have hscale : volume (Ep x) = ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) *
          volume ((fun u => x + (B2 * κ) • L x u) '' Metric.closedBall 0 1) := by
        dsimp [Ep]
        rw [volume_affine_ellipsoid_scale x (L x) hlamP0.le,
          volume_affine_ellipsoid_scale x (L x) (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          div_mul_cancel₀ _ (by positivity)]
      rw [hscale]
      gcongr
    exact ⟨(hE_sub x hx lamP' hlamP0.le).trans hexp1, hvol_lb⟩
  have hmeas_F : ∀ x ∈ F, MeasurableSet (Ep x) := fun x _ =>
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
      (continuous_const.add
        (continuous_const_smul lamP' |>.comp (L x).continuous))).isClosed.measurableSet
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) *
      volume (macbeathRegion K 1 q') ≤
      ENNReal.ofReal (B1 ^ d) * volume (macbeathRegion K 1 q') := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) *
          volume (macbeathRegion K 1 q')
        = ∑ _ ∈ F, ENNReal.ofReal ((lamP' / (B2 * κ)) ^ d) *
            volume (macbeathRegion K 1 q') := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ x ∈ F, volume (Ep x) := Finset.sum_le_sum fun x hx => (hsub_all x hx).2
      _ = volume (⋃ x ∈ F, Ep x) := (measure_biUnion_finset hF_disj hmeas_F).symm
      _ ≤ volume (macbeathRegion K B1 q') :=
            measure_mono (Set.iUnion₂_subset fun x hx => (hsub_all x hx).1)
      _ = ENNReal.ofReal (B1 ^ d) * volume (macbeathRegion K 1 q') :=
            hvol_M_scale B1 hB1_pos.le
  have hcancel := (ENNReal.mul_le_mul_iff_left hM1_pos hM1_top).1 hsum
  have hreal : (F.card : ℝ) * (lamP' / (B2 * κ)) ^ d ≤ B1 ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcancel
  have hdiv := (le_div_iff₀ (pow_pos (div_pos hlamP0 (by positivity)) d)).2 hreal
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hlamP0.ne', hB2_pos.ne', (show κ ≠ 0 by linarith)]

/-- Hilbert-ball bound for any post-`∂K_ε` visited vertex `v ∈ K_ε` whose `lamC'`-Macbeath region
contains a point `p_v = t_v • q` on the ray beyond `q' = (1 - 2 ε / γ) * rayExit K 0 q • q`. -/
private theorem hilbertDist_post_vertex_le {d : ℕ} {γ ε lamC' : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : IsCanonicalForm γ K) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) (hlamC0 : 0 < lamC') (hlamC1 : lamC' < 1)
    {q v : EuclideanSpace ℝ (Fin d)} (hq_ne : q ≠ 0) (hv_er : v ∈ erosion γ ε K)
    {t_v : ℝ} (ht_gt : (1 - 2 * ε / γ) * rayExit K 0 q < t_v)
    (hpM : t_v • q ∈ macbeathRegion K lamC' v) :
    hilbertDist K (((1 - 2 * ε / γ) * rayExit K 0 q) • q) v ≤
      (1 / 2) * Real.log (2 / (γ * (1 - lamC'))) +
        (1 / 2) * Real.log ((1 + lamC') / (1 - lamC')) := by
  have h1mlc : 0 < 1 - lamC' := sub_pos.2 hlamC1
  set sK : ℝ := rayExit K 0 q
  have hsK_pos : 0 < sK := rayExit_pos hK.zero_mem_interior hq_ne
  set c_er : ℝ := 1 - 2 * ε / γ
  have hc_er_pos : 0 < c_er := by dsimp [c_er]; rw [sub_pos, div_lt_one hγ0]; exact hε
  set t_star : ℝ := c_er * sK
  have ht_star_pos : 0 < t_star := mul_pos hc_er_pos hsK_pos
  set q' : EuclideanSpace ℝ (Fin d) := t_star • q
  have hq'_er : q' ∈ erosion γ ε K := by
    refine mem_erosion_iff.2 ⟨sK • q, ?_, by dsimp [q', t_star]; rw [smul_smul]⟩
    simpa using add_rayExit_smul_mem hK.zero_mem hq_ne
  have hq'_int : q' ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hq'_er
  have hv_int : v ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hv_er
  set p_v : EuclideanSpace ℝ (Fin d) := t_v • q
  have htv_le : t_v ≤ (1 - (1 - lamC') * (2 * ε / γ)) * sK := by
    rcases mem_macbeathRegion_iff.1 hpM with ⟨u, hu1, _, hu_eq⟩
    rcases mem_erosion_iff.1 hv_er with ⟨y, hyK, hy_eq⟩
    set α : ℝ := 1 - (1 - lamC') * (2 * ε / γ)
    have hα_pos : 0 < α := by
      have h2 : 2 * ε / γ < 1 := (div_lt_one hγ0).2 hε
      dsimp [α]; nlinarith
    have hsum_eq : (1 - lamC') * c_er + lamC' = α := by dsimp [c_er, α]; ring
    have hp_smul : p_v ∈ α • (K : Set (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨(((1 - lamC') * c_er) / α) • y + (lamC' / α) • (v + u),
        K.convex hyK hu1 (by positivity) (by positivity)
          (by rw [← add_div, hsum_eq, div_self hα_pos.ne']), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hα_pos.ne',
        mul_div_cancel₀ _ hα_pos.ne', mul_smul, show c_er • y = v from hy_eq,
        smul_add, hu_eq]
      module
    rcases hp_smul with ⟨k, hkK, hk_eq⟩
    have hmemK : (t_v / α) • q ∈ (K : Set _) := by
      have : (t_v / α) • q = k := by
        have := congrArg (fun z => α⁻¹ • z) hk_eq
        dsimp only at this
        rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul] at this
        dsimp only [p_v] at this
        rw [smul_smul, inv_mul_eq_div] at this
        exact this.symm
      rwa [this]
    have hdiv_le := (add_smul_mem_iff_le_rayExit hK.zero_mem hq_ne
      (div_nonneg (ht_star_pos.trans ht_gt).le hα_pos.le)).1 (by simpa using hmemK)
    exact ((div_le_iff₀ hα_pos).1 hdiv_le).trans_eq (mul_comm _ _)
  have htv_lt_sK : t_v < sK := by
    have hpos : 0 < (1 - lamC') * (2 * ε / γ) := mul_pos h1mlc (div_pos (by linarith) hγ0)
    nlinarith
  have hp_v_int : p_v ∈ interior (K : Set _) := by
    have := (add_smul_mem_interior_iff_lt_rayExit hK.zero_mem_interior hq_ne
      (ht_star_pos.trans ht_gt).le).2 htv_lt_sK
    simpa [p_v] using this
  have hd_q'_pv : hilbertDist K q' p_v ≤ (1 / 2) * Real.log (2 / (γ * (1 - lamC'))) := by
    have hdiff_pos : 0 < t_v - t_star := sub_pos.2 ht_gt
    have hne_qp : q' ≠ p_v := by
      intro heq
      have hsub : (t_v - t_star) • q = 0 := by
        rw [sub_smul]; dsimp [q', p_v] at heq; rw [← heq, sub_self]
      exact (smul_eq_zero.1 hsub).elim hdiff_pos.ne' hq_ne
    have hdir_pos : p_v - q' = (t_v - t_star) • q := by dsimp [p_v, q']; rw [sub_smul]
    have hdir_neg : q' - p_v = (t_v - t_star) • (-q) := by dsimp [p_v, q']; module
    set sM : ℝ := rayExit K 0 (-q)
    have hsM_pos : 0 < sM := rayExit_pos hK.zero_mem_interior (neg_ne_zero.2 hq_ne)
    have htp_eq : rayExit K q' (p_v - q') = (sK - t_star) / (t_v - t_star) := by
      have hv_ne : p_v - q' ≠ 0 := sub_ne_zero.2 (Ne.symm hne_qp)
      apply le_antisymm
      · refine (rayExit_le_iff (interior_subset hq'_int) hv_ne).2 fun u hu hmem => ?_
        have hrew : q' + u • (p_v - q') = (t_star + u * (t_v - t_star)) • q := by
          rw [hdir_pos, smul_smul]; dsimp [q']; module
        rw [hrew] at hmem
        have ht_nn : 0 ≤ t_star + u * (t_v - t_star) := by positivity
        have hle := (add_smul_mem_iff_le_rayExit hK.zero_mem hq_ne ht_nn).1 (by simpa using hmem)
        exact (le_div_iff₀ hdiff_pos).2 (by linarith)
      · refine (add_smul_mem_iff_le_rayExit (interior_subset hq'_int) hv_ne
          (div_nonneg (by linarith) hdiff_pos.le)).1 ?_
        have hrew : q' + ((sK - t_star) / (t_v - t_star)) • (p_v - q') = sK • q := by
          rw [hdir_pos, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
          dsimp [q']; module
        rw [hrew]
        simpa using add_rayExit_smul_mem hK.zero_mem hq_ne
    have htm_eq : rayExit K q' (q' - p_v) = (sM + t_star) / (t_v - t_star) := by
      have hv_ne : q' - p_v ≠ 0 := sub_ne_zero.2 hne_qp
      apply le_antisymm
      · refine (rayExit_le_iff (interior_subset hq'_int) hv_ne).2 fun u hu hmem => ?_
        by_cases hu_le : u * (t_v - t_star) ≤ t_star
        · exact (le_div_iff₀ hdiff_pos).2 (by linarith)
        · push Not at hu_le
          have hrew : q' + u • (q' - p_v) = (u * (t_v - t_star) - t_star) • (-q) := by
            rw [hdir_neg, smul_smul]; dsimp [q']; module
          rw [hrew] at hmem
          have ht_nn : 0 ≤ u * (t_v - t_star) - t_star := by linarith
          have hle := (add_smul_mem_iff_le_rayExit hK.zero_mem (neg_ne_zero.2 hq_ne) ht_nn).1
            (by simpa using hmem)
          exact (le_div_iff₀ hdiff_pos).2 (by linarith)
      · refine (add_smul_mem_iff_le_rayExit (interior_subset hq'_int) hv_ne
          (by positivity)).1 ?_
        have hrew : q' + ((sM + t_star) / (t_v - t_star)) • (q' - p_v) = sM • (-q) := by
          rw [hdir_neg, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
          dsimp [q']; module
        rw [hrew]
        simpa using add_rayExit_smul_mem hK.zero_mem (neg_ne_zero.2 hq_ne)
    rw [hilbertDist_eq_half_log_funk hq'_int hp_v_int hne_qp, htp_eq, htm_eq]
    have hratio_eq :
        (((sM + t_star) / (t_v - t_star) + 1) / ((sM + t_star) / (t_v - t_star))) *
          (((sK - t_star) / (t_v - t_star)) / ((sK - t_star) / (t_v - t_star) - 1)) =
        ((sM + t_v) / (sM + t_star)) * ((sK - t_star) / (sK - t_v)) := by
      have h1 : 0 < sK - t_v := by linarith
      have h2 : 0 < sM + t_star := by linarith
      field_simp [hdiff_pos.ne', h1.ne', h2.ne']
      ring
    rw [hratio_eq]
    have hsK_le_norm : sK * ‖q‖ ≤ 1 / 2 := by
      have hmem := hK.subset_closedBall (by simpa using add_rayExit_smul_mem hK.zero_mem hq_ne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hsK_pos.le] at hmem
      exact hmem
    have hsM_ge_norm : γ / 2 ≤ sM * ‖q‖ := by
      have hmem : ((γ / 2) / ‖q‖) • (-q) ∈ (K : Set _) := by
        apply hK.closedBall_subset
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
          Real.norm_of_nonneg (div_nonneg (half_pos hγ0).le (norm_nonneg q)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq_ne)]
      have hle := (add_smul_mem_iff_le_rayExit hK.zero_mem (neg_ne_zero.2 hq_ne)
        (div_nonneg (half_pos hγ0).le (norm_nonneg q))).1 (by simpa using hmem)
      exact (div_le_iff₀ (norm_pos_iff.2 hq_ne)).1 hle
    have hsK_le_sM : sK ≤ sM / γ := by
      have hqnorm_pos : 0 < ‖q‖ := norm_pos_iff.2 hq_ne
      have h1 : γ * (sK * ‖q‖) ≤ sM * ‖q‖ := by nlinarith
      have h2 : γ * sK ≤ sM := le_of_mul_le_mul_right (by linarith) hqnorm_pos
      exact (le_div_iff₀ hγ0).2 (by linarith)
    have hfac1 : (sM + t_v) / (sM + t_star) ≤ 2 / γ := by
      calc (sM + t_v) / (sM + t_star)
          ≤ (sM + sK) / sM := by
            calc (sM + t_v) / (sM + t_star)
                ≤ (sM + sK) / (sM + t_star) :=
                  div_le_div_of_nonneg_right (by linarith) (by linarith)
              _ ≤ (sM + sK) / sM :=
                  div_le_div_of_nonneg_left (by linarith) hsM_pos (by linarith)
        _ = 1 + sK / sM := by field_simp [hsM_pos.ne']
        _ ≤ 1 + 1 / γ := by
            have : sK / sM ≤ 1 / γ := (div_le_iff₀ hsM_pos).2 (by
              calc sK ≤ sM / γ := hsK_le_sM
                _ = 1 / γ * sM := by ring)
            linarith
        _ ≤ 2 / γ := by
            have : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).2 hγ1
            have hsum : 1 / γ + 1 / γ = 2 / γ := by ring
            linarith
    have hfac2 : (sK - t_star) / (sK - t_v) ≤ 1 / (1 - lamC') := by
      have hnum : sK - t_star = (2 * ε / γ) * sK := by dsimp [t_star, c_er]; ring
      have hden : (1 - lamC') * (2 * ε / γ) * sK ≤ sK - t_v := by linarith
      have hden_pos : 0 < (1 - lamC') * (2 * ε / γ) * sK :=
        mul_pos (mul_pos h1mlc (div_pos (by linarith) hγ0)) hsK_pos
      rw [hnum]
      calc (2 * ε / γ) * sK / (sK - t_v)
          ≤ (2 * ε / γ) * sK / ((1 - lamC') * (2 * ε / γ) * sK) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
        _ = 1 / (1 - lamC') := by field_simp [h1mlc.ne', hε0.ne', hγ0.ne', hsK_pos.ne']
    have hpos_prod : 0 < ((sM + t_v) / (sM + t_star)) * ((sK - t_star) / (sK - t_v)) :=
      mul_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
    have hprod_le : ((sM + t_v) / (sM + t_star)) * ((sK - t_star) / (sK - t_v)) ≤
        2 / (γ * (1 - lamC')) := by
      calc ((sM + t_v) / (sM + t_star)) * ((sK - t_star) / (sK - t_v))
          ≤ (2 / γ) * (1 / (1 - lamC')) :=
            mul_le_mul hfac1 hfac2 (div_nonneg (by linarith) (by linarith)) (by positivity)
        _ = 2 / (γ * (1 - lamC')) := by rw [div_mul_div_comm, mul_one]
    linarith [Real.log_le_log hpos_prod hprod_le]
  have hd_pv_v : hilbertDist K p_v v ≤ (1 / 2) * Real.log ((1 + lamC') / (1 - lamC')) := by
    have hbh := (macbeath_to_hilbert hv_int hlamC0.le hlamC1).2 hpM
    have hd := (mem_hilbertBall_iff.1 hbh).2
    rwa [hilbertDist_comm] at hd
  have htri := hilbertDist_triangle hq'_int hp_v_int hv_int
  linarith

/-- **Parametric Worst-Case Query-Time Bound** (supports both exact Macbeath ellipsoids and
constructively rounded `2√d`-ellipsoids): for any `q : EuclideanSpace ℝ (Fin d)`,
`apmSearch E_cov X 0 q root` runs in `O_{d,γ,κ,lamP',lamC'}(1 + log (1 / ε))` iterations. -/
theorem apm_query_time_parametric {d : ℕ} {γ κ lamP' lamC' c : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 1 ≤ κ)
    (hlamP0 : 0 < lamP') (hlamC0 : 0 < lamC') (hlamC1 : lamC' < 1)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))},
      IsCanonicalForm γ K → 0 < ε → 2 * ε < γ →
      ∀ (L : EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
        {X : Finset (EuclideanSpace ℝ (Fin d))},
        (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ erosion γ ε K →
        (∀ x ∈ X, ∀ r : ℝ, 0 ≤ r →
          (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x) →
        (∀ x ∈ X, ∀ r : ℝ, 0 ≤ r →
          macbeathRegion K r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1) →
        (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
          (fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1) →
        (∀ y ∈ erosion γ ε K, ∃ w ∈ X,
          hilbertBall K y c ⊆ (fun u => w + lamC' • L w u) '' Metric.closedBall 0 1) →
        ∀ (root : { x // x ∈ X }),
          (0 : EuclideanSpace ℝ (Fin d)) ∈
            (fun u => root.1 + lamC' • L root.1 u) '' Metric.closedBall 0 1 →
          ∀ q : EuclideanSpace ℝ (Fin d),
            let E_cov := fun x => (fun u => x + lamC' • L x u) '' Metric.closedBall 0 1
            let res := apmSearch E_cov X 0 q root
            (q ∈ erosion γ ε K → res.answer = true) ∧
            (res.answer = true → q ∈ (K : Set _)) ∧
            (res.steps : ℝ) ≤ C * (1 + Real.log (1 / ε)) := by
  set R_post : ℝ := (1 / 2) * Real.log (2 / (γ * (1 - lamC'))) +
    (1 / 2) * Real.log ((1 + lamC') / (1 - lamC'))
  set k_post : ℕ := Nat.ceil (R_post / ((1 / 2) * Real.log (3 / 2)))
  set B1 : ℝ := (3 : ℝ) ^ k_post * (lamP' + 1)
  set B2 : ℝ := (3 : ℝ) ^ k_post * 2
  set N_post : ℝ := (B1 * B2 * κ / lamP') ^ d
  have hN_post_nn : 0 ≤ N_post := by dsimp [N_post, B1, B2]; positivity
  set C_const : ℝ := 3 + N_post + (1 / (2 * c)) * Real.log (1 / γ)
  set C_log : ℝ := 1 / (2 * c)
  set C : ℝ := max C_const C_log
  have hlog_inv_γ : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ0).2 hγ1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_log]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos,
    fun {ε K} hK hε0 hε L {X} hX_sub hE_sub hE_sup hX_disj hball_cov root hroot q => ?_⟩
  let E_cov := fun x => (fun u => x + lamC' • L x u) '' Metric.closedBall 0 1
  have hcomp : ∀ x, IsCompact (E_cov x) := fun x =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
      (continuous_const.add (continuous_const_smul lamC' |>.comp (L x).continuous))
  have hsubK : ∀ x ∈ X, E_cov x ⊆ (K : Set _) := fun x hx =>
    (hE_sub x hx lamC' hlamC0.le).trans
      (macbeathRegion_subset hlamC0.le hlamC1.le
        (erosion_subset hK.zero_mem hγ0 hε0.le hε.le (hX_sub hx)))
  have hsound : (apmSearch E_cov X 0 q root).answer = true → q ∈ (K : Set _) :=
    apmSearch_sound hcomp hsubK hroot
  have hlog_inv_ε : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [one_le_div hε0]; linarith
  by_cases hq_er : q ∈ erosion γ ε K
  · obtain ⟨hans, _, hsteps_le⟩ := apm_finger_search_parametric hK hε0 hε hc hcomp hball_cov
      (zero_mem_erosion hK.zero_mem) hq_er hroot
    have hrad := (mem_hilbertBall_iff.1 ((hilbert_radius hK hε0 hε.le).1 hq_er)).2
    have hlog_split : Real.log (1 / (ε * γ)) = Real.log (1 / γ) + Real.log (1 / ε) := by
      have : 1 / (ε * γ) = (1 / γ) * (1 / ε) := by field_simp [hε0.ne', hγ0.ne']
      rw [this, Real.log_mul (by positivity) (by positivity)]
    refine ⟨fun _ => hans, hsound, ?_⟩
    calc ((apmSearch E_cov X 0 q root).steps : ℝ)
        ≤ 2 + hilbertDist K 0 q / c := hsteps_le
      _ ≤ 2 + ((1 / 2) * Real.log (1 / (ε * γ))) / c := by gcongr
      _ = 2 + (1 / (2 * c)) * Real.log (1 / γ) + (1 / (2 * c)) * Real.log (1 / ε) := by
          rw [hlog_split]; ring
      _ ≤ C_const + C_log * Real.log (1 / ε) := by dsimp [C_const, C_log]; linarith
      _ ≤ C * (1 + Real.log (1 / ε)) := by
          have h1 : C_const ≤ C := le_max_left _ _
          have h2 : C_log ≤ C := le_max_right _ _
          nlinarith
  · refine ⟨fun h => absurd h hq_er, hsound, ?_⟩
    have hq_ne : q ≠ 0 := fun h0 => hq_er (h0 ▸ zero_mem_erosion hK.zero_mem)
    set sK : ℝ := rayExit K 0 q
    have hsK_pos : 0 < sK := rayExit_pos hK.zero_mem_interior hq_ne
    set c_er : ℝ := 1 - 2 * ε / γ
    have hc_er_pos : 0 < c_er := by dsimp [c_er]; rw [sub_pos, div_lt_one hγ0]; exact hε
    set t_star : ℝ := c_er * sK
    have ht_star_pos : 0 < t_star := mul_pos hc_er_pos hsK_pos
    have ht_star_lt1 : t_star < 1 := by
      by_contra hge
      push Not at hge
      have h1_le : c_er⁻¹ ≤ sK := (inv_le_iff_one_le_mul₀' hc_er_pos).2 hge
      have hmemK : c_er⁻¹ • q ∈ (K : Set _) := by
        have := (add_smul_mem_iff_le_rayExit hK.zero_mem hq_ne
          (inv_nonneg.2 hc_er_pos.le)).2 h1_le
        simpa using this
      exact hq_er (mem_erosion_iff.2 ⟨c_er⁻¹ • q, hmemK,
        by rw [smul_smul, mul_inv_cancel₀ hc_er_pos.ne', one_smul]⟩)
    set q' : EuclideanSpace ℝ (Fin d) := t_star • q
    have hq'_er : q' ∈ erosion γ ε K := by
      refine mem_erosion_iff.2 ⟨sK • q, ?_, by dsimp [q', t_star]; rw [smul_smul]⟩
      simpa using add_rayExit_smul_mem hK.zero_mem hq_ne
    have hq'_int : q' ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hq'_er
    obtain ⟨hsteps, hnodup, hhead, hlast, hall, hpair, hchain, _, _⟩ :=
      apmSearch_nodup_and_final hcomp hroot
    set res := apmSearch E_cov X 0 q root
    let pre := res.visited.filter (fun v => decide (ellExit E_cov 0 q v.1 ≤ t_star))
    let post := res.visited.filter (fun v => decide (t_star < ellExit E_cov 0 q v.1))
    have hlen_split : res.visited.length = pre.length + post.length := by
      have hsum : ∀ (m : List { x // x ∈ X }),
          m.length = (m.filter (fun v => decide (ellExit E_cov 0 q v.1 ≤ t_star))).length +
            (m.filter (fun v => decide (t_star < ellExit E_cov 0 q v.1))).length := by
        intro m
        induction m with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.filter_cons]
          by_cases h : ellExit E_cov 0 q x.1 ≤ t_star
          · have hnot : ¬ t_star < ellExit E_cov 0 q x.1 := not_lt.2 h
            simp [h, hnot]; omega
          · have hlt : t_star < ellExit E_cov 0 q x.1 := lt_of_not_ge h
            simp [h, hlt]; omega
      exact hsum res.visited
    have hsplit_append : res.visited = pre ++ post := by
      have haux : ∀ (m : List { x // x ∈ X }),
          m.Pairwise (fun u v => ellExit E_cov 0 q u.1 < ellExit E_cov 0 q v.1) →
          m = m.filter (fun v => decide (ellExit E_cov 0 q v.1 ≤ t_star)) ++
            m.filter (fun v => decide (t_star < ellExit E_cov 0 q v.1)) := by
        intro m
        induction m with
        | nil => simp
        | cons x xs ih =>
          intro hp
          obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.1 hp
          simp only [List.filter_cons]
          by_cases h : ellExit E_cov 0 q x.1 ≤ t_star
          · have hnot : ¬ t_star < ellExit E_cov 0 q x.1 := not_lt.2 h
            simp only [decide_eq_true_eq, h, ↓reduceIte, hnot, List.cons_append]
            exact congrArg (List.cons x) (ih hxs)
          · have hlt : t_star < ellExit E_cov 0 q x.1 := lt_of_not_ge h
            have hall_gt : ∀ y ∈ xs, t_star < ellExit E_cov 0 q y.1 := fun y hy =>
              hlt.trans (hx_lt y hy)
            have hf1 : xs.filter (fun v => decide (ellExit E_cov 0 q v.1 ≤ t_star)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; simp [not_le.2 (hall_gt y hy)]
            have hf2 : xs.filter (fun v => decide (t_star < ellExit E_cov 0 q v.1)) = xs := by
              rw [List.filter_eq_self]
              intro y hy; simp [hall_gt y hy]
            simp [h, hlt, hf1, hf2]
      exact haux res.visited hpair
    have hpre_bound : (pre.length : ℝ) ≤ 2 + hilbertDist K 0 q' / c := by
      rcases Nat.eq_zero_or_pos pre.length with hp0 | hp_pos
      · rw [hp0]; push_cast
        have := div_nonneg (hilbertDist_nonneg hK.zero_mem_interior hq'_int) hc.le
        linarith
      · have hpre_ne : pre ≠ [] := List.ne_nil_of_length_pos hp_pos
        have hpre_chain_raw : pre.IsChain (fun u v =>
            q ∉ E_cov u.1 ∧
            rayPoint 0 q (ellExit E_cov 0 q u.1) ∈ E_cov v.1 ∧
            ellExit E_cov 0 q u.1 < ellExit E_cov 0 q v.1 ∧
            ∀ w : { x // x ∈ X },
              rayPoint 0 q (ellExit E_cov 0 q u.1) ∈ E_cov w.1 →
              ellExit E_cov 0 q w.1 ≤ ellExit E_cov 0 q v.1) := by
          rw [hsplit_append] at hchain
          exact hchain.left_of_append
        have hray_rescale : ∀ t : ℝ, rayPoint 0 q t = rayPoint 0 q' (t / t_star) := fun t => by
          rw [rayPoint_zero_left, rayPoint_zero_left]
          dsimp [q']; rw [smul_smul, div_mul_cancel₀ _ ht_star_pos.ne']
        have hpre_icc : ∀ v ∈ pre, ellExit E_cov 0 q v.1 / t_star ∈ Set.Icc (0 : ℝ) 1 := by
          intro v hv
          have hv_f := List.mem_filter.1 hv
          obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hall v hv_f.1
          obtain ⟨ht0_le, _, _⟩ := ellExit_mem_Icc (hcomp v.1) ht00 ht01 ht0_mem
          have hle_ts : ellExit E_cov 0 q v.1 ≤ t_star := of_decide_eq_true hv_f.2
          exact ⟨div_nonneg (ht00.trans ht0_le) ht_star_pos.le,
            (div_le_one ht_star_pos).2 hle_ts⟩
        set pre' := pre.dropLast
        have hlen_pre' : pre.length = pre'.length + 1 := by
          simp [pre', List.length_dropLast, Nat.sub_add_cancel (List.length_pos_of_ne_nil hpre_ne)]
        rcases Nat.eq_zero_or_pos pre'.length with h0 | hpos'
        · rw [hlen_pre', h0]; push_cast
          have := div_nonneg (hilbertDist_nonneg hK.zero_mem_interior hq'_int) hc.le
          linarith
        · have hpre'_ne : pre' ≠ [] := List.ne_nil_of_length_pos hpos'
          obtain ⟨a, ha_head⟩ := Option.ne_none_iff_exists'.1
            (List.head?_eq_none_iff.not.2 hpre'_ne)
          obtain ⟨b, hb_last⟩ := Option.ne_none_iff_exists'.1
            (List.getLast?_eq_none_iff.not.2 hpre'_ne)
          have hpre'_sub : ∀ v ∈ pre', v ∈ pre := fun v hv => List.dropLast_subset _ hv
          have hpre'_lt : ∀ v ∈ pre', ellExit E_cov 0 q v.1 < t_star := by
            have haux : ∀ (m : List { x // x ∈ X }),
                (∀ v ∈ m, ellExit E_cov 0 q v.1 ≤ t_star) →
                m.IsChain (fun u v => ellExit E_cov 0 q u.1 < ellExit E_cov 0 q v.1) →
                ∀ v ∈ m.dropLast, ellExit E_cov 0 q v.1 < t_star := by
              intro m
              induction m with
              | nil => simp
              | cons x xs ih =>
                cases xs with
                | nil => simp
                | cons y ys =>
                  intro hle hch v hv
                  have hc2 := List.isChain_cons_cons.1 hch
                  rw [List.dropLast_cons_of_ne_nil (by simp)] at hv
                  rcases List.mem_cons.1 hv with rfl | hv'
                  · exact hc2.1.trans_le
                      (hle y (List.mem_cons_of_mem v (List.mem_cons_self ..)))
                  · exact ih (fun z hz => hle z (List.mem_cons_of_mem x hz)) hc2.2 v hv'
            exact haux pre (fun v hv => of_decide_eq_true (List.mem_filter.1 hv).2)
              (hpre_chain_raw.imp fun _ _ h => h.2.2.1)
          have hpre'_chain : pre'.IsChain (fun u v =>
              ellExit E_cov 0 q u.1 / t_star ≤ ellExit E_cov 0 q v.1 / t_star ∧
                c ≤ hilbertDist K (rayPoint 0 q' (ellExit E_cov 0 q u.1 / t_star))
                  (rayPoint 0 q' (ellExit E_cov 0 q v.1 / t_star))) := by
            have haux : ∀ (m : List { x // x ∈ X }),
                (∀ v ∈ m, v ∈ pre') →
                m.IsChain (fun u v =>
                  q ∉ E_cov u.1 ∧
                  rayPoint 0 q (ellExit E_cov 0 q u.1) ∈ E_cov v.1 ∧
                  ellExit E_cov 0 q u.1 < ellExit E_cov 0 q v.1 ∧
                  ∀ w : { x // x ∈ X },
                    rayPoint 0 q (ellExit E_cov 0 q u.1) ∈ E_cov w.1 →
                    ellExit E_cov 0 q w.1 ≤ ellExit E_cov 0 q v.1) →
                m.IsChain (fun u v =>
                  ellExit E_cov 0 q u.1 / t_star ≤ ellExit E_cov 0 q v.1 / t_star ∧
                    c ≤ hilbertDist K (rayPoint 0 q' (ellExit E_cov 0 q u.1 / t_star))
                      (rayPoint 0 q' (ellExit E_cov 0 q v.1 / t_star))) := by
              intro m
              induction m with
              | nil => intro _ _; exact List.isChain_nil
              | cons x xs ih =>
                cases xs with
                | nil => intro _ _; exact List.isChain_singleton x
                | cons y ys =>
                  intro hsub hch
                  have hc2 := List.isChain_cons_cons.1 hch
                  have hx_p' : x ∈ pre' := hsub x (List.mem_cons_self ..)
                  have hy_p' : y ∈ pre' :=
                    hsub y (List.mem_cons_of_mem x (List.mem_cons_self ..))
                  have hx_icc := hpre_icc x (hpre'_sub x hx_p')
                  have hx_lt1 : ellExit E_cov 0 q x.1 / t_star < 1 :=
                    (div_lt_one ht_star_pos).2 (hpre'_lt x hx_p')
                  have hy_lt1 : ellExit E_cov 0 q y.1 / t_star < 1 :=
                    (div_lt_one ht_star_pos).2 (hpre'_lt y hy_p')
                  have hpe_er :
                      rayPoint 0 q' (ellExit E_cov 0 q x.1 / t_star) ∈ erosion γ ε K :=
                    rayPoint_mem_convex (convex_erosion γ ε K) (zero_mem_erosion hK.zero_mem)
                      hq'_er hx_icc.1 hx_icc.2
                  obtain ⟨w, hwX, hball⟩ := hball_cov _ hpe_er
                  have hpe_in_w : rayPoint 0 q (ellExit E_cov 0 q x.1) ∈ E_cov w := by
                    rw [hray_rescale]
                    exact hball (mem_hilbertBall_iff.2
                      ⟨erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hpe_er,
                        by rw [hilbertDist_self]; exact hc.le⟩)
                  have hw_le_q : ellExit E_cov 0 q w ≤ ellExit E_cov 0 q y.1 :=
                    hc2.1.2.2.2 ⟨w, hwX⟩ hpe_in_w
                  have hw_le_q' : ellExit E_cov 0 q' w ≤ ellExit E_cov 0 q y.1 / t_star := by
                    apply ellExit_le_of_forall
                    · exact ⟨ellExit E_cov 0 q x.1 / t_star, hx_icc, by rwa [← hray_rescale]⟩
                    · rintro s ⟨hs0, hs1⟩ hsmem
                      have hts_mem : rayPoint 0 q (s * t_star) ∈ E_cov w := by
                        rw [hray_rescale, mul_div_cancel_right₀ _ ht_star_pos.ne']; exact hsmem
                      have hts_le1 : s * t_star ≤ 1 := by nlinarith
                      have hle := le_ellExit_of_mem (mul_nonneg hs0 ht_star_pos.le) hts_le1 hts_mem
                      exact (le_div_iff₀ ht_star_pos).2 (hle.trans hw_le_q)
                  have hc_step := (hilbert_progress_of_ball_subset hK.zero_mem_interior hq'_int
                    hx_icc.1 hx_lt1 hc hball).2 (ellExit E_cov 0 q y.1 / t_star)
                    (div_le_div_of_nonneg_right hc2.1.2.2.1.le ht_star_pos.le) hy_lt1 hw_le_q'
                  exact List.isChain_cons_cons.2
                    ⟨⟨div_le_div_of_nonneg_right hc2.1.2.2.1.le ht_star_pos.le, hc_step⟩,
                      ih (fun v hv => hsub v (List.mem_cons_of_mem x hv)) hc2.2⟩
            exact haux pre' (fun _ hv => hv) hpre_chain_raw.dropLast
          have htele := list_chain_hilbert_lower hK.zero_mem_interior hq'_int
            (fun v : { x // x ∈ X } => ellExit E_cov 0 q v.1 / t_star)
            pre' a b ha_head hb_last (fun v hv => hpre_icc v (hpre'_sub v hv)) hpre'_chain
          have ha_mem := List.mem_of_head? ha_head
          have hb_mem := List.mem_of_getLast? hb_last
          have hab_le : ellExit E_cov 0 q a.1 / t_star ≤ ellExit E_cov 0 q b.1 / t_star := by
            have htr : IsTrans { x // x ∈ X }
                (fun u v => ellExit E_cov 0 q u.1 / t_star ≤ ellExit E_cov 0 q v.1 / t_star) :=
              ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
            have hp2 := List.isChain_iff_pairwise.1 (hpre'_chain.imp fun _ _ h => h.1)
            rcases List.exists_cons_of_ne_nil hpre'_ne with ⟨x, xs, hcons⟩
            rw [hcons] at ha_head hp2 hb_mem
            have hxa : x = a := Option.some.inj ha_head
            subst hxa
            rcases List.mem_cons.1 hb_mem with rfl | hxs
            · exact le_rfl
            · exact (List.pairwise_cons.1 hp2).1 b hxs
          have hdist_le := hilbertDist_rayPoint_le hK.zero_mem_interior hq'_int
            (hpre_icc a (hpre'_sub a ha_mem)).1 hab_le (hpre_icc b (hpre'_sub b hb_mem)).2
          have hdiv_le : (pre'.length : ℝ) - 1 ≤ hilbertDist K 0 q' / c :=
            (le_div_iff₀ hc).2 (htele.trans hdist_le)
          rw [hlen_pre']; push_cast; linarith
    have hpost_bound : (post.length : ℝ) ≤ N_post := by
      have hpost_nodup : post.Nodup := hnodup.filter _
      let F : Finset (EuclideanSpace ℝ (Fin d)) := (post.map Subtype.val).toFinset
      have hF_card : F.card = post.length := by
        have hmap_nodup : (post.map Subtype.val).Nodup :=
          hpost_nodup.map Subtype.val_injective
        rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
      have hF_sub_X : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ (X : Set _) := by
        intro x hx
        rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨v, _, rfl⟩
        exact v.2
      have hF_ball : ∀ x ∈ F, x ∈ hilbertBall K q' R_post := by
        intro x hx
        rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨v, hv_post, rfl⟩
        have hv_f := List.mem_filter.1 hv_post
        have hv_gt : t_star < ellExit E_cov 0 q v.1 := of_decide_eq_true hv_f.2
        obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hall v hv_f.1
        obtain ⟨_, _, hpe_mem⟩ := ellExit_mem_Icc (hcomp v.1) ht00 ht01 ht0_mem
        have hv_int : v.1 ∈ interior (K : Set _) :=
          erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε (hX_sub v.2)
        have hpM : ellExit E_cov 0 q v.1 • q ∈ macbeathRegion K lamC' v.1 := by
          rw [← rayPoint_zero_left]
          exact hE_sub v.1 v.2 lamC' hlamC0.le hpe_mem
        exact mem_hilbertBall_iff.2 ⟨hv_int,
          hilbertDist_post_vertex_le hK hγ0 hγ1 hε0 hε hlamC0 hlamC1 hq_ne (hX_sub v.2) hv_gt hpM⟩
      have hcard_le := card_centers_in_hilbertBall_le hκ hlamP0 L hq'_int
        (fun x hx => erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε
          (hX_sub (hF_sub_X hx)))
        (fun x hx => hE_sub x (hF_sub_X hx))
        (fun x hx => hE_sup x (hF_sub_X hx))
        (hX_disj.subset hF_sub_X) hF_ball
      rwa [hF_card] at hcard_le
    have hrad := (mem_hilbertBall_iff.1 ((hilbert_radius hK hε0 hε.le).1 hq'_er)).2
    have hlog_split : Real.log (1 / (ε * γ)) = Real.log (1 / γ) + Real.log (1 / ε) := by
      have : 1 / (ε * γ) = (1 / γ) * (1 / ε) := by field_simp [hε0.ne', hγ0.ne']
      rw [this, Real.log_mul (by positivity) (by positivity)]
    rw [hsteps, hlen_split]
    push_cast
    calc (pre.length : ℝ) + (post.length : ℝ)
        ≤ (2 + hilbertDist K 0 q' / c) + N_post := add_le_add hpre_bound hpost_bound
      _ ≤ (2 + ((1 / 2) * Real.log (1 / (ε * γ))) / c) + N_post := by gcongr
      _ = 2 + N_post + (1 / (2 * c)) * Real.log (1 / γ) + (1 / (2 * c)) * Real.log (1 / ε) := by
          rw [hlog_split]; ring
      _ ≤ C_const + C_log * Real.log (1 / ε) := by dsimp [C_const, C_log]; linarith
      _ ≤ C * (1 + Real.log (1 / ε)) := by
          have h1 : C_const ≤ C := le_max_left _ _
          have h2 : C_log ≤ C := le_max_right _ _
          nlinarith

/-- **Lemma 4.3 (`apm-query-time.lem`, Worst-Case Query Time)**:
For every dimension `d ≥ 1` and `γ ∈ (0, 1]`, there exists `C > 0` depending only on `d` and `γ`
such that for any `γ`-canonical convex body `K ⊆ ℝᵈ`, `0 < ε < γ / 2`, maximal Delone set
`X_ε ⊆ K_ε`, root `root ∈ X_ε` with `0 ∈ E'(root)`, and arbitrary query point `q ∈ ℝᵈ`,
the ray-shooting APM search answers `ε`-APM queries validly (`q ∈ K_ε → true`, `true → q ∈ K`)
in total graph-inspection work `≤ C * (1 + log (1 / ε))`. -/
theorem apm_query_time {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))},
      IsCanonicalForm γ K → 0 < ε → 2 * ε < γ →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))},
        IsMaximalDeloneSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ [DecidableRel (exactAPMGraph K X).Adj]
          (root : { x // x ∈ X }),
          (0 : EuclideanSpace ℝ (Fin d)) ∈ macbeathCoveringEllipsoid K root.1 →
          ∀ q : EuclideanSpace ℝ (Fin d),
            let res := apmSearchExact K X 0 q root
            (q ∈ erosion γ ε K → res.answer = true) ∧
            (res.answer = true → q ∈ (K : Set _)) ∧
            ((res.steps * ((exactAPMGraph K X).maxDegree + 1) : ℕ) : ℝ) ≤
              C * (1 + Real.log (1 / ε)) := by
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd_pos : 0 < Real.sqrt d := by linarith
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  set c : ℝ := (1 / 2) * Real.log (1 + lambdaP d / Real.sqrt d)
  have hc_pos : 0 < c := by
    dsimp [c]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith [div_pos hlp_pos hsd_pos]))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := apm_query_time_parametric hγ0 hγ1 hsd_ge1 hlp_pos
    (by norm_num : (0 : ℝ) < lambdaC) (by norm_num : lambdaC < 1) hc_pos
  set D : ℝ := (24 * (d : ℝ)) ^ (2 * d) + 1
  refine ⟨C₀ * D, by dsimp [D]; positivity, fun {ε K} hK hε0 hε {X} hX _ root hroot q => ?_⟩
  classical
  let L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := fun x =>
    if hx : x ∈ interior (K : Set _) then (exists_macbeath_john_equiv hx).choose
    else ContinuousLinearEquiv.refl ℝ _
  have hX_int : ∀ x ∈ X, x ∈ interior (K : Set _) := fun x hx =>
    erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε (hX.subset_erosion hx)
  have hL_eq : ∀ x ∈ X, ∀ r : ℝ,
      macbeathEllipsoid K r x = (fun u => x + r • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r
    have hx_int := hX_int x hx
    simpa [L, hx_int] using (exists_macbeath_john_equiv hx_int).choose_spec.1 r
  have hpc := packing_covering hd hK hε0 hε hX
  have hball_cov : ∀ y ∈ erosion γ ε K, ∃ w ∈ X,
      hilbertBall K y c ⊆ (fun u => w + lambdaC • L w u) '' Metric.closedBall 0 1 := by
    intro y hy
    obtain ⟨w, hwX, hsub⟩ := hpc.2.1 y hy
    have hy_int := erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hy
    have hbh := (macbeath_ellipsoid_to_hilbert hy_int hlp_pos.le (lambdaP_lt_one hd)).1
    exact ⟨w, hwX, by rw [← hL_eq w hwX lambdaC]; exact hbh.trans hsub⟩
  have hroot' : (0 : EuclideanSpace ℝ (Fin d)) ∈
      (fun u => root.1 + lambdaC • L root.1 u) '' Metric.closedBall 0 1 := by
    rwa [← hL_eq root.1 root.2 lambdaC]
  obtain ⟨hcomp_q, hsound_q, hsteps_q⟩ := hC₀ hK hε0 hε L hX.subset_erosion
    (fun x hx r _ => by rw [← hL_eq x hx r]; exact macbeathEllipsoid_subset_macbeathRegion r x)
    (fun x hx r _ => by
      rw [← hL_eq x hx (r * Real.sqrt d)]
      exact macbeathRegion_subset_macbeathEllipsoid_sqrt r (hX_int x hx))
    (fun x hx y hy hxy => by
      dsimp only [Function.onFun]
      rw [← hL_eq x hx (lambdaP d), ← hL_eq y hy (lambdaP d)]
      exact hX.pairwiseDisjoint hx hy hxy)
    hball_cov root hroot' q
  have hsearch_eq : apmSearchExact K X 0 q root =
      apmSearch (fun x => (fun u => x + lambdaC • L x u) '' Metric.closedBall 0 1) X 0 q root :=
    apmSearch_congr (fun x hx => hL_eq x hx lambdaC)
  rw [hsearch_eq]
  have hmaxdeg_le : ((exactAPMGraph K X).maxDegree : ℝ) ≤ (24 * (d : ℝ)) ^ (2 * d) := by
    have : Nonempty { x // x ∈ X } := ⟨root⟩
    obtain ⟨u, hu⟩ := (exactAPMGraph K X).exists_maximal_degree_vertex
    rw [hu]
    exact apm_overlap_bound hd hK hε0 hε hX.toIsPackingEllipsoidSet u
  have hD_le : ((exactAPMGraph K X).maxDegree : ℝ) + 1 ≤ D := by dsimp [D]; linarith
  refine ⟨hcomp_q, hsound_q, ?_⟩
  push_cast
  have hlog_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε0).2 (by linarith [hK.γ_le_one]))
  calc ((apmSearch (fun x => (fun u => x + lambdaC • L x u) '' Metric.closedBall 0 1)
          X 0 q root).steps : ℝ) * (((exactAPMGraph K X).maxDegree : ℝ) + 1)
      ≤ (C₀ * (1 + Real.log (1 / ε))) * D :=
        mul_le_mul hsteps_q hD_le (by positivity) (by positivity)
    _ = (C₀ * D) * (1 + Real.log (1 / ε)) := by ring

/-! ### Lemma 4.4 (`apm-space-bound.lem`): Storage Complexity -/

/-- **Lemma 4.4 (`apm-space-bound.lem`, Storage Bound, `d ≥ 2`)**:
For every dimension `d ≥ 2` and `γ ∈ (0, 1]`, there exists `C > 0` depending only on `d` and `γ`
such that for any `γ`-canonical convex body `K ⊆ ℝᵈ`, `0 < ε < γ / 2`, and finite packing set
`X ⊆ K_ε`, the storage size of `G_ε(K)` is at most `C * (1 / ε)^{(d - 1) / 2}`.
(Dimension `d ≥ 2` is sharp by `size_bound_false_dim_one` in `Delone.lean`; for `d = 1`,
`apm_space_bound_dim_one` below gives `O(1 + log (1 / ε))`.) -/
theorem apm_space_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))},
      IsCanonicalForm γ K → 0 < ε → 2 * ε < γ →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))},
        IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ [DecidableRel (exactAPMGraph K X).Adj],
          (apmStorageSize (exactAPMGraph K X) : ℝ) ≤ C * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := delone_size_bound hd hγ0 hγ1
  set W : ℝ := (d : ℝ) + (d : ℝ) * (d : ℝ) + (24 * (d : ℝ)) ^ (2 * d)
  have hW_pos : 0 < W := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    dsimp [W]; positivity
  refine ⟨C₀ * W, mul_pos hC₀_pos hW_pos, fun {ε K} hK hε0 hε {X} hX _ => ?_⟩
  have hsum_le : (apmStorageSize (exactAPMGraph K X) : ℝ) ≤ (X.card : ℝ) * W := by
    unfold apmStorageSize
    push_cast
    calc ∑ v : { x // x ∈ X },
            ((d : ℝ) + (d : ℝ) * (d : ℝ) + ((exactAPMGraph K X).degree v : ℝ))
        ≤ ∑ _ : { x // x ∈ X }, W := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hd_v := apm_overlap_bound (by omega) hK hε0 hε hX v
          dsimp [W]; linarith
      _ = (X.card : ℝ) * W := by simp [Finset.sum_const]
  calc (apmStorageSize (exactAPMGraph K X) : ℝ)
      ≤ (X.card : ℝ) * W := hsum_le
    _ ≤ (C₀ * (1 / ε) ^ (((d : ℝ) - 1) / 2)) * W :=
        mul_le_mul_of_nonneg_right (hC₀ K hK ε hε0 hε X hX) hW_pos.le
    _ = (C₀ * W) * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by ring

/-- **1D Storage Bound (`d = 1`)**: for `d = 1` and `γ ∈ (0, 1]`, the storage size of `G_ε(K)`
is `O_γ(1 + log (1 / ε))`. -/
theorem apm_space_bound_dim_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin 1))},
      IsCanonicalForm γ K → 0 < ε → 2 * ε < γ →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin 1))},
        IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin 1))) →
        ∀ [DecidableRel (exactAPMGraph K X).Adj],
          (apmStorageSize (exactAPMGraph K X) : ℝ) ≤ C * (1 + Real.log (1 / ε)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := delone_size_bound_dim_one hγ0 hγ1
  set W : ℝ := 2 + 24 ^ 2
  refine ⟨C₀ * W, by dsimp [W]; positivity, fun {ε K} hK hε0 hε {X} hX _ => ?_⟩
  have hsum_le : (apmStorageSize (exactAPMGraph K X) : ℝ) ≤ (X.card : ℝ) * W := by
    unfold apmStorageSize
    push_cast
    calc ∑ v : { x // x ∈ X }, (2 + ((exactAPMGraph K X).degree v : ℝ))
        ≤ ∑ _ : { x // x ∈ X }, W := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hd_v := apm_overlap_bound (d := 1) le_rfl hK hε0 hε hX v
          norm_num at hd_v
          have hd_r : ((exactAPMGraph K X).degree v : ℝ) ≤ 576 := by exact_mod_cast hd_v
          dsimp [W]; linarith
      _ = (X.card : ℝ) * W := by simp [Finset.sum_const]
  calc (apmStorageSize (exactAPMGraph K X) : ℝ)
      ≤ (X.card : ℝ) * W := hsum_le
    _ ≤ (C₀ * (1 + Real.log (1 / ε))) * W :=
        mul_le_mul_of_nonneg_right (hC₀ K hK ε hε0 hε X hX) (by dsimp [W]; positivity)
    _ = (C₀ * W) * (1 + Real.log (1 / ε)) := by ring

end Papers.arxiv_2607_28885
