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

public import Papers.arxiv_2607_28885.VolumeEntropy
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.List.Nodup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-!
# APM Intersection Graph, Overlap Bound, and Finger Search (Lemmas 4.1–4.2)

This module formalizes the APM intersection graph, overlap degree bound, and finger-search
procedure from Section 4 of Abdelkader and Mount, *"Convex Approximation and the Hilbert Geometry"*
(`arXiv:2607.28885`):

- `apmGraph` and `exactAPMGraph`: the intersection graph `G_ε(K)` on a finite Delone set `X_ε`
  whose edges connect distinct centers with intersecting covering ellipsoids `E'(x) ∩ E'(y) ≠ ∅`.
- **Lemma 4.1 (`apm_overlap_bound`, `apm-overlap-bound.lem`)**: `G_ε(K)` has constant maximum
  degree `≤ (24 d)^{2d}` (with a parametric version `apm_overlap_bound_approx` for `κ`-approximate
  ellipsoids).
- `apmSearch` and `apmSearchExact`: the concrete ray-shooting search algorithm walking along
  `(1 - t) • p + t • q` via greedily maximizing the ray exit parameter among neighbors, together
  with soundness and completeness proofs (`apmSearch_sound`, `apm_finger_search_parametric`).
- **Lemma 4.2 (`apm_finger_search`, `apm-finger-search.lem`)**: finger-search runtime
  `O_d(1 + d_K(p, q))` for any `p, q ∈ K_ε` starting at a covering ellipsoid containing `p`.

## Main definitions

* `Papers.arxiv_2607_28885.apmGraph`
* `Papers.arxiv_2607_28885.exactAPMGraph`
* `Papers.arxiv_2607_28885.APMSearchResult`
* `Papers.arxiv_2607_28885.apmSearch`
* `Papers.arxiv_2607_28885.apmSearchExact`

## Main results

* `Papers.arxiv_2607_28885.apm_overlap_bound_approx`
* `Papers.arxiv_2607_28885.apm_overlap_bound`
* `Papers.arxiv_2607_28885.apmSearch_sound`
* `Papers.arxiv_2607_28885.apm_finger_search_parametric`
* `Papers.arxiv_2607_28885.apm_finger_search`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal

/-! ### APM Intersection Graph and Storage Size -/

/-- The APM intersection graph on a finite vertex set `X` with covering ellipsoids `E_cov`:
distinct vertices `u, v ∈ X` are adjacent iff `E_cov u ∩ E_cov v` is nonempty. -/
def apmGraph {d : ℕ} (E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : SimpleGraph { x // x ∈ X } where
  Adj u v := u ≠ v ∧ (E_cov u.1 ∩ E_cov v.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by have h2 := h.2; rwa [Set.inter_comm] at h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `apmGraph`. -/
theorem apmGraph_adj_iff {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {u v : { x // x ∈ X }} :
    (apmGraph E_cov X).Adj u v ↔ u ≠ v ∧ (E_cov u.1 ∩ E_cov v.1).Nonempty := Iff.rfl

/-- The exact Macbeath APM graph `G_ε(K)` using covering ellipsoids `E'(x) = E^{λ_c}_K(x)`. -/
noncomputable abbrev exactAPMGraph {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : SimpleGraph { x // x ∈ X } :=
  apmGraph (macbeathCoveringEllipsoid K) X

/-! ### Helper Volume Scaling Lemma for Affine Ellipsoids -/

theorem volume_affine_ellipsoid_scale {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume ((fun u => x + r • L u) '' Metric.closedBall 0 1) =
      ENNReal.ofReal (r ^ d) * volume ((fun u => x + L u) '' Metric.closedBall 0 1) := by
  have htrans (s : Set (EuclideanSpace ℝ (Fin d))) :
      volume ((fun v => x + v) '' s) = volume s := by
    have hpre : (fun v => x + v) '' s = (fun v => -x + v) ⁻¹' s := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hy; exact ⟨-x + y, hy, by abel_nf⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have h1 : (fun u => x + r • L u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (r • (L '' Metric.closedBall 0 1)) := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨r • L u, ⟨L u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have h2 : (fun u => x + L u) '' Metric.closedBall 0 1 =
      (fun v => x + v) '' (L '' Metric.closedBall 0 1) := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨L u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [h1, h2, htrans, htrans, Measure.addHaar_smul_of_nonneg volume hr,
    finrank_euclideanSpace_fin]

private theorem volume_affine_ellipsoid_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume ((fun u => x + r • L u) '' Metric.closedBall 0 1) ≠ 0 := by
  rw [volume_affine_ellipsoid_scale x L hr.le]
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    have hmul : LinearMap.det L.toLinearEquiv.toLinearMap *
        LinearMap.det L.symm.toLinearEquiv.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : L.toLinearEquiv.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap = LinearMap.id := by
        ext u; simp
      rw [this, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have hbase : volume ((fun u => x + L u) '' Metric.closedBall 0 1) ≠ 0 := by
    have hpre : (fun u => x + L u) '' Metric.closedBall 0 1 =
        (fun v => -x + v) ⁻¹' (L.toLinearEquiv.toLinearMap '' Metric.closedBall 0 1) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp⟩
      · rintro ⟨u, hu, heq⟩
        exact ⟨u, hu, by change x + L u = y; dsimp at heq; rw [heq]; abel_nf⟩
    rw [hpre, MeasureTheory.measure_preimage_add, Measure.addHaar_image_linearMap]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 hdet)).ne'
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' hbase

private theorem volume_affine_ellipsoid_ne_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume ((fun u => x + r • L u) '' Metric.closedBall 0 1) ≠ ⊤ :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
    (continuous_const.add (continuous_const_smul r |>.comp L.continuous))).measure_lt_top.ne

/-! ### Lemma 4.1 (`apm-overlap-bound.lem`): Bounded Maximum Degree -/

/-- **Parametric Overlap Degree Bound**: for any `κ`-approximate ellipsoid family
`E_r(x) = x + r • L_x(B(0, 1))` (`E_r(x) ⊆ M^r(x) ⊆ E_{κ r}(x)`) with `0 < lamP'`, `0 < lamC' < 1`,
every vertex of the intersection graph of `{ E_{lamC'}(x) | x ∈ X }` has degree at most
`(lam0 / lamP')^{2d}` where `lam0 = ((2 + (lamP'/lamC')*(1 + lamC')) / (1 - lamC')) * κ * lamC'`. -/
theorem apm_overlap_bound_approx {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {κ lamP' lamC' : ℝ} (hκ : 1 ≤ κ) (hlamP0 : 0 < lamP') (hlamC0 : 0 < lamC')
    (hlamC1 : lamC' < 1)
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_int : ∀ x ∈ X, x ∈ interior (K : Set _))
    (hE_sub : ∀ x ∈ X, ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x)
    (hE_sup : ∀ x ∈ X, ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1)
    (hX_disj : (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1))
    [DecidableRel
      (apmGraph (fun x => (fun u => x + lamC' • L x u) '' Metric.closedBall 0 1) X).Adj] :
    let lam0 := ((2 + (lamP' / lamC') * (1 + lamC')) / (1 - lamC')) * κ * lamC'
    ∀ u : { x // x ∈ X },
      ((apmGraph (fun x => (fun u => x + lamC' • L x u) '' Metric.closedBall 0 1) X).degree u : ℝ) ≤
        (lam0 / lamP') ^ (2 * d) := by
  intro lam0 u
  let E : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun r x => (fun w => x + r • L x w) '' Metric.closedBall 0 1
  let G := apmGraph (E lamC') X
  have h1mlc : 0 < 1 - lamC' := sub_pos.2 hlamC1
  have hlam0_pos : 0 < lam0 := by dsimp [lam0]; positivity
  -- Helper: if `E lamC' a ∩ E lamC' b` is nonempty (`a, b ∈ X`), then `E lamP' b ⊆ E lam0 a`.
  have hcontain : ∀ a ∈ X, ∀ b ∈ X, (E lamC' a ∩ E lamC' b).Nonempty →
      E lamP' b ⊆ E lam0 a := by
    intro a ha b hb hinter
    have hinterM : (macbeathRegion K lamC' a ∩ macbeathRegion K lamC' b).Nonempty :=
      hinter.mono (Set.inter_subset_inter (hE_sub a ha lamC' hlamC0.le)
        (hE_sub b hb lamC' hlamC0.le))
    have hα : 0 ≤ lamP' / lamC' := div_nonneg hlamP0.le hlamC0.le
    have hexp := expansion_containment hlamC0 hlamC1 (interior_subset (hX_int a ha))
      hinterM hα
    rw [div_mul_cancel₀ _ hlamC0.ne'] at hexp
    set β₀ : ℝ := (2 + (lamP' / lamC') * (1 + lamC')) / (1 - lamC')
    have hβ₀_nn : 0 ≤ β₀ * lamC' := by dsimp [β₀]; positivity
    have h3 : macbeathRegion K (β₀ * lamC') a ⊆ E ((β₀ * lamC') * κ) a :=
      hE_sup a ha (β₀ * lamC') hβ₀_nn
    have hmul : (β₀ * lamC') * κ = lam0 := by dsimp [β₀, lam0]; ring
    rw [hmul] at h3
    exact ((hE_sub b hb lamP' hlamP0.le).trans hexp).trans h3
  set N : Finset { x // x ∈ X } := G.neighborFinset u
  have hvol_lb : ∀ v ∈ N,
      ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) * volume (E lam0 u.1) ≤ volume (E lamP' v.1) := by
    intro v hv
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).1 hv
    have hsub_vu : E lamP' v.1 ⊆ E lam0 u.1 := hcontain u.1 u.2 v.1 v.2 hadj.2
    have hsub_uv : E lamP' u.1 ⊆ E lam0 v.1 :=
      hcontain v.1 v.2 u.1 u.2 (by have h := hadj.2; rwa [Set.inter_comm] at h)
    have hscale (z : EuclideanSpace ℝ (Fin d)) :
        volume (E lamP' z) = ENNReal.ofReal ((lamP' / lam0) ^ d) * volume (E lam0 z) := by
      dsimp [E]
      rw [volume_affine_ellipsoid_scale z (L z) hlamP0.le,
        volume_affine_ellipsoid_scale z (L z) hlam0_pos.le,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        div_mul_cancel₀ _ hlam0_pos.ne']
    calc ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) * volume (E lam0 u.1)
        = ENNReal.ofReal ((lamP' / lam0) ^ d) *
            (ENNReal.ofReal ((lamP' / lam0) ^ d) * volume (E lam0 u.1)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add, two_mul]
      _ = ENNReal.ofReal ((lamP' / lam0) ^ d) * volume (E lamP' u.1) := by
            rw [← hscale u.1]
      _ ≤ ENNReal.ofReal ((lamP' / lam0) ^ d) * volume (E lam0 v.1) := by
            gcongr
      _ = volume (E lamP' v.1) := (hscale v.1).symm
  have hdisj_N : (N : Set { x // x ∈ X }).PairwiseDisjoint (fun v => E lamP' v.1) := by
    intro v₁ _ v₂ _ hne
    exact hX_disj v₁.2 v₂.2 (fun heq => hne (Subtype.ext heq))
  have hmeas_N : ∀ v ∈ N, MeasurableSet (E lamP' v.1) := fun v _ =>
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
      (continuous_const.add
        (continuous_const_smul lamP' |>.comp (L v.1).continuous))).isClosed.measurableSet
  have hunion_sub : (⋃ v ∈ N, E lamP' v.1) ⊆ E lam0 u.1 := by
    refine Set.iUnion₂_subset fun v hv => ?_
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).1 hv
    exact hcontain u.1 u.2 v.1 v.2 hadj.2
  have hsum_le : (N.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) *
      volume (E lam0 u.1) ≤ volume (E lam0 u.1) := by
    calc (N.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) * volume (E lam0 u.1)
        = ∑ _ ∈ N, ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) * volume (E lam0 u.1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ v ∈ N, volume (E lamP' v.1) := Finset.sum_le_sum hvol_lb
      _ = volume (⋃ v ∈ N, E lamP' v.1) := (measure_biUnion_finset hdisj_N hmeas_N).symm
      _ ≤ volume (E lam0 u.1) := measure_mono hunion_sub
  have hpos_u : volume (E lam0 u.1) ≠ 0 := volume_affine_ellipsoid_pos u.1 (L u.1) hlam0_pos
  have htop_u : volume (E lam0 u.1) ≠ ⊤ := volume_affine_ellipsoid_ne_top u.1 (L u.1) lam0
  have hcancel : (N.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) ≤ 1 := by
    have h1 : (N.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / lam0) ^ (2 * d)) * volume (E lam0 u.1) ≤
        1 * volume (E lam0 u.1) := by simpa using hsum_le
    exact (ENNReal.mul_le_mul_iff_left hpos_u htop_u).1 h1
  have hreal : (N.card : ℝ) * (lamP' / lam0) ^ (2 * d) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hcancel
  have hdeg_eq : G.degree u = N.card := rfl
  rw [hdeg_eq]
  have hdiv := (le_div_iff₀ (pow_pos (div_pos hlamP0 hlam0_pos) (2 * d))).2 hreal
  refine hdiv.trans_eq ?_
  rw [one_div, ← inv_pow, inv_div]

/-- **Lemma 4.1 (`apm-overlap-bound.lem`, Bounded Maximum Degree of `G_ε(K)`)**:
For any `γ`-canonical convex body `K ⊆ ℝᵈ` (`d ≥ 1`), `0 < ε < γ / 2`, and any finite packing
set `X ⊆ K_ε`, every vertex `u` of `G_ε(K)` has degree at most `(24 d)^{2d}`. -/
theorem apm_overlap_bound {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))))
    [DecidableRel (exactAPMGraph K X).Adj] :
    ∀ u : { x // x ∈ X }, ((exactAPMGraph K X).degree u : ℝ) ≤ (24 * (d : ℝ)) ^ (2 * d) := by
  classical
  let L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := fun x =>
    if hx : x ∈ interior (K : Set _) then (exists_macbeath_john_equiv hx).choose
    else ContinuousLinearEquiv.refl ℝ _
  have hX_int : ∀ x ∈ X, x ∈ interior (K : Set _) := fun x hx =>
    erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε (hX.subset_erosion hx)
  have hL_eq : ∀ x ∈ X, ∀ r : ℝ,
      macbeathEllipsoid K r x = (fun u => x + r • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r
    have hx_int := hX_int x hx
    simpa [L, hx_int] using (exists_macbeath_john_equiv hx_int).choose_spec.1 r
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd_pos : 0 < Real.sqrt d := by linarith
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  let E_cov := fun x => (fun u => x + lambdaC • L x u) '' Metric.closedBall 0 1
  have hgraph_eq : exactAPMGraph K X = apmGraph E_cov X := by
    ext u v
    rw [apmGraph_adj_iff, apmGraph_adj_iff]
    change u ≠ v ∧ (macbeathEllipsoid K lambdaC u.1 ∩ macbeathEllipsoid K lambdaC v.1).Nonempty ↔
      u ≠ v ∧ (E_cov u.1 ∩ E_cov v.1).Nonempty
    rw [hL_eq u.1 u.2 lambdaC, hL_eq v.1 v.2 lambdaC]
  intro u
  have hbound := apm_overlap_bound_approx (K := K) hsd_ge1 hlp_pos (by norm_num : (0 : ℝ) < lambdaC)
    (by norm_num : lambdaC < 1) L hX_int
    (fun x hx r _ => by rw [← hL_eq x hx r]; exact macbeathEllipsoid_subset_macbeathRegion r x)
    (fun x hx r _ => by
      rw [← hL_eq x hx (r * Real.sqrt d)]
      exact macbeathRegion_subset_macbeathEllipsoid_sqrt r (hX_int x hx))
    (fun x hx y hy hxy => by
      dsimp only [Function.onFun]
      rw [← hL_eq x hx (lambdaP d), ← hL_eq y hy (lambdaP d)]
      exact hX.pairwiseDisjoint hx hy hxy) u
  have hdeg_eq : (exactAPMGraph K X).degree u = (apmGraph E_cov X).degree u := by
    simp only [SimpleGraph.degree]
    congr 1
    ext v
    simp [hgraph_eq]
  rw [hdeg_eq]
  refine hbound.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  set lam0 : ℝ := ((2 + lambdaP d / lambdaC * (1 + lambdaC)) / (1 - lambdaC)) *
    Real.sqrt d * lambdaC
  have hlc : lambdaC = 1 / 2 := rfl
  have hsd_lp : Real.sqrt d * lambdaP d = 1 / 8 := sqrt_mul_lambdaP hd
  have hlam0_le : lam0 ≤ 3 * Real.sqrt d := by
    have hmul : lambdaP d / lambdaC * (1 + lambdaC) = 3 * lambdaP d := by rw [hlc]; ring
    have heq : lam0 = 2 * Real.sqrt d + 3 * (Real.sqrt d * lambdaP d) := by
      dsimp [lam0]; rw [hmul, hlc]; ring
    rw [heq, hsd_lp]
    linarith
  have hdiv_le : lam0 / lambdaP d ≤ 24 * (d : ℝ) := by
    calc lam0 / lambdaP d ≤ (3 * Real.sqrt d) / lambdaP d :=
          div_le_div_of_nonneg_right hlam0_le hlp_pos.le
      _ = 24 * (Real.sqrt d * Real.sqrt d) := by
          have hinv : (lambdaP d)⁻¹ = 8 * Real.sqrt d := by
            rw [inv_eq_iff_eq_inv]
            field_simp [hsd_pos.ne']
          rw [div_eq_mul_inv, hinv]; ring
      _ = 24 * (d : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  exact hdiv_le

/-! ### Concrete Ray-Shooting Search Procedure -/

/-- Point at parameter `t ∈ ℝ` along the ray from `p` to `q`: `(1 - t) • p + t • q`. -/
def rayPoint {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 - t) • p + t • q

theorem rayPoint_zero {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) : rayPoint p q 0 = p := by
  simp [rayPoint]

theorem rayPoint_one {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) : rayPoint p q 1 = q := by
  simp [rayPoint]

theorem rayPoint_zero_left {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rayPoint 0 q t = t • q := by
  simp [rayPoint]

theorem rayPoint_add_form {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rayPoint p q t = p + t • (q - p) := by
  dsimp [rayPoint]; module

theorem rayPoint_mem_convex {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) (hq : q ∈ S) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rayPoint p q t ∈ S :=
  hS hp hq (sub_nonneg.2 ht1) ht0 (by ring)

/-- Exit parameter (clamped to `[0, 1]`) where the segment `t ↦ (1 - t) • p + t • q` leaves
the set `E_cov x`. -/
noncomputable def ellExit {d : ℕ}
    (E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (p q x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ rayPoint p q t ∈ E_cov x }

theorem ellExit_mem_Icc {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {p q x : EuclideanSpace ℝ (Fin d)} (hcomp : IsCompact (E_cov x))
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1) (hmem : rayPoint p q t₀ ∈ E_cov x) :
    t₀ ≤ ellExit E_cov p q x ∧ ellExit E_cov p q x ≤ 1 ∧
      rayPoint p q (ellExit E_cov p q x) ∈ E_cov x := by
  set S : Set ℝ := { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ rayPoint p q t ∈ E_cov x }
  have hSne : S.Nonempty := ⟨t₀, ht₀0, ht₀1, hmem⟩
  have hSbdd : BddAbove S := ⟨1, fun _ ht => ht.2.1⟩
  have hScl : IsClosed S := by
    have heq : S = Set.Icc (0 : ℝ) 1 ∩ (rayPoint p q) ⁻¹' E_cov x := by
      ext t; simp [S, Set.mem_Icc, and_assoc]
    rw [heq]
    have hcont : Continuous (rayPoint p q) := by unfold rayPoint; fun_prop
    exact isClosed_Icc.inter (hcomp.isClosed.preimage hcont)
  have hmax := hScl.csSup_mem hSne hSbdd
  exact ⟨le_csSup hSbdd ⟨ht₀0, ht₀1, hmem⟩, hmax.2.1, hmax.2.2⟩

theorem le_ellExit_of_mem {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {p q x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hmem : rayPoint p q t ∈ E_cov x) :
    t ≤ ellExit E_cov p q x :=
  le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨ht0, ht1, hmem⟩

theorem ellExit_le_of_forall {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {p q x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov x)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov x → t ≤ b) :
    ellExit E_cov p q x ≤ b :=
  csSup_le (let ⟨t, ht, hm⟩ := hne; ⟨t, ht.1, ht.2, hm⟩) (fun t ht => hle t ⟨ht.1, ht.2.1⟩ ht.2.2)

/-- Result of executing the APM ray-shooting search procedure: boolean answer, final vertex,
ordered list of visited vertices, and step count (`steps = visited.length`). -/
structure APMSearchResult {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) where
  /-- Boolean approximate membership decision (`true` iff `q` lies in the final ellipsoid). -/
  answer : Bool
  /-- Last vertex visited when the ray-shooting walk terminates. -/
  finalVertex : { x // x ∈ X }
  /-- Ordered list of graph vertices visited during the walk. -/
  visited : List { x // x ∈ X }
  /-- Number of vertices visited (`steps = visited.length`). -/
  steps : ℕ

/-- Fuelled ray-shooting walk along `t ↦ (1 - t) • p + t • q` in `apmGraph E_cov X`:
at each vertex `cur`, stops with `true` if `q ∈ E_cov cur`; otherwise inspects all neighbors
containing the exit point `p_exit` with strictly larger `ellExit`, picks a neighbor maximizing
`ellExit`, and recurses (or stops with `false` if no neighbor progresses further). -/
noncomputable def apmSearchAux {d : ℕ}
    (E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) :
    ℕ → { x // x ∈ X } → APMSearchResult X
  | fuel, cur => by
    classical
    exact if q ∈ E_cov cur.1 then
      ⟨true, cur, [cur], 1⟩
    else
      match fuel with
      | 0 => ⟨false, cur, [cur], 1⟩
      | fuel' + 1 =>
        let t_exit := ellExit E_cov p q cur.1
        let p_exit := rayPoint p q t_exit
        let cands : Finset { x // x ∈ X } :=
          ((apmGraph E_cov X).neighborFinset cur).filter
            (fun v => p_exit ∈ E_cov v.1 ∧ t_exit < ellExit E_cov p q v.1)
        if hc : cands.Nonempty then
          let v_best := (cands.exists_max_image (fun v => ellExit E_cov p q v.1) hc).choose
          let sub := apmSearchAux E_cov X p q fuel' v_best
          ⟨sub.answer, sub.finalVertex, cur :: sub.visited, sub.steps + 1⟩
        else
          ⟨false, cur, [cur], 1⟩

/-- The APM ray-shooting search procedure starting from vertex `start ∈ X` at point `p` toward
query point `q` (initialized with fuel `X.card`, which is never exhausted). -/
noncomputable def apmSearch {d : ℕ}
    (E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) (start : { x // x ∈ X }) : APMSearchResult X :=
  apmSearchAux E_cov X p q X.card start

/-- Specialized APM ray-shooting search on the exact Macbeath graph `exactAPMGraph K X`. -/
noncomputable abbrev apmSearchExact {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) (start : { x // x ∈ X }) : APMSearchResult X :=
  apmSearch (macbeathCoveringEllipsoid K) X p q start

/-- Congruence of `apmSearch` when two covering families agree on every center in `X`. -/
theorem apmSearch_congr {d : ℕ}
    {E₁ E₂ : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} {start : { x // x ∈ X }}
    (heq : ∀ x ∈ X, E₁ x = E₂ x) :
    apmSearch E₁ X p q start = apmSearch E₂ X p q start := by
  classical
  have haux : ∀ (fuel : ℕ) (cur : { x // x ∈ X }),
      apmSearchAux E₁ X p q fuel cur = apmSearchAux E₂ X p q fuel cur := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur; dsimp [apmSearchAux]; rw [heq cur.1 cur.2]
    | succ fuel' ih =>
      intro cur
      have hgraph : apmGraph E₁ X = apmGraph E₂ X := by
        ext u v; simp only [apmGraph, heq u.1 u.2, heq v.1 v.2]
      have hexit : ∀ v : { x // x ∈ X }, ellExit E₁ p q v.1 = ellExit E₂ p q v.1 := fun v => by
        simp [ellExit, heq v.1 v.2]
      dsimp only [apmSearchAux]
      rw [heq cur.1 cur.2]
      by_cases hq : q ∈ E₂ cur.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hq)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq),
          ite_eq_right_of_eq_false _ _ (eq_false hq)]
        set cands₁ : Finset { x // x ∈ X } :=
          ((apmGraph E₁ X).neighborFinset cur).filter
            (fun v => rayPoint p q (ellExit E₁ p q cur.1) ∈ E₁ v.1 ∧
              ellExit E₁ p q cur.1 < ellExit E₁ p q v.1)
        set cands₂ : Finset { x // x ∈ X } :=
          ((apmGraph E₂ X).neighborFinset cur).filter
            (fun v => rayPoint p q (ellExit E₂ p q cur.1) ∈ E₂ v.1 ∧
              ellExit E₂ p q cur.1 < ellExit E₂ p q v.1)
        have hcands : cands₁ = cands₂ := by
          ext v
          simp only [cands₁, cands₂, Finset.mem_filter, SimpleGraph.mem_neighborFinset, hgraph,
            heq v.1 v.2, hexit cur, hexit v]
        by_cases hc : cands₂.Nonempty
        · have hc₁ : cands₁.Nonempty := hcands ▸ hc
          rw [dite_eq_left hc₁, dite_eq_left hc]
          have hv_eq :
              (cands₁.exists_max_image (fun v => ellExit E₁ p q v.1) hc₁).choose =
                (cands₂.exists_max_image (fun v => ellExit E₂ p q v.1) hc).choose := by
            congr! 1
            ext x
            simp only [hcands, hexit]
          rw [hv_eq, ih]
        · have hc₁ : ¬ cands₁.Nonempty := hcands ▸ hc
          rw [dite_eq_right hc₁, dite_eq_right hc]
  exact haux X.card start

/-- Greedy ray-advancing step invariant between consecutive vertices `(u, v)` visited by
`apmSearch`: `q ∉ E_cov u`, `v` covers the ray exit point of `u` with strictly larger `ellExit`,
and `v` maximizes `ellExit` among all vertices covering that exit point. -/
abbrev apmStepPred {d : ℕ}
    (E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) (u v : { x // x ∈ X }) : Prop :=
  q ∉ E_cov u.1 ∧
  rayPoint p q (ellExit E_cov p q u.1) ∈ E_cov v.1 ∧
  ellExit E_cov p q u.1 < ellExit E_cov p q v.1 ∧
  ∀ w : { x // x ∈ X },
    rayPoint p q (ellExit E_cov p q u.1) ∈ E_cov w.1 →
    ellExit E_cov p q w.1 ≤ ellExit E_cov p q v.1

/-- Structural invariant of `apmSearchAux`: step count, endpoints, chain maximality, strictly
increasing `ellExit`, and `Nodup` (so fuel `X.card` never runs out). -/
private theorem apmSearchAux_spec {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ x, IsCompact (E_cov x))
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} :
    ∀ (fuel : ℕ) (cur : { x // x ∈ X }),
      (∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov cur.1) →
      let res := apmSearchAux E_cov X p q fuel cur
      res.steps = res.visited.length ∧
      res.visited.head? = some cur ∧
      res.visited.getLast? = some res.finalVertex ∧
      (∀ v ∈ res.visited, ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov v.1) ∧
      res.visited.Pairwise (fun u v => ellExit E_cov p q u.1 < ellExit E_cov p q v.1) ∧
      res.visited.IsChain (apmStepPred E_cov X p q) ∧
      (res.answer = true → q ∈ E_cov res.finalVertex.1) ∧
      (res.answer = false → res.visited.length ≤ fuel →
        q ∉ E_cov res.finalVertex.1 ∧
        ∀ w : { x // x ∈ X },
          rayPoint p q (ellExit E_cov p q res.finalVertex.1) ∈ E_cov w.1 →
          ellExit E_cov p q w.1 ≤ ellExit E_cov p q res.finalVertex.1) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur
    dsimp [apmSearchAux]
    split_ifs with hq
    · refine ⟨rfl, rfl, rfl, fun v hv => by rw [List.mem_singleton.1 hv]; exact hcur,
        List.pairwise_singleton _ _, List.isChain_singleton cur, fun _ => hq, fun h => by simp at h⟩
    · refine ⟨rfl, rfl, rfl, fun v hv => by rw [List.mem_singleton.1 hv]; exact hcur,
        List.pairwise_singleton _ _, List.isChain_singleton cur, fun h => by simp at h,
        fun _ hlen => by simp at hlen⟩
  | succ fuel' ih =>
    intro cur hcur
    dsimp only [apmSearchAux]
    by_cases hq : q ∈ E_cov cur.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
      refine ⟨rfl, rfl, rfl, fun v hv => by rw [List.mem_singleton.1 hv]; exact hcur,
        List.pairwise_singleton _ _, List.isChain_singleton cur, fun _ => hq, fun h => by simp at h⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
      set t_exit := ellExit E_cov p q cur.1
      set p_exit := rayPoint p q t_exit
      obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hcur
      obtain ⟨ht0_le, hte_le1, hpe_mem⟩ := ellExit_mem_Icc (hcomp cur.1) ht00 ht01 ht0_mem
      have hte_nn : 0 ≤ t_exit := ht00.trans ht0_le
      set cands : Finset { x // x ∈ X } :=
        ((apmGraph E_cov X).neighborFinset cur).filter
          (fun v => p_exit ∈ E_cov v.1 ∧ t_exit < ellExit E_cov p q v.1)
      by_cases hc : cands.Nonempty
      · rw [dite_eq_left hc]
        dsimp only
        set hmax := cands.exists_max_image (fun v => ellExit E_cov p q v.1) hc
        set v_best := hmax.choose
        have hv_mem_cands : v_best ∈ cands := hmax.choose_spec.1
        have hv_max : ∀ v ∈ cands, ellExit E_cov p q v.1 ≤ ellExit E_cov p q v_best.1 :=
          hmax.choose_spec.2
        have hv_filt := Finset.mem_filter.1 hv_mem_cands
        have hv_pe : p_exit ∈ E_cov v_best.1 := hv_filt.2.1
        have hv_gt : t_exit < ellExit E_cov p q v_best.1 := hv_filt.2.2
        have hv_cur : ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov v_best.1 :=
          ⟨t_exit, ⟨hte_nn, hte_le1⟩, hv_pe⟩
        obtain ⟨hsteps, hhead, hlast, hall_mem, hpair, hchain, htrue, hfalse⟩ := ih v_best hv_cur
        set sub := apmSearchAux E_cov X p q fuel' v_best
        have hrec_ne : sub.visited ≠ [] := by
          intro hnil; rw [hnil] at hhead; simp at hhead
        have hcur_lt_all : ∀ v ∈ sub.visited, t_exit < ellExit E_cov p q v.1 := by
          intro v hv
          rcases List.exists_cons_of_ne_nil hrec_ne with ⟨a, tl, hcons⟩
          rw [hcons] at hhead hpair hv
          have ha_eq : a = v_best := Option.some.inj hhead
          subst ha_eq
          rcases List.mem_cons.1 hv with rfl | htl
          · exact hv_gt
          · exact hv_gt.trans ((List.pairwise_cons.1 hpair).1 v htl)
        have hmax_all : ∀ w : { x // x ∈ X }, p_exit ∈ E_cov w.1 →
            ellExit E_cov p q w.1 ≤ ellExit E_cov p q v_best.1 := by
          intro w hw
          by_cases hwu : w = cur
          · subst hwu; exact hv_gt.le
          · by_cases hlt : t_exit < ellExit E_cov p q w.1
            · have hadj : (apmGraph E_cov X).Adj cur w :=
                ⟨Ne.symm hwu, ⟨p_exit, hpe_mem, hw⟩⟩
              have hw_cands : w ∈ cands :=
                Finset.mem_filter.2 ⟨((apmGraph E_cov X).mem_neighborFinset cur w).2 hadj, hw, hlt⟩
              exact hv_max w hw_cands
            · push Not at hlt
              exact hlt.trans hv_gt.le
        refine ⟨by simp [hsteps], rfl, ?_, ?_, ?_, ?_, htrue, ?_⟩
        · rw [List.getLast?_cons_of_ne_nil hrec_ne]; exact hlast
        · intro v hv
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩
          · exact hall_mem v hv'
        · exact List.pairwise_cons.2 ⟨hcur_lt_all, hpair⟩
        · rcases List.exists_cons_of_ne_nil hrec_ne with ⟨a, tl, hcons⟩
          rw [hcons] at hhead hchain ⊢
          have ha_eq : a = v_best := Option.some.inj hhead
          subst ha_eq
          exact List.isChain_cons_cons.2 ⟨⟨hq, hv_pe, hv_gt, hmax_all⟩, hchain⟩
        · intro hans hlen
          have hlen' : sub.visited.length ≤ fuel' := by
            simp only [List.length_cons] at hlen; omega
          exact hfalse hans hlen'
      · rw [dite_eq_right hc]
        dsimp only
        have hno_more : ∀ w : { x // x ∈ X }, p_exit ∈ E_cov w.1 →
            ellExit E_cov p q w.1 ≤ t_exit := by
          intro w hw
          by_contra hgt
          push Not at hgt
          have hwu : w ≠ cur := by
            rintro rfl; exact lt_irrefl _ hgt
          have hadj : (apmGraph E_cov X).Adj cur w := ⟨Ne.symm hwu, ⟨p_exit, hpe_mem, hw⟩⟩
          have hw_cands : w ∈ cands :=
            Finset.mem_filter.2 ⟨((apmGraph E_cov X).mem_neighborFinset cur w).2 hadj, hw, hgt⟩
          exact hc ⟨w, hw_cands⟩
        refine ⟨rfl, rfl, rfl,
          fun v hv => by rw [List.mem_singleton.1 hv]; exact ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩,
          List.pairwise_singleton _ _, List.isChain_singleton cur, fun h => by simp at h,
          fun _ _ => ⟨hq, hno_more⟩⟩

/-- Every run of `apmSearch` (with fuel `X.card`) satisfies `visited.Nodup`, so
`visited.length ≤ X.card` and fuel is never exhausted before natural termination. -/
theorem apmSearch_nodup_and_final {d : ℕ}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ x, IsCompact (E_cov x))
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} {start : { x // x ∈ X }}
    (hstart : p ∈ E_cov start.1) :
    let res := apmSearch E_cov X p q start
    res.steps = res.visited.length ∧
    res.visited.Nodup ∧
    res.visited.head? = some start ∧
    res.visited.getLast? = some res.finalVertex ∧
    (∀ v ∈ res.visited, ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov v.1) ∧
    res.visited.Pairwise (fun u v => ellExit E_cov p q u.1 < ellExit E_cov p q v.1) ∧
    res.visited.IsChain (apmStepPred E_cov X p q) ∧
    (res.answer = true → q ∈ E_cov res.finalVertex.1) ∧
    (res.answer = false →
      q ∉ E_cov res.finalVertex.1 ∧
      ∀ w : { x // x ∈ X },
        rayPoint p q (ellExit E_cov p q res.finalVertex.1) ∈ E_cov w.1 →
        ellExit E_cov p q w.1 ≤ ellExit E_cov p q res.finalVertex.1) := by
  have hcur : ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint p q t ∈ E_cov start.1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rwa [rayPoint_zero]⟩
  obtain ⟨hsteps, hhead, hlast, hall, hpair, hchain, htrue, hfalse⟩ :=
    apmSearchAux_spec hcomp X.card start hcur
  have hnodup : (apmSearch E_cov X p q start).visited.Nodup := by
    have hirr : Std.Irrefl (fun u v : { x // x ∈ X } =>
        ellExit E_cov p q u.1 < ellExit E_cov p q v.1) :=
      ⟨fun _ h => lt_irrefl _ h⟩
    exact hpair.nodup
  have hlen_le : (apmSearch E_cov X p q start).visited.length ≤ X.card := by
    have h1 := hnodup.length_le_card
    simpa [Fintype.card_coe] using h1
  exact ⟨hsteps, hnodup, hhead, hlast, hall, hpair, hchain, htrue,
    fun hans => hfalse hans hlen_le⟩

/-- **Soundness of APM search**: whenever `apmSearch` answers `true`, the query point `q` lies
in `E_cov res.finalVertex ⊆ K`. -/
theorem apmSearch_sound {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ x, IsCompact (E_cov x))
    (hsubK : ∀ x ∈ X, E_cov x ⊆ (K : Set _))
    {p q : EuclideanSpace ℝ (Fin d)} {start : { x // x ∈ X }}
    (hstart : p ∈ E_cov start.1)
    (hans : (apmSearch E_cov X p q start).answer = true) :
    q ∈ (K : Set _) :=
  hsubK _ (apmSearch E_cov X p q start).finalVertex.2
    ((apmSearch_nodup_and_final hcomp hstart).2.2.2.2.2.2.2.1 hans)

/-! ### Progress and Geodesic Telescoping Helpers -/

/-- If `rayPoint p q t₀` lies in `interior K`, `0 ≤ t₀ < 1`, and a Hilbert ball
`B_K(rayPoint p q t₀, c)` (`c > 0`) is contained in `E_cov w`, then `ellExit E_cov p q w > t₀`,
and if `ellExit E_cov p q w < 1` then
`c ≤ hilbertDist K (rayPoint p q t₀) (rayPoint p q (ellExit E_cov p q w))`. -/
theorem hilbert_progress_of_ball_subset {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {p q w : EuclideanSpace ℝ (Fin d)}
    (hp_int : p ∈ interior (K : Set _)) (hq_int : q ∈ interior (K : Set _))
    {t₀ c : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ < 1) (hc : 0 < c)
    (hball : hilbertBall K (rayPoint p q t₀) c ⊆ E_cov w) :
    t₀ < ellExit E_cov p q w ∧
      (∀ t₁ : ℝ, t₀ ≤ t₁ → t₁ < 1 → ellExit E_cov p q w ≤ t₁ →
        c ≤ hilbertDist K (rayPoint p q t₀) (rayPoint p q t₁)) := by
  set y₀ := rayPoint p q t₀
  have hy₀_int : y₀ ∈ interior (K : Set _) :=
    rayPoint_mem_convex K.convex.interior hp_int hq_int ht₀0 ht₀1.le
  have hcont : ContinuousOn (fun t => hilbertDist K y₀ (rayPoint p q t)) (Set.Icc t₀ 1) := by
    by_cases hpq : p = q
    · subst hpq
      have hconst : (fun t => hilbertDist K y₀ (rayPoint p p t)) = fun _ => hilbertDist K y₀ p := by
        ext t
        have hrp : rayPoint p p t = p := by dsimp [rayPoint]; module
        rw [hrp]
      rw [hconst]
      exact continuousOn_const
    · have hv : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
      have hbase := continuousOn_hilbertDist_ray hy₀_int hv
      have hsub : Set.MapsTo (fun t : ℝ => t - t₀) (Set.Icc t₀ 1)
          (Set.Ico 0 (rayExit K y₀ (q - p))) := by
        intro t ht
        refine ⟨sub_nonneg.2 ht.1, ?_⟩
        have h1mt : 1 - t₀ < rayExit K y₀ (q - p) := by
          have hq_eq : y₀ + (1 - t₀) • (q - p) = q := by dsimp [y₀, rayPoint]; module
          exact (add_smul_mem_interior_iff_lt_rayExit hy₀_int hv (sub_nonneg.2 ht₀1.le)).1
            (hq_eq.symm ▸ hq_int)
        linarith [ht.2]
      have hcomp_c := hbase.comp
        (show ContinuousOn (fun t : ℝ => t - t₀) (Set.Icc t₀ 1) from
          (continuous_id.sub continuous_const).continuousOn) hsub
      have heq_f : ∀ t : ℝ, y₀ + (t - t₀) • (q - p) = rayPoint p q t := fun t => by
        dsimp [y₀, rayPoint]; module
      simpa only [Function.comp_def, heq_f] using hcomp_c
  have h0_eq : hilbertDist K y₀ (rayPoint p q t₀) = 0 := hilbertDist_self K y₀
  have hlt : t₀ < ellExit E_cov p q w := by
    have hnhds := hcont.continuousWithinAt ⟨le_rfl, ht₀1.le⟩
    rw [Metric.continuousWithinAt_iff] at hnhds
    obtain ⟨δ, hδ0, hδ⟩ := hnhds c hc
    set t' : ℝ := min 1 (t₀ + δ / 2)
    have ht'_gt : t₀ < t' := lt_min ht₀1 (by linarith)
    have ht'_mem_sub : t' ∈ Set.Icc t₀ 1 := ⟨ht'_gt.le, min_le_left _ _⟩
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀0.trans ht'_gt.le, min_le_left _ _⟩
    have hdist_lt : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]
      have : t' ≤ t₀ + δ / 2 := min_le_right _ _
      linarith
    have hhd_lt : hilbertDist K y₀ (rayPoint p q t') < c := by
      have h1 := hδ ht'_mem_sub hdist_lt
      rw [h0_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (hilbertDist_nonneg hy₀_int
          (rayPoint_mem_convex K.convex.interior hp_int hq_int ht'_mem.1 ht'_mem.2))] at h1
      exact h1
    have hmem_E : rayPoint p q t' ∈ E_cov w :=
      hball (mem_hilbertBall_iff.2
        ⟨rayPoint_mem_convex K.convex.interior hp_int hq_int ht'_mem.1 ht'_mem.2, hhd_lt.le⟩)
    exact ht'_gt.trans_le (le_ellExit_of_mem ht'_mem.1 ht'_mem.2 hmem_E)
  refine ⟨hlt, fun t₁ ht₀₁ ht₁1 hexit_le => ?_⟩
  by_contra hlt_c
  push Not at hlt_c
  have ht₁_mem_sub : t₁ ∈ Set.Icc t₀ 1 := ⟨ht₀₁, ht₁1.le⟩
  have hnhds := hcont.continuousWithinAt ht₁_mem_sub
  rw [Metric.continuousWithinAt_iff] at hnhds
  obtain ⟨δ, hδ0, hδ⟩ := hnhds (c - hilbertDist K y₀ (rayPoint p q t₁)) (sub_pos.2 hlt_c)
  set t' : ℝ := min 1 (t₁ + δ / 2)
  have ht'_gt : t₁ < t' := lt_min ht₁1 (by linarith)
  have ht'_mem_sub : t' ∈ Set.Icc t₀ 1 := ⟨ht₀₁.trans ht'_gt.le, min_le_left _ _⟩
  have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨(ht₀0.trans ht₀₁).trans ht'_gt.le, min_le_left _ _⟩
  have hdist_lt : dist t' t₁ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]
    have : t' ≤ t₁ + δ / 2 := min_le_right _ _
    linarith
  have hhd_le : hilbertDist K y₀ (rayPoint p q t') ≤ c := by
    have h1 := hδ ht'_mem_sub hdist_lt
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).2]
  have hmem_E : rayPoint p q t' ∈ E_cov w :=
    hball (mem_hilbertBall_iff.2
      ⟨rayPoint_mem_convex K.convex.interior hp_int hq_int ht'_mem.1 ht'_mem.2, hhd_le⟩)
  have ht'_le := le_ellExit_of_mem ht'_mem.1 ht'_mem.2 hmem_E
  linarith

/-- Geodesic telescoping helper on a non-empty list `l : List α` with `τ : α → ℝ`
taking values in `[0, 1]`: if every consecutive pair `(u, v)` in `l` satisfies `τ u ≤ τ v` and
`c ≤ hilbertDist K (rayPoint p q (τ u)) (rayPoint p q (τ v))`, then
`((l.length : ℝ) - 1) * c ≤ hilbertDist K (rayPoint p q (τ a)) (rayPoint p q (τ b))`
for the head `a` and last element `b`. -/
theorem list_chain_hilbert_lower {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp_int : p ∈ interior (K : Set _)) (hq_int : q ∈ interior (K : Set _))
    {c : ℝ} {α : Type*} (τ : α → ℝ) :
    ∀ (l : List α) (a b : α),
      l.head? = some a → l.getLast? = some b →
      (∀ v ∈ l, τ v ∈ Set.Icc (0 : ℝ) 1) →
      l.IsChain (fun u v => τ u ≤ τ v ∧
        c ≤ hilbertDist K (rayPoint p q (τ u)) (rayPoint p q (τ v))) →
      ((l.length : ℝ) - 1) * c ≤
        hilbertDist K (rayPoint p q (τ a)) (rayPoint p q (τ b)) := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x tl ih =>
    intro a b hhead hlast hall hchain
    have hxa : x = a := Option.some.inj hhead
    subst hxa
    cases tl with
    | nil =>
      have hxb : x = b := Option.some.inj (by simpa using hlast)
      subst hxb
      simp [hilbertDist_self]
    | cons y rest =>
      have hcons_chain := List.isChain_cons_cons.1 hchain
      have hxy_le : τ x ≤ τ y := hcons_chain.1.1
      have hxy_c : c ≤ hilbertDist K (rayPoint p q (τ x)) (rayPoint p q (τ y)) := hcons_chain.1.2
      have hlast' : (y :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_of_ne_nil] using hlast
      have hall' : ∀ v ∈ y :: rest, τ v ∈ Set.Icc (0 : ℝ) 1 := fun v hv =>
        hall v (List.mem_cons_of_mem x hv)
      have hih := ih y b rfl hlast' hall' hcons_chain.2
      have hb_mem : b ∈ y :: rest := List.mem_of_getLast? hlast'
      have hx_mem := hall x (List.mem_cons_self ..)
      have hy_mem := hall y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hb_icc := hall' b hb_mem
      have hyb_le : τ y ≤ τ b := by
        have hmono : (y :: rest).Pairwise (fun u v => τ u ≤ τ v) := by
          have htr : IsTrans α (fun u v => τ u ≤ τ v) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
          exact List.isChain_iff_pairwise.1 (hcons_chain.2.imp fun _ _ h => h.1)
        rcases List.mem_cons.1 hb_mem with rfl | hb_rest
        · exact le_rfl
        · exact (List.pairwise_cons.1 hmono).1 b hb_rest
      have hadd : hilbertDist K (rayPoint p q (τ x)) (rayPoint p q (τ b)) =
          hilbertDist K (rayPoint p q (τ x)) (rayPoint p q (τ y)) +
            hilbertDist K (rayPoint p q (τ y)) (rayPoint p q (τ b)) := by
        have hx_int := rayPoint_mem_convex K.convex.interior hp_int hq_int hx_mem.1 hx_mem.2
        have hb_int := rayPoint_mem_convex K.convex.interior hp_int hq_int hb_icc.1 hb_icc.2
        rcases eq_or_lt_of_le (hxy_le.trans hyb_le) with heq | hlt
        · have hxy_eq : τ x = τ y := le_antisymm hxy_le (hyb_le.trans heq.symm.le)
          rw [← hxy_eq, hilbertDist_self, zero_add]
        · set s : ℝ := (τ y - τ x) / (τ b - τ x)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hxy_le) (sub_pos.2 hlt).le
          have hs1 : s ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hyb_le _)
          have hrew : (1 - s) • rayPoint p q (τ x) + s • rayPoint p q (τ b) =
              rayPoint p q (τ y) := by
            dsimp [rayPoint, s]
            have hne : τ b - τ x ≠ 0 := (sub_pos.2 hlt).ne'
            have h1 : (1 - (τ y - τ x) / (τ b - τ x)) * (1 - τ x) +
                ((τ y - τ x) / (τ b - τ x)) * (1 - τ b) = 1 - τ y := by
              field_simp [hne]; ring
            have h2 : (1 - (τ y - τ x) / (τ b - τ x)) * τ x +
                ((τ y - τ x) / (τ b - τ x)) * τ b = τ y := by
              field_simp [hne]; ring
            calc (1 - (τ y - τ x) / (τ b - τ x)) • ((1 - τ x) • p + τ x • q) +
                  ((τ y - τ x) / (τ b - τ x)) • ((1 - τ b) • p + τ b • q)
                = ((1 - (τ y - τ x) / (τ b - τ x)) * (1 - τ x) +
                    ((τ y - τ x) / (τ b - τ x)) * (1 - τ b)) • p +
                  ((1 - (τ y - τ x) / (τ b - τ x)) * τ x +
                    ((τ y - τ x) / (τ b - τ x)) * τ b) • q := by module
              _ = (1 - τ y) • p + τ y • q := by rw [h1, h2]
          have hadd' := hilbertDist_add_of_mem_segment hx_int hb_int hs0 hs1
          dsimp only at hadd'
          rw [hrew] at hadd'
          exact hadd'.symm
      have hlen : ((x :: y :: rest).length : ℝ) - 1 = (((y :: rest).length : ℝ) - 1) + 1 := by
        simp
      rw [hlen, add_mul, one_mul, hadd]
      linarith

/-- Monotonicity of Hilbert distance along a segment `[p, q]`: for `0 ≤ t₁ ≤ t₂ ≤ 1`,
`hilbertDist K (rayPoint p q t₁) (rayPoint p q t₂) ≤ hilbertDist K p q`. -/
theorem hilbertDist_rayPoint_le {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp_int : p ∈ interior (K : Set _)) (hq_int : q ∈ interior (K : Set _))
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    hilbertDist K (rayPoint p q t₁) (rayPoint p q t₂) ≤ hilbertDist K p q := by
  have h1 : hilbertDist K p (rayPoint p q t₁) + hilbertDist K (rayPoint p q t₁) q =
      hilbertDist K p q :=
    hilbertDist_add_of_mem_segment hp_int hq_int ht₁0 (ht12.trans ht₂1)
  have ht₁_int := rayPoint_mem_convex K.convex.interior hp_int hq_int ht₁0 (ht12.trans ht₂1)
  have h2 : hilbertDist K (rayPoint p q t₁) (rayPoint p q t₂) +
      hilbertDist K (rayPoint p q t₂) q = hilbertDist K (rayPoint p q t₁) q := by
    rcases eq_or_lt_of_le (ht12.trans ht₂1) with heq | hlt
    · have h12 : t₁ = t₂ := le_antisymm ht12 (ht₂1.trans heq.symm.le)
      rw [← h12, hilbertDist_self, zero_add]
    · set s : ℝ := (t₂ - t₁) / (1 - t₁)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 ht12) (sub_pos.2 hlt).le
      have hs1 : s ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right ht₂1 _)
      have hrew : (1 - s) • rayPoint p q t₁ + s • q = rayPoint p q t₂ := by
        dsimp [rayPoint, s]
        have hne : 1 - t₁ ≠ 0 := (sub_pos.2 hlt).ne'
        have hc1 : (1 - (t₂ - t₁) / (1 - t₁)) * (1 - t₁) = 1 - t₂ := by field_simp [hne]; ring
        have hc2 : (1 - (t₂ - t₁) / (1 - t₁)) * t₁ + (t₂ - t₁) / (1 - t₁) = t₂ := by
          field_simp [hne]; ring
        calc (1 - (t₂ - t₁) / (1 - t₁)) • ((1 - t₁) • p + t₁ • q) +
              ((t₂ - t₁) / (1 - t₁)) • q
            = ((1 - (t₂ - t₁) / (1 - t₁)) * (1 - t₁)) • p +
              ((1 - (t₂ - t₁) / (1 - t₁)) * t₁ + (t₂ - t₁) / (1 - t₁)) • q := by module
          _ = (1 - t₂) • p + t₂ • q := by rw [hc1, hc2]
      have hadd' := hilbertDist_add_of_mem_segment ht₁_int hq_int hs0 hs1
      dsimp only at hadd'
      rwa [hrew] at hadd'
  have hnn1 : 0 ≤ hilbertDist K p (rayPoint p q t₁) := hilbertDist_nonneg hp_int ht₁_int
  have ht₂_int := rayPoint_mem_convex K.convex.interior hp_int hq_int (ht₁0.trans ht12) ht₂1
  have hnn2 : 0 ≤ hilbertDist K (rayPoint p q t₂) q := hilbertDist_nonneg ht₂_int hq_int
  linarith

/-! ### Lemma 4.2 (`apm-finger-search.lem`): Completeness and Finger Search -/

/-- **Parametric Finger Search and Completeness**: whenever every `y ∈ K_ε` is covered by some
`w ∈ X` with `hilbertBall K y c ⊆ E_cov w` (`c > 0`), for any `p, q ∈ K_ε` and `start ∈ X` with
`p ∈ E_cov start`, `apmSearch E_cov X p q start` answers `true` (`q ∈ E_cov finalVertex`) and
visits at most `2 + d_K(p, q) / c` ellipsoids. -/
theorem apm_finger_search_parametric {d : ℕ} {γ ε c : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) (hc : 0 < c)
    {E_cov : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ x, IsCompact (E_cov x))
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hball_cov : ∀ y ∈ erosion γ ε K, ∃ w ∈ X, hilbertBall K y c ⊆ E_cov w)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ erosion γ ε K) (hq : q ∈ erosion γ ε K)
    {start : { x // x ∈ X }} (hstart : p ∈ E_cov start.1) :
    let res := apmSearch E_cov X p q start
    res.answer = true ∧ q ∈ E_cov res.finalVertex.1 ∧
      (res.steps : ℝ) ≤ 2 + hilbertDist K p q / c := by
  intro res
  obtain ⟨hsteps, _, hhead, hlast, hall, _, hchain, htrue, hfalse⟩ :=
    apmSearch_nodup_and_final hcomp hstart
  have hp_int : p ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hp
  have hq_int : q ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hq
  -- Completeness: `res.answer` cannot be `false`.
  have hans : res.answer = true := by
    cases h : res.answer
    · exfalso
      obtain ⟨hq_not, hmax_end⟩ := hfalse h
      have hfin_mem : res.finalVertex ∈ res.visited := List.mem_of_getLast? hlast
      obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hall res.finalVertex hfin_mem
      obtain ⟨ht0_le, hte_le1, hpe_mem⟩ :=
        ellExit_mem_Icc (hcomp res.finalVertex.1) ht00 ht01 ht0_mem
      have hte_lt1 : ellExit E_cov p q res.finalVertex.1 < 1 := by
        refine lt_of_le_of_ne hte_le1 fun heq => hq_not ?_
        rw [heq, rayPoint_one] at hpe_mem; exact hpe_mem
      have hpe_er : rayPoint p q (ellExit E_cov p q res.finalVertex.1) ∈ erosion γ ε K :=
        rayPoint_mem_convex (convex_erosion γ ε K) hp hq (ht00.trans ht0_le) hte_le1
      obtain ⟨w, hwX, hball⟩ := hball_cov _ hpe_er
      have hpe_in_w : rayPoint p q (ellExit E_cov p q res.finalVertex.1) ∈ E_cov w :=
        hball (mem_hilbertBall_iff.2
          ⟨erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hpe_er,
            by rw [hilbertDist_self]; exact hc.le⟩)
      have hgt := (hilbert_progress_of_ball_subset hp_int hq_int (ht00.trans ht0_le) hte_lt1 hc
        hball).1
      have hle := hmax_end ⟨w, hwX⟩ hpe_in_w
      linarith
    · rfl
  refine ⟨hans, htrue hans, ?_⟩
  -- Step count bound: strip the last vertex (where `q ∈ E_cov finalVertex`) and telescope!
  rw [hsteps]
  set l := res.visited.dropLast
  have hlen_l : res.visited.length = l.length + 1 := by
    have hne : res.visited ≠ [] := by intro hnil; rw [hnil] at hhead; simp at hhead
    simp [l, List.length_dropLast, Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)]
  rcases Nat.eq_zero_or_pos l.length with hl0 | hl_pos
  · have hlen1 : res.visited.length = 1 := by omega
    rw [hlen1]
    have hnn : 0 ≤ hilbertDist K p q / c := div_nonneg (hilbertDist_nonneg hp_int hq_int) hc.le
    norm_num; linarith
  · have hl_ne : l ≠ [] := List.ne_nil_of_length_pos hl_pos
    obtain ⟨a, ha_head⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 hl_ne)
    obtain ⟨b, hb_last⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hl_ne)
    have hl_sub : ∀ v ∈ l, v ∈ res.visited := fun v hv => List.dropLast_subset _ hv
    have hτ_icc : ∀ v ∈ l, ellExit E_cov p q v.1 ∈ Set.Icc (0 : ℝ) 1 := by
      intro v hv
      obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hall v (hl_sub v hv)
      obtain ⟨ht0_le, hte_le1, _⟩ := ellExit_mem_Icc (hcomp v.1) ht00 ht01 ht0_mem
      exact ⟨ht00.trans ht0_le, hte_le1⟩
    have hl_chain_raw := hchain.dropLast
    -- Every element of `l = res.visited.dropLast` has a successor in `res.visited`,
    -- hence `q ∉ E_cov v`.
    have hl_not_q : ∀ v ∈ l, q ∉ E_cov v.1 := by
      have haux : ∀ (m : List { x // x ∈ X }),
          m.IsChain (fun u v => q ∉ E_cov u.1) → ∀ v ∈ m.dropLast, q ∉ E_cov v.1 := by
        intro m
        induction m with
        | nil => simp
        | cons x xs ih =>
          cases xs with
          | nil => simp
          | cons y ys =>
            intro hch v hv
            have hc2 := List.isChain_cons_cons.1 hch
            rw [List.dropLast_cons_of_ne_nil (by simp)] at hv
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact hc2.1
            · exact ih hc2.2 v hv'
      exact haux res.visited (hchain.imp fun _ _ h => h.1)
    have hl_lt1 : ∀ v ∈ l, ellExit E_cov p q v.1 < 1 := by
      intro v hv
      obtain ⟨t0, ⟨ht00, ht01⟩, ht0_mem⟩ := hall v (hl_sub v hv)
      obtain ⟨_, hte_le1, hpe_mem⟩ := ellExit_mem_Icc (hcomp v.1) ht00 ht01 ht0_mem
      refine lt_of_le_of_ne hte_le1 fun heq => hl_not_q v hv ?_
      rw [heq, rayPoint_one] at hpe_mem; exact hpe_mem
    -- Upgrade `hl_chain_raw` to the Hilbert-progress chain!
    have hl_chain_step : l.IsChain (fun u v =>
        ellExit E_cov p q u.1 ≤ ellExit E_cov p q v.1 ∧
          c ≤ hilbertDist K (rayPoint p q (ellExit E_cov p q u.1))
            (rayPoint p q (ellExit E_cov p q v.1))) := by
      have haux : ∀ (m : List { x // x ∈ X }),
          (∀ v ∈ m, v ∈ l) →
          m.IsChain (apmStepPred E_cov X p q) →
          m.IsChain (fun u v =>
            ellExit E_cov p q u.1 ≤ ellExit E_cov p q v.1 ∧
              c ≤ hilbertDist K (rayPoint p q (ellExit E_cov p q u.1))
                (rayPoint p q (ellExit E_cov p q v.1))) := by
        intro m
        induction m with
        | nil => intro _ _; exact List.isChain_nil
        | cons x xs ih =>
          cases xs with
          | nil => intro _ _; exact List.isChain_singleton x
          | cons y ys =>
            intro hsub hch
            have hc2 := List.isChain_cons_cons.1 hch
            have hx_l : x ∈ l := hsub x (List.mem_cons_self ..)
            have hy_l : y ∈ l := hsub y (List.mem_cons_of_mem x (List.mem_cons_self ..))
            have hx_icc := hτ_icc x hx_l
            have hx_lt1 := hl_lt1 x hx_l
            have hy_lt1 := hl_lt1 y hy_l
            have hpe_er : rayPoint p q (ellExit E_cov p q x.1) ∈ erosion γ ε K :=
              rayPoint_mem_convex (convex_erosion γ ε K) hp hq hx_icc.1 hx_icc.2
            obtain ⟨w, hwX, hball⟩ := hball_cov _ hpe_er
            have hpe_in_w : rayPoint p q (ellExit E_cov p q x.1) ∈ E_cov w :=
              hball (mem_hilbertBall_iff.2
                ⟨erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hpe_er,
                  by rw [hilbertDist_self]; exact hc.le⟩)
            have hw_le : ellExit E_cov p q w ≤ ellExit E_cov p q y.1 :=
              hc2.1.2.2.2 ⟨w, hwX⟩ hpe_in_w
            have hc_step := (hilbert_progress_of_ball_subset hp_int hq_int hx_icc.1 hx_lt1 hc
              hball).2 (ellExit E_cov p q y.1) hc2.1.2.2.1.le hy_lt1 hw_le
            exact List.isChain_cons_cons.2 ⟨⟨hc2.1.2.2.1.le, hc_step⟩,
              ih (fun v hv => hsub v (List.mem_cons_of_mem x hv)) hc2.2⟩
      exact haux l (fun _ hv => hv) hl_chain_raw
    have htele := list_chain_hilbert_lower hp_int hq_int
      (fun v : { x // x ∈ X } => ellExit E_cov p q v.1)
      l a b ha_head hb_last hτ_icc hl_chain_step
    have ha_mem : a ∈ l := List.mem_of_head? ha_head
    have hb_mem : b ∈ l := List.mem_of_getLast? hb_last
    have hab_le : ellExit E_cov p q a.1 ≤ ellExit E_cov p q b.1 := by
      have htr : IsTrans { x // x ∈ X }
          (fun u v => ellExit E_cov p q u.1 ≤ ellExit E_cov p q v.1) :=
        ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
      have hpair := List.isChain_iff_pairwise.1 (hl_chain_step.imp fun _ _ h => h.1)
      rcases List.exists_cons_of_ne_nil hl_ne with ⟨x, xs, hcons⟩
      rw [hcons] at ha_head hpair hb_mem
      have hxa : x = a := Option.some.inj ha_head
      subst hxa
      rcases List.mem_cons.1 hb_mem with rfl | hxs
      · exact le_rfl
      · exact (List.pairwise_cons.1 hpair).1 b hxs
    have hdist_le : hilbertDist K (rayPoint p q (ellExit E_cov p q a.1))
        (rayPoint p q (ellExit E_cov p q b.1)) ≤ hilbertDist K p q :=
      hilbertDist_rayPoint_le hp_int hq_int (hτ_icc a ha_mem).1 hab_le (hτ_icc b hb_mem).2
    have hmul_le : ((l.length : ℝ) - 1) * c ≤ hilbertDist K p q := htele.trans hdist_le
    have hdiv_le : (l.length : ℝ) - 1 ≤ hilbertDist K p q / c := (le_div_iff₀ hc).2 hmul_le
    rw [hlen_l]
    push_cast
    linarith

/-- **Lemma 4.2 (`apm-finger-search.lem`, Finger Search)**:
Given a `γ`-canonical convex body `K ⊆ ℝᵈ` (`d ≥ 1`), `0 < ε < γ / 2`, a maximal Delone set
`X_ε ⊆ K_ε`, points `p, q ∈ K_ε`, and a starting vertex `start ∈ X_ε` with `p ∈ E'(start)`,
the ray-shooting search answers `true` (`q ∈ E'(finalVertex)`) and runs in `O_d(1 + d_K(p, q))`
total graph-inspection work (`steps * (maxDegree + 1)`). -/
theorem apm_finger_search {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))},
      IsCanonicalForm γ K → 0 < ε → 2 * ε < γ →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin d))},
        IsMaximalDeloneSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ [DecidableRel (exactAPMGraph K X).Adj]
          {p q : EuclideanSpace ℝ (Fin d)},
          p ∈ erosion γ ε K → q ∈ erosion γ ε K →
          ∀ (start : { x // x ∈ X }), p ∈ macbeathCoveringEllipsoid K start.1 →
            let res := apmSearchExact K X p q start
            res.answer = true ∧ q ∈ macbeathCoveringEllipsoid K res.finalVertex.1 ∧
              ((res.steps * ((exactAPMGraph K X).maxDegree + 1) : ℕ) : ℝ) ≤
                C * (1 + hilbertDist K p q) := by
  set c : ℝ := (1 / 2) * Real.log (1 + lambdaP d / Real.sqrt d)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  have hc_pos : 0 < c := by
    dsimp [c]
    have h1 : 1 < 1 + lambdaP d / Real.sqrt d := by linarith [div_pos hlp_pos hsd_pos]
    exact mul_pos (by norm_num) (Real.log_pos h1)
  set D : ℝ := (24 * (d : ℝ)) ^ (2 * d) + 1
  set C : ℝ := max (2 * D) (D / c)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [D]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {γ ε K} hK hε0 hε {X} hX _ {p q} hp hq start hstart => ?_⟩
  have hpc := packing_covering hd hK hε0 hε hX
  have hball_cov : ∀ y ∈ erosion γ ε K, ∃ w ∈ X,
      hilbertBall K y c ⊆ macbeathCoveringEllipsoid K w := by
    intro y hy
    obtain ⟨w, hwX, hsub⟩ := hpc.2.1 y hy
    have hy_int : y ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hy
    have hbh := (macbeath_ellipsoid_to_hilbert hy_int hlp_pos.le (lambdaP_lt_one hd)).1
    exact ⟨w, hwX, hbh.trans hsub⟩
  obtain ⟨hans, hq_mem, hsteps_le⟩ := apm_finger_search_parametric hK hε0 hε hc_pos
    (fun x => isCompact_macbeathEllipsoid K lambdaC x) hball_cov hp hq hstart
  have hmaxdeg_le : ((exactAPMGraph K X).maxDegree : ℝ) ≤ (24 * (d : ℝ)) ^ (2 * d) := by
    by_cases hne : Nonempty { x // x ∈ X }
    · obtain ⟨u, hu⟩ := (exactAPMGraph K X).exists_maximal_degree_vertex
      rw [hu]
      exact apm_overlap_bound hd hK hε0 hε hX.toIsPackingEllipsoidSet u
    · have : (exactAPMGraph K X).maxDegree = 0 := by
        simp [SimpleGraph.maxDegree, Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hne)]
      rw [this]; simp only [Nat.cast_zero]; positivity
  refine ⟨hans, hq_mem, ?_⟩
  have hD_le : ((exactAPMGraph K X).maxDegree : ℝ) + 1 ≤ D := by dsimp [D]; linarith
  have hnn_hd : 0 ≤ hilbertDist K p q :=
    hilbertDist_nonneg (erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hp)
      (erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hq)
  push_cast
  calc (apmSearchExact K X p q start).steps * (((exactAPMGraph K X).maxDegree : ℝ) + 1)
      ≤ (2 + hilbertDist K p q / c) * D :=
        mul_le_mul hsteps_le hD_le (by positivity) (by positivity)
    _ = 2 * D + (D / c) * hilbertDist K p q := by ring
    _ ≤ C + C * hilbertDist K p q := by
        have h1 : 2 * D ≤ C := le_max_left _ _
        have h2 : D / c ≤ C := le_max_right _ _
        nlinarith
    _ = C * (1 + hilbertDist K p q) := by ring

end Papers.arxiv_2607_28885
