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

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core definitions: Canonical Form, Erosion, Hilbert Metric, and Macbeath Regions

This module introduces the foundational geometric objects from Section 2 of
Abdelkader and Mount, *"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`):
- `IsCanonicalForm`: $\gamma$-canonical form $B(\gamma/2) \subseteq K \subseteq B(1/2)$,
- `erosion`: the $\delta$-erosion $K_\delta = (1 - 2\delta/\gamma) K$,
- `rayExit`, `funkDist`, `hilbertDist`, `hilbertBall`: the Funk weak metric, Hilbert metric
  $d_K$, and Hilbert balls $B_K(x, r)$ on $\mathrm{int}(K)$, together with metric axioms
  and straight-segment geodesic additivity,
- `macbeathRegion`: the $\lambda$-scaled Macbeath region $M^\lambda_K(x)$,
- `lambdaP`, `lambdaC`: the packing and covering scaling constants $\lambda_p = 1/(8\sqrt{d})$
  and $\lambda_c = 1/2$.

## Main definitions

* `Papers.arxiv_2607_28885.IsCanonicalForm`
* `Papers.arxiv_2607_28885.erosion`
* `Papers.arxiv_2607_28885.rayExit`
* `Papers.arxiv_2607_28885.funkDist`
* `Papers.arxiv_2607_28885.hilbertDist`
* `Papers.arxiv_2607_28885.hilbertBall`
* `Papers.arxiv_2607_28885.macbeathRegion`
* `Papers.arxiv_2607_28885.lambdaP`
* `Papers.arxiv_2607_28885.lambdaC`

## Main results

* `Papers.arxiv_2607_28885.hilbertDist_eq_half_log_cross_ratio`
* `Papers.arxiv_2607_28885.hilbertDist_triangle`
* `Papers.arxiv_2607_28885.hilbertDist_add_of_mem_segment`
* `Papers.arxiv_2607_28885.macbeathRegion_eq_add_smul_inter`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology
open scoped Pointwise

/-! ### Canonical Form and Erosion -/

/-- A convex body `K` in `ℝᵈ` is in `γ`-canonical form (`0 < γ ≤ 1`) if
`B(0, γ/2) ⊆ K ⊆ B(0, 1/2)`. -/
structure IsCanonicalForm {d : ℕ} (γ : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) : Prop where
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  closedBall_subset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (γ / 2) ⊆ (K : Set _)
  subset_closedBall : (K : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)

namespace IsCanonicalForm

variable {d : ℕ} {γ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}

theorem zero_mem_interior (hK : IsCanonicalForm γ K) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set _) := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (γ / 2) ⊆ (K : Set _) :=
    Metric.ball_subset_closedBall.trans hK.closedBall_subset
  exact mem_interior.2 ⟨Metric.ball 0 (γ / 2), hball, isOpen_ball,
    Metric.mem_ball_self (half_pos hK.γ_pos)⟩

theorem zero_mem (hK : IsCanonicalForm γ K) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ (K : Set _) :=
  interior_subset hK.zero_mem_interior

theorem norm_le_half (hK : IsCanonicalForm γ K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (K : Set _)) : ‖x‖ ≤ 1 / 2 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using hK.subset_closedBall hx

theorem half_γ_le_norm_of_mem_frontier (hK : IsCanonicalForm γ K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (K : Set _)) : γ / 2 ≤ ‖x‖ := by
  by_contra hlt
  push Not at hlt
  have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (γ / 2) := by
    simpa [Metric.mem_ball, dist_zero_right] using hlt
  have hint : x ∈ interior (K : Set _) :=
    mem_interior.2 ⟨Metric.ball 0 (γ / 2),
      Metric.ball_subset_closedBall.trans hK.closedBall_subset, isOpen_ball, hmem⟩
  exact hx.2 hint

theorem diam_le_one (hK : IsCanonicalForm γ K) :
    Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy => ?_
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (hK.norm_le_half hx) (hK.norm_le_half hy)
    _ = 1 := by norm_num

theorem γ_le_diam (hK : IsCanonicalForm γ K) (hd : 1 ≤ d) :
    γ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hp : (γ / 2) • e ∈ (K : Set _) := by
    apply hK.closedBall_subset
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he, abs_of_pos hK.γ_pos]
  have hm : (-(γ / 2)) • e ∈ (K : Set _) := by
    apply hK.closedBall_subset
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he, abs_of_pos hK.γ_pos]
  calc γ = ‖(γ / 2) • e - (-(γ / 2)) • e‖ := by
        rw [← sub_smul, norm_smul, he, mul_one, sub_neg_eq_add, add_halves,
          Real.norm_of_nonneg hK.γ_pos.le]
    _ = dist ((γ / 2) • e) ((-(γ / 2)) • e) := (dist_eq_norm _ _).symm
    _ ≤ Metric.diam (K : Set _) := Metric.dist_le_diam_of_mem K.isBounded hp hm

end IsCanonicalForm

/-- The `δ`-erosion of a `γ`-canonical convex body `K`, defined as `(1 - 2δ/γ) K`. -/
noncomputable def erosion {d : ℕ} (γ δ : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (1 - 2 * δ / γ) • (K : Set _)

theorem mem_erosion_iff {d : ℕ} {γ δ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ erosion γ δ K ↔ ∃ y ∈ (K : Set _), (1 - 2 * δ / γ) • y = x :=
  Iff.rfl

theorem zero_mem_erosion {d : ℕ} {γ δ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (K : Set _)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ erosion γ δ K :=
  ⟨0, h0, smul_zero _⟩

theorem convex_erosion {d : ℕ} (γ δ : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (erosion γ δ K) :=
  K.convex.smul _

theorem isCompact_erosion {d : ℕ} (γ δ : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    IsCompact (erosion γ δ K) :=
  K.isCompact.image (continuous_const_smul _)

theorem erosion_nonempty {d : ℕ} (γ δ : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    (erosion γ δ K).Nonempty :=
  K.nonempty.smul_set

theorem erosion_subset {d : ℕ} {γ δ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (K : Set _))
    (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ γ) :
    erosion γ δ K ⊆ (K : Set _) := by
  rintro x ⟨y, hy, rfl⟩
  have hα0 : 0 ≤ 1 - 2 * δ / γ := sub_nonneg.2 ((div_le_one hγ).2 hδ)
  have hα1 : 1 - 2 * δ / γ ≤ 1 := sub_le_self _ (div_nonneg (by linarith) hγ.le)
  have h := K.convex hy h0 hα0 (sub_nonneg.2 hα1) (by ring)
  simpa using h

theorem erosion_subset_interior {d : ℕ} {γ δ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set _))
    (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : 2 * δ < γ) :
    erosion γ δ K ⊆ interior (K : Set _) := by
  rintro x ⟨y, hy, rfl⟩
  have hα0 : 0 < 1 - 2 * δ / γ := sub_pos.2 ((div_lt_one hγ).2 hδ)
  have hα1 : 1 - 2 * δ / γ < 1 := sub_lt_self _ (div_pos (by linarith) hγ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set c : ℝ := 1 - 2 * δ / γ
  refine mem_interior.2 ⟨Metric.ball (c • y) ((1 - c) * r), ?_, isOpen_ball,
    Metric.mem_ball_self (mul_pos (sub_pos.2 hα1) hr)⟩
  intro z hz
  have hz' : ‖z - c • y‖ < (1 - c) * r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  set w : EuclideanSpace ℝ (Fin d) := (1 - c)⁻¹ • (z - c • y)
  have hw : w ∈ (K : Set _) := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
      (sub_pos.2 hα1).le)]
    exact (inv_mul_lt_iff₀ (sub_pos.2 hα1)).2 hz'
  have hcomb : c • y + (1 - c) • w = z := by
    simp [w, smul_smul, mul_inv_cancel₀ (sub_pos.2 hα1).ne']
  rw [← hcomb]
  exact K.convex hy hw hα0.le (sub_pos.2 hα1).le (by ring)

theorem erosion_anti {d : ℕ} {γ δ₁ δ₂ : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (K : Set _))
    (hγ : 0 < γ) (h12 : δ₁ ≤ δ₂) (hδ₂ : 2 * δ₂ ≤ γ) :
    erosion γ δ₂ K ⊆ erosion γ δ₁ K := by
  rintro x ⟨y, hy, rfl⟩
  set c₁ : ℝ := 1 - 2 * δ₁ / γ
  set c₂ : ℝ := 1 - 2 * δ₂ / γ
  have hc₂ : 0 ≤ c₂ := sub_nonneg.2 ((div_le_one hγ).2 hδ₂)
  have hc12 : c₂ ≤ c₁ := by
    dsimp [c₁, c₂]
    gcongr
  rcases eq_or_lt_of_le (hc₂.trans hc12) with hc1_eq | hc1_pos
  · have hc2_zero : c₂ = 0 := le_antisymm (hc12.trans hc1_eq.symm.le) hc₂
    exact ⟨0, h0, by simp [hc2_zero]⟩
  · refine ⟨(c₂ / c₁) • y, ?_, by dsimp; rw [smul_smul, mul_div_cancel₀ _ hc1_pos.ne']⟩
    have hr0 : 0 ≤ c₂ / c₁ := div_nonneg hc₂ hc1_pos.le
    have hr1 : c₂ / c₁ ≤ 1 := (div_le_one hc1_pos).2 hc12
    have h := K.convex hy h0 hr0 (sub_nonneg.2 hr1) (by ring)
    simpa using h

/-! ### Ray Exit, Funk Weak Metric, and Hilbert Metric -/

/-- Distance parameter along the ray `t ↦ x + t • v` (`t ≥ 0`) until exiting `K`. -/
noncomputable def rayExit {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { t : ℝ | 0 ≤ t ∧ x + t • v ∈ (K : Set _) }

theorem rayExit_set_nonempty {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (v : EuclideanSpace ℝ (Fin d)) :
    { t : ℝ | 0 ≤ t ∧ x + t • v ∈ (K : Set _) }.Nonempty :=
  ⟨0, le_rfl, by simpa using hx⟩

theorem rayExit_set_bddAbove {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    BddAbove { t : ℝ | 0 ≤ t ∧ x + t • v ∈ (K : Set _) } := by
  obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall x
  refine ⟨max R 0 / ‖v‖, ?_⟩
  rintro t ⟨ht, hmem⟩
  have hdist : ‖(x + t • v) - x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hmem
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at hdist
  exact (le_div_iff₀ (norm_pos_iff.2 hv)).2 (hdist.trans (le_max_left R 0))

theorem rayExit_pos {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) (hv : v ≠ 0) :
    0 < rayExit K x v := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  set t₀ : ℝ := (r / 2) / ‖v‖
  have ht₀ : 0 < t₀ := div_pos (half_pos hr) (norm_pos_iff.2 hv)
  have hmem : x + t₀ • v ∈ (K : Set _) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le,
      div_mul_cancel₀ _ (norm_pos_iff.2 hv).ne']
    linarith
  exact ht₀.trans_le (le_csSup (rayExit_set_bddAbove K x hv) ⟨ht₀.le, hmem⟩)

theorem rayExit_nonneg {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0) :
    0 ≤ rayExit K x v :=
  le_csSup (rayExit_set_bddAbove K x hv) ⟨le_rfl, by simpa using hx⟩

theorem add_rayExit_smul_mem {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0) :
    x + rayExit K x v • v ∈ (K : Set _) := by
  have hcl : IsClosed { t : ℝ | 0 ≤ t ∧ x + t • v ∈ (K : Set _) } :=
    isClosed_Ici.inter (K.isCompact.isClosed.preimage (by fun_prop))
  have hmem := hcl.csSup_mem (rayExit_set_nonempty hx v) (rayExit_set_bddAbove K x hv)
  exact hmem.2

theorem add_rayExit_smul_mem_frontier {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0) :
    x + rayExit K x v • v ∈ frontier (K : Set _) := by
  refine ⟨subset_closure (add_rayExit_smul_mem hx hv), ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  set δ : ℝ := (r / 2) / ‖v‖
  have hδ : 0 < δ := div_pos (half_pos hr) (norm_pos_iff.2 hv)
  have hmem : x + (rayExit K x v + δ) • v ∈ (K : Set _) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hδ.le, div_mul_cancel₀ _ (norm_pos_iff.2 hv).ne']
    linarith
  have hle : rayExit K x v + δ ≤ rayExit K x v :=
    le_csSup (rayExit_set_bddAbove K x hv) ⟨add_nonneg (rayExit_nonneg hx hv) hδ.le, hmem⟩
  linarith

theorem add_smul_mem_iff_le_rayExit {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    x + t • v ∈ (K : Set _) ↔ t ≤ rayExit K x v := by
  constructor
  · intro hmem
    exact le_csSup (rayExit_set_bddAbove K x hv) ⟨ht, hmem⟩
  · intro hle
    rcases eq_or_lt_of_le (rayExit_nonneg hx hv) with h0 | hpos
    · have ht0 : t = 0 := le_antisymm (hle.trans h0.symm.le) ht
      simpa [ht0] using hx
    · set α : ℝ := t / rayExit K x v
      have hα0 : 0 ≤ α := div_nonneg ht hpos.le
      have hα1 : α ≤ 1 := (div_le_one hpos).2 hle
      have hcomb : (1 - α) • x + α • (x + rayExit K x v • v) = x + t • v := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne', ← add_assoc, ← add_smul]
        simp
      rw [← hcomb]
      exact K.convex hx (add_rayExit_smul_mem hx hv) (sub_nonneg.2 hα1) hα0 (by ring)

theorem rayExit_le_iff {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0) {b : ℝ} :
    rayExit K x v ≤ b ↔ ∀ t : ℝ, 0 ≤ t → x + t • v ∈ (K : Set _) → t ≤ b := by
  constructor
  · intro hle t ht hmem
    exact ((add_smul_mem_iff_le_rayExit hx hv ht).1 hmem).trans hle
  · intro h
    exact csSup_le (rayExit_set_nonempty hx v) (fun t ⟨ht, hmem⟩ => h t ht hmem)

theorem add_smul_mem_interior_iff_lt_rayExit {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) (hv : v ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    x + t • v ∈ interior (K : Set _) ↔ t < rayExit K x v := by
  constructor
  · intro hint
    refine lt_of_le_of_ne
      ((add_smul_mem_iff_le_rayExit (interior_subset hx) hv ht).1 (interior_subset hint)) ?_
    intro heq
    rw [heq] at hint
    exact (add_rayExit_smul_mem_frontier (interior_subset hx) hv).2 hint
  · intro hlt
    have hpos : 0 < rayExit K x v := rayExit_pos hx hv
    set α : ℝ := t / rayExit K x v
    have hα0 : 0 ≤ α := div_nonneg ht hpos.le
    have hα1 : α < 1 := (div_lt_one hpos).2 hlt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    refine mem_interior.2 ⟨Metric.ball (x + t • v) ((1 - α) * r), ?_, isOpen_ball,
      Metric.mem_ball_self (mul_pos (sub_pos.2 hα1) hr)⟩
    intro z hz
    have hz' : ‖z - (x + t • v)‖ < (1 - α) * r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    set y : EuclideanSpace ℝ (Fin d) := x + (1 - α)⁻¹ • (z - (x + t • v))
    have hy : y ∈ (K : Set _) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (sub_pos.2 hα1).le)]
      exact (inv_mul_lt_iff₀ (sub_pos.2 hα1)).2 hz'
    have hcomb : (1 - α) • y + α • (x + rayExit K x v • v) = z := by
      simp only [y, smul_add, smul_smul, mul_inv_cancel₀ (sub_pos.2 hα1).ne', one_smul]
      rw [div_mul_cancel₀ _ hpos.ne']
      have h1 : (1 - α) • x + α • x = x := by rw [← add_smul]; simp
      calc (1 - α) • x + (z - (x + t • v)) + (α • x + t • v)
          = ((1 - α) • x + α • x) + t • v + (z - (x + t • v)) := by abel
        _ = z := by rw [h1]; abel
    rw [← hcomb]
    exact K.convex hy (add_rayExit_smul_mem (interior_subset hx) hv)
      (sub_pos.2 hα1).le hα0 (by ring)

theorem rayExit_smul_pos {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    rayExit K x (c • v) = rayExit K x v / c := by
  have hcv : c • v ≠ 0 := smul_ne_zero hc.ne' hv
  apply le_antisymm
  · refine csSup_le (rayExit_set_nonempty hx _) ?_
    rintro t ⟨ht, hmem⟩
    rw [smul_smul] at hmem
    have hle : t * c ≤ rayExit K x v :=
      (add_smul_mem_iff_le_rayExit hx hv (mul_nonneg ht hc.le)).1 hmem
    exact (le_div_iff₀ hc).2 hle
  · refine (div_le_iff₀ hc).2 ?_
    refine csSup_le (rayExit_set_nonempty hx _) ?_
    rintro t ⟨ht, hmem⟩
    have hmem' : x + (t / c) • (c • v) ∈ (K : Set _) := by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hmem
    have hle : t / c ≤ rayExit K x (c • v) :=
      (add_smul_mem_iff_le_rayExit hx hcv (div_nonneg ht hc.le)).1 hmem'
    exact (div_le_iff₀ hc).1 hle

theorem rayExit_along_ray {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (hv : v ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ rayExit K x v) :
    rayExit K (x + s • v) v = rayExit K x v - s := by
  have hxs : x + s • v ∈ (K : Set _) := (add_smul_mem_iff_le_rayExit hx hv hs0).2 hs
  apply le_antisymm
  · refine csSup_le (rayExit_set_nonempty hxs v) ?_
    rintro t ⟨ht, hmem⟩
    rw [add_assoc, ← add_smul] at hmem
    have hle := (add_smul_mem_iff_le_rayExit hx hv (add_nonneg hs0 ht)).1 hmem
    linarith
  · refine (add_smul_mem_iff_le_rayExit hxs hv (sub_nonneg.2 hs)).1 ?_
    rw [add_assoc, ← add_smul, add_sub_cancel]
    exact add_rayExit_smul_mem hx hv

theorem rayExit_mono_body {d : ℕ} {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsub : (K₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K₂ : Set (EuclideanSpace ℝ (Fin d))))
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K₁ : Set _)) (hv : v ≠ 0) :
    rayExit K₁ x v ≤ rayExit K₂ x v :=
  csSup_le_csSup (rayExit_set_bddAbove K₂ x hv) (rayExit_set_nonempty hx v)
    (fun _ ht => ⟨ht.1, hsub ht.2⟩)

theorem one_lt_rayExit_sub {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hxy : x ≠ y) :
    1 < rayExit K x (y - x) := by
  have hv : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hmem : x + (1 : ℝ) • (y - x) ∈ interior (K : Set _) := by simpa using hy
  exact (add_smul_mem_interior_iff_lt_rayExit hx hv zero_le_one).1 hmem

theorem rayExit_swap_eq {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hxy : x ≠ y) :
    rayExit K y (x - y) = rayExit K x (x - y) + 1 := by
  have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h1 : 1 ≤ rayExit K y (x - y) := (one_lt_rayExit_sub hy hx hxy.symm).le
  have h := rayExit_along_ray (interior_subset hy) hv zero_le_one h1
  have hxy' : y + (1 : ℝ) • (x - y) = x := by simp
  rw [hxy'] at h
  linarith

/-- The Funk weak distance `F_K(x, y) = ln (|x y'| / |y y'|)` on `int(K)`. -/
noncomputable def funkDist {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = y then 0
  else Real.log (rayExit K x (y - x) / (rayExit K x (y - x) - 1))

/-- The Hilbert metric `d_K(x, y) = (F_K(x, y) + F_K(y, x)) / 2` on `int(K)`. -/
noncomputable def hilbertDist {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (funkDist K x y + funkDist K y x) / 2

/-- The closed Hilbert ball `B_K(x, r) = { y ∈ int(K) | d_K(x, y) ≤ r }`. -/
def hilbertBall {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { y | y ∈ interior (K : Set _) ∧ hilbertDist K x y ≤ r }

theorem mem_hilbertBall_iff {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    y ∈ hilbertBall K x r ↔ y ∈ interior (K : Set _) ∧ hilbertDist K x y ≤ r :=
  Iff.rfl

@[simp]
theorem funkDist_self {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : funkDist K x x = 0 := by
  simp [funkDist]

@[simp]
theorem hilbertDist_self {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : hilbertDist K x x = 0 := by
  simp [hilbertDist]

theorem hilbertDist_comm {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : hilbertDist K x y = hilbertDist K y x := by
  simp [hilbertDist, add_comm]

theorem funkDist_nonneg {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) : 0 ≤ funkDist K x y := by
  by_cases hxy : x = y
  · simp [funkDist, hxy]
  · simp only [funkDist, hxy, ↓reduceIte]
    have hgt : 1 < rayExit K x (y - x) := one_lt_rayExit_sub hx hy hxy
    refine Real.log_nonneg ?_
    rw [one_le_div (sub_pos.2 hgt)]
    linarith

theorem funkDist_pos {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hxy : x ≠ y) : 0 < funkDist K x y := by
  simp only [funkDist, hxy, ↓reduceIte]
  have hgt : 1 < rayExit K x (y - x) := one_lt_rayExit_sub hx hy hxy
  refine Real.log_pos ?_
  rw [one_lt_div (sub_pos.2 hgt)]
  linarith

theorem hilbertDist_nonneg {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) : 0 ≤ hilbertDist K x y :=
  div_nonneg (add_nonneg (funkDist_nonneg hx hy) (funkDist_nonneg hy hx)) zero_le_two

theorem hilbertDist_eq_zero_iff {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) : hilbertDist K x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hxy
  have h1 := funkDist_pos hx hy hxy
  have h2 := funkDist_pos hy hx (Ne.symm hxy)
  unfold hilbertDist at h
  linarith

theorem center_mem_hilbertBall {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ hilbertBall K x r :=
  ⟨hx, by simpa using hr⟩

theorem hilbertBall_subset_interior {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : hilbertBall K x r ⊆ interior (K : Set _) :=
  fun _ hy => hy.1

theorem hilbertBall_subset {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : hilbertBall K x r ⊆ (K : Set _) :=
  (hilbertBall_subset_interior K x r).trans interior_subset

theorem hilbertBall_mono {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    hilbertBall K x r₁ ⊆ hilbertBall K x r₂ :=
  fun _ hy => ⟨hy.1, hy.2.trans h⟩

/-- Explicit cross-ratio formula matching Section 2.1 of the paper: for `x ≠ y` in `int(K)`,
letting `x' = x + rayExit K x (x - y) • (x - y)` and `y' = x + rayExit K x (y - x) • (y - x)`
be the chord endpoints in order `⟨x', x, y, y'⟩`,
`d_K(x, y) = (1/2) ln ((‖x' - y‖ / ‖x' - x‖) * (‖x - y'‖ / ‖y - y'‖))`. -/
theorem hilbertDist_eq_half_log_cross_ratio {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (K : Set _)) (hy : y ∈ interior (K : Set _)) (hxy : x ≠ y) :
    let x' := x + rayExit K x (x - y) • (x - y)
    let y' := x + rayExit K x (y - x) • (y - x)
    hilbertDist K x y =
      (1 / 2) * Real.log ((‖x' - y‖ / ‖x' - x‖) * (‖x - y'‖ / ‖y - y'‖)) := by
  intro x' y'
  have hv : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hvn : 0 < ‖y - x‖ := norm_pos_iff.2 hv
  have hv' : x - y ≠ 0 := sub_ne_zero.2 hxy
  have htp : 1 < rayExit K x (y - x) := one_lt_rayExit_sub hx hy hxy
  have htm : 0 < rayExit K x (x - y) := rayExit_pos hx hv'
  have hswap : rayExit K y (x - y) = rayExit K x (x - y) + 1 := rayExit_swap_eq hx hy hxy
  have h1 : ‖x' - y‖ = (rayExit K x (x - y) + 1) * ‖y - x‖ := by
    have heq : x' - y = (rayExit K x (x - y) + 1) • (x - y) := by
      dsimp [x']; rw [add_smul, one_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  have h2 : ‖x' - x‖ = rayExit K x (x - y) * ‖y - x‖ := by
    have heq : x' - x = rayExit K x (x - y) • (x - y) := by dsimp [x']; abel
    rw [heq, norm_smul, Real.norm_of_nonneg htm.le, norm_sub_rev]
  have h3 : ‖x - y'‖ = rayExit K x (y - x) * ‖y - x‖ := by
    have heq : x - y' = -(rayExit K x (y - x) • (y - x)) := by dsimp [y']; abel
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have h4 : ‖y - y'‖ = (rayExit K x (y - x) - 1) * ‖y - x‖ := by
    have heq : y - y' = -((rayExit K x (y - x) - 1) • (y - x)) := by
      dsimp [y']; rw [sub_smul, one_smul]; abel
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hr1 : ‖x' - y‖ / ‖x' - x‖ = (rayExit K x (x - y) + 1) / rayExit K x (x - y) := by
    rw [h1, h2, mul_div_mul_right _ _ hvn.ne']
  have hr2 : ‖x - y'‖ / ‖y - y'‖ = rayExit K x (y - x) / (rayExit K x (y - x) - 1) := by
    rw [h3, h4, mul_div_mul_right _ _ hvn.ne']
  have hpos1 : 0 < (rayExit K x (x - y) + 1) / rayExit K x (x - y) := by positivity
  have hpos2 : 0 < rayExit K x (y - x) / (rayExit K x (y - x) - 1) :=
    div_pos (by linarith) (sub_pos.2 htp)
  rw [hr1, hr2, Real.log_mul hpos1.ne' hpos2.ne']
  simp only [hilbertDist, funkDist, hxy, Ne.symm hxy, ↓reduceIte, hswap, add_sub_cancel_right]
  ring

/-- Triangle inequality for the Funk weak distance on `int(K)`. -/
theorem funkDist_triangle {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hz : z ∈ interior (K : Set _)) :
    funkDist K x z ≤ funkDist K x y + funkDist K y z := by
  by_cases hxz : x = z
  · subst hxz; simpa using add_nonneg (funkDist_nonneg hx hy) (funkDist_nonneg hy hx)
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hyz : y = z
  · simp [hyz]
  simp only [funkDist, hxz, hxy, hyz, ↓reduceIte]
  set α := rayExit K x (y - x)
  set β := rayExit K y (z - y)
  set γ := rayExit K x (z - x)
  have hα : 1 < α := one_lt_rayExit_sub hx hy hxy
  have hβ : 1 < β := one_lt_rayExit_sub hy hz hyz
  have hγ : 1 < γ := one_lt_rayExit_sub hx hz hxz
  set u := (α - 1) / α
  set v := (β - 1) / β
  have hu0 : 0 < u := div_pos (sub_pos.2 hα) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hv0 : 0 < v := div_pos (sub_pos.2 hβ) (by linarith)
  have hv1 : v < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have huv0 : 0 < u * v := mul_pos hu0 hv0
  have huv1 : u * v < 1 := by nlinarith
  set y' := x + α • (y - x)
  set z'' := y + β • (z - y)
  have hy' : y' ∈ (K : Set _) :=
    add_rayExit_smul_mem (interior_subset hx) (sub_ne_zero.2 (Ne.symm hxy))
  have hz'' : z'' ∈ (K : Set _) :=
    add_rayExit_smul_mem (interior_subset hy) (sub_ne_zero.2 (Ne.symm hyz))
  have hy_eq : y = u • x + (1 - u) • y' := by
    have h1u : 1 - u = 1 / α := by dsimp [u]; field_simp; ring
    rw [h1u]
    dsimp [y']
    rw [smul_add, smul_smul, one_div_mul_cancel (by linarith : α ≠ 0), one_smul]
    have : u • x + (1 / α) • x = x := by rw [← add_smul, ← h1u, add_sub_cancel, one_smul]
    calc y = x + (y - x) := by abel
      _ = (u • x + (1 / α) • x) + (y - x) := by rw [this]
      _ = u • x + ((1 / α) • x + (y - x)) := by abel
  have hz_eq : z = v • y + (1 - v) • z'' := by
    have h1v : 1 - v = 1 / β := by dsimp [v]; field_simp; ring
    rw [h1v]
    dsimp [z'']
    rw [smul_add, smul_smul, one_div_mul_cancel (by linarith : β ≠ 0), one_smul]
    have : v • y + (1 / β) • y = y := by rw [← add_smul, ← h1v, add_sub_cancel, one_smul]
    calc z = y + (z - y) := by abel
      _ = (v • y + (1 / β) • y) + (z - y) := by rw [this]
      _ = v • y + ((1 / β) • y + (z - y)) := by abel
  set a : ℝ := v * (1 - u) / (1 - u * v)
  set b : ℝ := (1 - v) / (1 - u * v)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hv0.le (sub_pos.2 hu1).le) (sub_pos.2 huv1).le
  have hb : 0 ≤ b := div_nonneg (sub_pos.2 hv1).le (sub_pos.2 huv1).le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_eq_one_iff_eq (sub_pos.2 huv1).ne']
    ring
  have hw : a • y' + b • z'' ∈ (K : Set _) := K.convex hy' hz'' ha hb hab
  have hw_eq : a • y' + b • z'' = x + (1 / (1 - u * v)) • (z - x) := by
    have hz_exp : z - x = (1 - u * v) • (a • y' + b • z'' - x) := by
      have h1 : (1 - u * v) * a = v * (1 - u) := mul_div_cancel₀ _ (sub_pos.2 huv1).ne'
      have h2 : (1 - u * v) * b = 1 - v := mul_div_cancel₀ _ (sub_pos.2 huv1).ne'
      rw [smul_sub, smul_add, smul_smul, smul_smul, h1, h2, hz_eq, hy_eq]
      module
    rw [hz_exp, smul_smul, one_div_mul_cancel (sub_pos.2 huv1).ne', one_smul]
    abel
  rw [hw_eq] at hw
  have hγ_ge : 1 / (1 - u * v) ≤ γ :=
    (add_smul_mem_iff_le_rayExit (interior_subset hx) (sub_ne_zero.2 (Ne.symm hxz))
      (div_nonneg zero_le_one (sub_pos.2 huv1).le)).1 hw
  have hratio : γ / (γ - 1) ≤ (α / (α - 1)) * (β / (β - 1)) := by
    have hinv : 1 / γ ≤ 1 - u * v := by
      rw [one_div_le (by linarith : 0 < γ) (sub_pos.2 huv1)]
      exact hγ_ge
    have h1 : u * v ≤ (γ - 1) / γ := by
      have : (γ - 1) / γ = 1 - 1 / γ := by field_simp [(by linarith : γ ≠ 0)]
      linarith
    have h2 : γ / (γ - 1) ≤ 1 / (u * v) := by
      rw [div_le_div_iff₀ (sub_pos.2 hγ) huv0, one_mul]
      have := (le_div_iff₀ (by linarith : 0 < γ)).1 h1
      linarith
    have h3 : 1 / (u * v) = (α / (α - 1)) * (β / (β - 1)) := by
      dsimp [u, v]
      field_simp [(by linarith : α ≠ 0), (by linarith : β ≠ 0),
        (sub_pos.2 hα).ne', (sub_pos.2 hβ).ne']
    exact h2.trans_eq h3
  rw [← Real.log_mul (div_pos (by linarith) (sub_pos.2 hα)).ne'
    (div_pos (by linarith) (sub_pos.2 hβ)).ne']
  exact Real.log_le_log (div_pos (by linarith) (sub_pos.2 hγ)) hratio

/-- Triangle inequality for the Hilbert metric on `int(K)`. -/
theorem hilbertDist_triangle {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hz : z ∈ interior (K : Set _)) :
    hilbertDist K x z ≤ hilbertDist K x y + hilbertDist K y z := by
  have h1 := funkDist_triangle hx hy hz
  have h2 := funkDist_triangle hz hy hx
  unfold hilbertDist
  linarith

/-- Monotonicity of Funk distance under body inclusion `K₁ ⊆ K₂`. -/
theorem funkDist_anti_body {d : ℕ} {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsub : (K₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K₂ : Set (EuclideanSpace ℝ (Fin d))))
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (K₁ : Set _)) (hy : y ∈ interior (K₁ : Set _)) :
    funkDist K₂ x y ≤ funkDist K₁ x y := by
  by_cases hxy : x = y
  · simp [hxy]
  simp only [funkDist, hxy, ↓reduceIte]
  have h1 : 1 < rayExit K₁ x (y - x) := one_lt_rayExit_sub hx hy hxy
  have hle : rayExit K₁ x (y - x) ≤ rayExit K₂ x (y - x) :=
    rayExit_mono_body hsub (interior_subset hx) (sub_ne_zero.2 (Ne.symm hxy))
  have h2 : 1 < rayExit K₂ x (y - x) := h1.trans_le hle
  refine Real.log_le_log (div_pos (by linarith) (sub_pos.2 h2)) ?_
  rw [div_le_div_iff₀ (sub_pos.2 h2) (sub_pos.2 h1)]
  nlinarith

/-- Monotonicity of Hilbert distance under body inclusion `K₁ ⊆ K₂`. -/
theorem hilbertDist_anti_body {d : ℕ} {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hsub : (K₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K₂ : Set (EuclideanSpace ℝ (Fin d))))
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (K₁ : Set _)) (hy : y ∈ interior (K₁ : Set _)) :
    hilbertDist K₂ x y ≤ hilbertDist K₁ x y := by
  have h1 := funkDist_anti_body hsub hx hy
  have h2 := funkDist_anti_body hsub hy hx
  unfold hilbertDist
  linarith

/-- Straight line segments are geodesics for the Funk distance. -/
theorem funkDist_add_of_mem_segment {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hz : z ∈ interior (K : Set _)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let y := (1 - θ) • x + θ • z
    funkDist K x y + funkDist K y z = funkDist K x z := by
  intro y
  have hy : y ∈ interior (K : Set _) :=
    K.convex.interior hx hz (sub_nonneg.2 hθ1) hθ0 (by ring)
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · have hyx : y = x := by simp [y]
    simp [hyx]
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · have hyz : y = z := by simp [y]
    simp [hyz]
  by_cases hxz : x = z
  · have hyx : y = x := by simp [y, hxz, ← add_smul]
    simp [hxz, hyx]
  have hv : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
  have hyx_eq : y - x = θ • (z - x) := by dsimp [y]; module
  have hzy_eq : z - y = (1 - θ) • (z - x) := by dsimp [y]; module
  have hxy : x ≠ y := fun h => hv (by
    have : θ • (z - x) = 0 := by rw [← hyx_eq, h, sub_self]
    exact (smul_eq_zero.1 this).resolve_left hθ_pos.ne')
  have hyz : y ≠ z := fun h => hv (by
    have : (1 - θ) • (z - x) = 0 := by rw [← hzy_eq, h, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_pos.2 hθ_lt1).ne')
  set T := rayExit K x (z - x)
  have hT : 1 < T := one_lt_rayExit_sub hx hz hxz
  have hR1 : rayExit K x (y - x) = T / θ := by
    rw [hyx_eq, rayExit_smul_pos K (interior_subset hx) hv hθ_pos]
  have hR2 : rayExit K y (z - y) = (T - θ) / (1 - θ) := by
    rw [hzy_eq, rayExit_smul_pos K (interior_subset hy) hv (sub_pos.2 hθ_lt1)]
    have hy_ray : y = x + θ • (z - x) := by rw [← hyx_eq]; abel
    rw [hy_ray, rayExit_along_ray (interior_subset hx) hv hθ_pos.le (hθ1.trans hT.le)]
  simp only [funkDist, hxy, hyz, hxz, ↓reduceIte, hR1, hR2]
  have hpos1 : 0 < (T / θ) / (T / θ - 1) := by
    refine div_pos (div_pos (by linarith) hθ_pos) ?_
    rw [sub_pos, one_lt_div hθ_pos]; linarith
  have hpos2 : 0 < ((T - θ) / (1 - θ)) / ((T - θ) / (1 - θ) - 1) := by
    refine div_pos (div_pos (by linarith) (sub_pos.2 hθ_lt1)) ?_
    rw [sub_pos, one_lt_div (sub_pos.2 hθ_lt1)]; linarith
  rw [← Real.log_mul hpos1.ne' hpos2.ne']
  congr 1
  change ((T / θ) / (T / θ - 1)) * (((T - θ) / (1 - θ)) / ((T - θ) / (1 - θ) - 1)) = T / (T - 1)
  have hTθ : T - θ ≠ 0 := by linarith
  have h1θ : 1 - θ ≠ 0 := (sub_pos.2 hθ_lt1).ne'
  have hT1 : T - 1 ≠ 0 := (sub_pos.2 hT).ne'
  have hsub1 : T / θ - 1 = (T - θ) / θ := by field_simp [hθ_pos.ne']
  have hsub2 : (T - θ) / (1 - θ) - 1 = (T - 1) / (1 - θ) := by field_simp [h1θ]; ring
  rw [hsub1, hsub2]
  field_simp [hθ_pos.ne', h1θ, hTθ, hT1]

/-- Straight line segments are geodesics for the Hilbert metric (`d_K(x, y) + d_K(y, z) = d_K(x, z)`
for `y = (1 - θ) • x + θ • z`, `θ ∈ [0, 1]`). -/
theorem hilbertDist_add_of_mem_segment {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hz : z ∈ interior (K : Set _)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let y := (1 - θ) • x + θ • z
    hilbertDist K x y + hilbertDist K y z = hilbertDist K x z := by
  intro y
  have h1 := funkDist_add_of_mem_segment hx hz hθ0 hθ1
  have h2 := funkDist_add_of_mem_segment hz hx (sub_nonneg.2 hθ1) (sub_le_self 1 hθ0)
  have hy' : (1 - (1 - θ)) • z + (1 - θ) • x = y := by
    dsimp [y]; rw [sub_sub_cancel]; abel
  simp only [hy'] at h2
  unfold hilbertDist
  linarith

/-- Along a ray `t ↦ x + t • v`, the Hilbert distance `t ↦ d_K(x, x + t • v)` is continuous on
`[0, rayExit K x v)`. -/
theorem continuousOn_hilbertDist_ray {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) (hv : v ≠ 0) :
    ContinuousOn (fun t : ℝ => hilbertDist K x (x + t • v))
      (Set.Ico 0 (rayExit K x v)) := by
  set Tp := rayExit K x v
  set Tm := rayExit K x (-v)
  have hTp : 0 < Tp := rayExit_pos hx hv
  have hTm : 0 < Tm := rayExit_pos hx (neg_ne_zero.2 hv)
  have hform : Set.EqOn (fun t : ℝ => hilbertDist K x (x + t • v))
      (fun t : ℝ => (1 / 2) * Real.log ((Tp / (Tp - t)) * ((Tm + t) / Tm)))
      (Set.Ico 0 Tp) := by
    intro t ⟨ht0, htTp⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [hTp.ne', hTm.ne']
    · have hne : x ≠ x + t • v := fun h => hv (by
        have : t • v = 0 := by simpa using h.symm
        exact (smul_eq_zero.1 this).resolve_left ht_pos.ne')
      have hyt : x + t • v ∈ interior (K : Set _) :=
        (add_smul_mem_interior_iff_lt_rayExit hx hv ht0).2 htTp
      have hr1 : rayExit K x ((x + t • v) - x) = Tp / t := by
        rw [add_sub_cancel_left, rayExit_smul_pos K (interior_subset hx) hv ht_pos]
      have hr2 : rayExit K (x + t • v) (x - (x + t • v)) = (Tm + t) / t := by
        have hsub : x - (x + t • v) = t • (-v) := by module
        have hswap := rayExit_swap_eq hx hyt hne
        rw [hsub, rayExit_smul_pos K (interior_subset hx) (neg_ne_zero.2 hv) ht_pos] at hswap
        rw [hsub, hswap]
        change Tm / t + 1 = (Tm + t) / t
        field_simp [ht_pos.ne']
      simp only [hilbertDist, funkDist, hne, Ne.symm hne, ↓reduceIte, hr1, hr2]
      have ha : (Tp / t) / (Tp / t - 1) = Tp / (Tp - t) := by
        have : Tp / t - 1 = (Tp - t) / t := by field_simp [ht_pos.ne']
        rw [this]; field_simp [ht_pos.ne', (sub_pos.2 htTp).ne']
      have hb : ((Tm + t) / t) / ((Tm + t) / t - 1) = (Tm + t) / Tm := by
        have : (Tm + t) / t - 1 = Tm / t := by field_simp [ht_pos.ne']; ring
        rw [this]; field_simp [ht_pos.ne', hTm.ne']
      rw [ha, hb, Real.log_mul (div_pos hTp (sub_pos.2 htTp)).ne'
        (div_pos (add_pos hTm ht_pos) hTm).ne']
      ring
  refine ContinuousOn.congr ?_ hform
  refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
  · refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => (sub_pos.2 ht.2).ne')
    · exact (continuousOn_const.add continuousOn_id).div continuousOn_const
        (fun _ _ => hTm.ne')
  · intro t ⟨ht0, htTp⟩
    exact (mul_pos (div_pos hTp (sub_pos.2 htTp)) (div_pos (by linarith) hTm)).ne'

/-! ### Macbeath Regions and Delone Scaling Constants -/

/-- The `λ`-scaled Macbeath region `M^λ_K(x) = x + λ ((K - x) ∩ (x - K))`. -/
def macbeathRegion {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { y | ∃ v : EuclideanSpace ℝ (Fin d),
    x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) ∧ y = x + lam • v }

theorem mem_macbeathRegion_iff {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ macbeathRegion K lam x ↔
      ∃ v : EuclideanSpace ℝ (Fin d),
        x + v ∈ (K : Set _) ∧ x - v ∈ (K : Set _) ∧ y = x + lam • v :=
  Iff.rfl

theorem hilbertDist_eq_half_log_funk {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    (hy : y ∈ interior (K : Set _)) (hxy : x ≠ y) :
    let tp := rayExit K x (y - x)
    let tm := rayExit K x (x - y)
    hilbertDist K x y = (1 / 2) * Real.log (((tm + 1) / tm) * (tp / (tp - 1))) := by
  intro tp tm
  have htp : 1 < tp := one_lt_rayExit_sub hx hy hxy
  have htm : 0 < tm := rayExit_pos hx (sub_ne_zero.2 hxy)
  have hswap : rayExit K y (x - y) = tm + 1 := rayExit_swap_eq hx hy hxy
  simp only [hilbertDist, funkDist, hxy, Ne.symm hxy, ↓reduceIte, hswap, add_sub_cancel_right]
  rw [Real.log_mul (div_pos (by linarith) htm).ne' (div_pos (by linarith) (sub_pos.2 htp)).ne']
  ring

theorem funkDist_eq_log_rayExit {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    funkDist K x y = Real.log (rayExit K x (y - x) / (rayExit K x (y - x) - 1)) := by
  simp [funkDist, hxy]

theorem hilbertDist_eq_avg_funk {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    hilbertDist K x y = (funkDist K x y + funkDist K y x) / 2 := by
  rfl

theorem macbeathRegion_eq_add_smul_inter {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    macbeathRegion K lam x =
      (fun v => x + lam • v) '' (((K : Set _) - {x}) ∩ ({x} - (K : Set _))) := by
  ext y
  constructor
  · rintro ⟨v, h1, h2, rfl⟩
    refine ⟨v, ⟨?_, ?_⟩, rfl⟩
    · exact ⟨x + v, h1, x, rfl, by simp⟩
    · exact ⟨x, rfl, x - v, h2, by simp⟩
  · rintro ⟨v, ⟨⟨k1, hk1, w1, hmem1, hv1⟩, ⟨w2, hmem2, k2, hk2, hv2⟩⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hmem1 hmem2
    subst w1; subst w2
    dsimp at hv1 hv2
    refine ⟨v, ?_, ?_, rfl⟩
    · have : x + v = k1 := by rw [← hv1]; abel
      rwa [this]
    · have : x - v = k2 := by rw [← hv2]; abel
      rwa [this]

theorem center_mem_macbeathRegion {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) (lam : ℝ) :
    x ∈ macbeathRegion K lam x :=
  ⟨0, by simpa using hx, by simpa using hx, by simp⟩

theorem macbeathRegion_zero {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) :
    macbeathRegion K 0 x = {x} := by
  ext y
  constructor
  · rintro ⟨_, _, _, rfl⟩; simp
  · rintro rfl; exact center_mem_macbeathRegion hx 0

theorem macbeathRegion_one_eq_inter_reflect {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    macbeathRegion K 1 x = (K : Set _) ∩ ((fun k => (2 : ℝ) • x - k) '' (K : Set _)) := by
  ext y
  constructor
  · rintro ⟨v, h1, h2, rfl⟩
    rw [one_smul]
    refine ⟨h1, x - v, h2, by dsimp; module⟩
  · rintro ⟨hy, k, hk, hyk⟩
    dsimp at hyk
    refine ⟨y - x, by simpa using hy, ?_, by module⟩
    have : x - (y - x) = k := by rw [← hyk]; module
    rwa [this]

theorem mem_macbeathRegion_of_pos {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam : 0 < lam) {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ macbeathRegion K lam x ↔
      x + lam⁻¹ • (y - x) ∈ (K : Set _) ∧ x - lam⁻¹ • (y - x) ∈ (K : Set _) := by
  constructor
  · rintro ⟨v, h1, h2, rfl⟩
    have hv : lam⁻¹ • (x + lam • v - x) = v := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [hv]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨lam⁻¹ • (y - x), h1, h2, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]; abel

theorem macbeathRegion_subset {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (K : Set _)) :
    macbeathRegion K lam x ⊆ (K : Set _) := by
  rintro y ⟨v, h1, _, rfl⟩
  have hcomb : (1 - lam) • x + lam • (x + v) = x + lam • v := by
    rw [smul_add, ← add_assoc, ← add_smul]; simp
  rw [← hcomb]
  exact K.convex hx h1 (sub_nonneg.2 hlam1) hlam0 (by ring)

theorem macbeathRegion_mono {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K : Set _)) :
    macbeathRegion K lam₁ x ⊆ macbeathRegion K lam₂ x := by
  rintro y ⟨v, h1, h2, rfl⟩
  rcases eq_or_lt_of_le (h0.trans hle) with h2zero | h2pos
  · have h1zero : lam₁ = 0 := le_antisymm (hle.trans h2zero.symm.le) h0
    rw [h1zero, zero_smul, add_zero]
    exact center_mem_macbeathRegion hx lam₂
  · set r : ℝ := lam₁ / lam₂
    have hr0 : 0 ≤ r := div_nonneg h0 h2pos.le
    have hr1 : r ≤ 1 := (div_le_one h2pos).2 hle
    refine ⟨r • v, ?_, ?_, by rw [smul_smul, mul_div_cancel₀ _ h2pos.ne']⟩
    · have hcomb : (1 - r) • x + r • (x + v) = x + r • v := by
        rw [smul_add, ← add_assoc, ← add_smul]; simp
      rw [← hcomb]
      exact K.convex hx h1 (sub_nonneg.2 hr1) hr0 (by ring)
    · have hcomb : (1 - r) • x + r • (x - v) = x - r • v := by
        rw [smul_sub, ← add_sub_assoc, ← add_smul]; simp
      rw [← hcomb]
      exact K.convex hx h2 (sub_nonneg.2 hr1) hr0 (by ring)

theorem macbeathRegion_scale {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    macbeathRegion K (a * b) x = (fun y => x + a • (y - x)) '' macbeathRegion K b x := by
  ext z
  constructor
  · rintro ⟨v, h1, h2, rfl⟩
    refine ⟨x + b • v, ⟨v, h1, h2, rfl⟩, by dsimp; module⟩
  · rintro ⟨_, ⟨v, h1, h2, rfl⟩, rfl⟩
    refine ⟨v, h1, h2, by dsimp; module⟩

theorem macbeathRegion_symm {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ macbeathRegion K lam x) :
    (2 : ℝ) • x - y ∈ macbeathRegion K lam x := by
  rcases hy with ⟨v, h1, h2, rfl⟩
  refine ⟨-v, by simpa [sub_eq_add_neg] using h2, by simpa using h1, by module⟩

theorem convex_macbeathRegion {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (macbeathRegion K lam x) := by
  rintro y₁ ⟨v₁, h1a, h1b, rfl⟩ y₂ ⟨v₂, h2a, h2b, rfl⟩ a b ha hb hab
  refine ⟨a • v₁ + b • v₂, ?_, ?_, ?_⟩
  · have : x + (a • v₁ + b • v₂) = a • (x + v₁) + b • (x + v₂) := by
      calc x + (a • v₁ + b • v₂) = (a + b) • x + (a • v₁ + b • v₂) := by rw [hab, one_smul]
        _ = a • (x + v₁) + b • (x + v₂) := by module
    rw [this]; exact K.convex h1a h2a ha hb hab
  · have : x - (a • v₁ + b • v₂) = a • (x - v₁) + b • (x - v₂) := by
      calc x - (a • v₁ + b • v₂) = (a + b) • x - (a • v₁ + b • v₂) := by rw [hab, one_smul]
        _ = a • (x - v₁) + b • (x - v₂) := by module
    rw [this]; exact K.convex h1b h2b ha hb hab
  · calc a • (x + lam • v₁) + b • (x + lam • v₂)
        = (a + b) • x + lam • (a • v₁ + b • v₂) := by module
      _ = x + lam • (a • v₁ + b • v₂) := by rw [hab, one_smul]

theorem isCompact_macbeathRegion {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (macbeathRegion K lam x) := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := (K : Set (EuclideanSpace ℝ (Fin d)))
  have h1 : IsCompact ((S - {x}) ∩ ({x} - S)) := by
    have hK1 : IsCompact (S - {x}) := by
      have : S - {x} = (fun k => k - x) '' S := by ext z; simp
      rw [this]; exact K.isCompact.image (continuous_id.sub continuous_const)
    have hK2 : IsClosed ({x} - S) := by
      have : ({x} - S) = (fun k => x - k) '' S := by ext z; simp
      rw [this]; exact (K.isCompact.image (continuous_const.sub continuous_id)).isClosed
    exact hK1.inter_right hK2
  rw [macbeathRegion_eq_add_smul_inter]
  exact h1.image (continuous_const.add (continuous_const_smul lam))

/-- Packing scaling factor `λ_p = 1 / (8 √d)` from Section 3.2. -/
noncomputable abbrev lambdaP (d : ℕ) : ℝ := 1 / (8 * Real.sqrt d)

/-- Covering scaling factor `λ_c = 1 / 2` from Section 3.2. -/
noncomputable abbrev lambdaC : ℝ := 1 / 2

theorem lambdaP_pos {d : ℕ} (hd : 1 ≤ d) : 0 < lambdaP d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  positivity

theorem lambdaP_le_one_eighth {d : ℕ} (hd : 1 ≤ d) : lambdaP d ≤ 1 / 8 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  dsimp [lambdaP]
  gcongr
  nlinarith

theorem lambdaP_lt_one_fifth {d : ℕ} (hd : 1 ≤ d) : lambdaP d < 1 / 5 :=
  (lambdaP_le_one_eighth hd).trans_lt (by norm_num)

theorem lambdaP_lt_one {d : ℕ} (hd : 1 ≤ d) : lambdaP d < 1 :=
  (lambdaP_le_one_eighth hd).trans_lt (by norm_num)

theorem sqrt_mul_lambdaP {d : ℕ} (hd : 1 ≤ d) : Real.sqrt d * lambdaP d = 1 / 8 := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  dsimp [lambdaP]
  field_simp [hsd_pos.ne']

theorem lambdaP_div_sqrt (d : ℕ) : lambdaP d / Real.sqrt d = 1 / (8 * (d : ℝ)) := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  dsimp [lambdaP]
  calc 1 / (8 * Real.sqrt d) / Real.sqrt d
      = 1 / (8 * (Real.sqrt d * Real.sqrt d)) := by ring
    _ = 1 / (8 * (d : ℝ)) := by rw [Real.mul_self_sqrt hd_nn]

end Papers.arxiv_2607_28885
