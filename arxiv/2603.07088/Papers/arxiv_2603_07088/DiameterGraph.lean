module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2603_07088.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Structural Properties of Extremal Diameter Graphs

This module formalizes Section 1 (`thr:structure_diametergraph`) and the graph-theoretic core of
Section 2 (`lem:hopf_Pannwitz1` through `lem:NoC4`) of `arXiv:2603.07088`:

- **Hopf–Pannwitz theorem** (`lem:hopf_Pannwitz1`): `hopf_pannwitz_middle_neighbor_degree_one`,
  `hopf_pannwitz_no_three_nontrivial_neighbors`, `hopf_pannwitz_edge_bound`, and specialization to
  `diameterGraph z`.
- **Minimum degree $\ge 1$** (`lem:degge1`): `exists_diam_pair_of_isMaximizer`,
  `degree_pos_of_isMaximizer`.
- **Extreme points & general position** (`prop:extreme_point_of_conv_1`):
  `mem_extremePoints_convexHull_of_isMaximizer`, `no_three_collinear_of_isMaximizer`.
- **Connectivity** (`lem:conn`): `diameterGraph_connected_of_isMaximizer`.
- **Thrackle intersection & no even cycles** (`lem:DiametersIntersect`, `lem:NoC4`):
  `diameter_segments_intersect`, `diameterGraph_no_even_cycle`.
- **Woodall / structure theorem** (`thm:Woodall`, `thr:structure_diametergraph`):
  `diameterGraph_isCaterpillar_or_isOddCycleWithPendants`,
  `diameterGraph_isUnicyclic_or_isCaterpillar`.

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - `\label{thr:structure_diametergraph}`: `diameterGraph_isUnicyclic_or_isCaterpillar`
  - `\label{lem:hopf_Pannwitz1}`: `hopf_pannwitz_edge_bound`,
    `hopf_pannwitz_middle_neighbor_degree_one`, `hopf_pannwitz_no_three_nontrivial_neighbors`
  - `\label{lem:degge1}`: `exists_diam_pair_of_isMaximizer`, `degree_pos_of_isMaximizer`
  - `\label{prop:extreme_point_of_conv_1}`: `mem_extremePoints_convexHull_of_isMaximizer`,
    `no_three_collinear_of_isMaximizer`
  - `\label{lem:conn}`: `diameterGraph_connected_of_isMaximizer`
  - `\label{lem:DiametersIntersect}`: `diameter_segments_intersect`
  - `\label{thm:Woodall}`: `diameterGraph_isCaterpillar_or_isOddCycleWithPendants`
  - `\label{lem:NoC4}`: `diameterGraph_no_even_cycle`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Hopf–Pannwitz Edge Bound (`lem:hopf_Pannwitz1`) -/

/-- The maximum-distance graph on a planar point configuration `z : Fin n → ℂ` at distance `d`:
two distinct indices `i` and `j` are adjacent iff `‖z i - z j‖ = d`. -/
def maxDistGraph {n : ℕ} (z : Fin n → ℂ) (d : ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j ↦ ‖z i - z j‖ = d

/-- Definitional unfolding of `maxDistGraph`. -/
theorem maxDistGraph_def {n : ℕ} (z : Fin n → ℂ) (d : ℝ) :
    maxDistGraph z d = SimpleGraph.fromRel (fun i j ↦ ‖z i - z j‖ = d) := by rfl

@[simp, grind =] theorem maxDistGraph_adj {n : ℕ} (z : Fin n → ℂ) (d : ℝ) (i j : Fin n) :
    (maxDistGraph z d).Adj i j ↔ i ≠ j ∧ ‖z i - z j‖ = d := by
  rw [maxDistGraph_def, SimpleGraph.fromRel_adj, norm_sub_rev (z j) (z i), or_self]

/-- For `d = 2`, `diameterGraph z` coincides with `maxDistGraph z 2`. -/
theorem diameterGraph_eq_maxDistGraph {n : ℕ} (z : Fin n → ℂ) :
    diameterGraph z = maxDistGraph z 2 := by
  ext i j; simp [diameterGraph_adj, maxDistGraph_adj]

private theorem norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private theorem forall_adj_eq_of_middle {n : ℕ} {z : Fin n → ℂ} (hinj : Function.Injective z)
    {d : ℝ} (hd : 0 < d) (hdist : ∀ i j : Fin n, ‖z i - z j‖ ≤ d)
    {v u₁ u₂ uMid : Fin n} (hv1 : (maxDistGraph z d).Adj v u₁)
    (hv2 : (maxDistGraph z d).Adj v u₂) (hvm : (maxDistGraph z d).Adj v uMid)
    (him1 : ((z u₁ - z v) * starRingEnd ℂ (z uMid - z v)).im < 0)
    (him2 : 0 < ((z u₂ - z v) * starRingEnd ℂ (z uMid - z v)).im) :
    ∀ q : Fin n, (maxDistGraph z d).Adj uMid q → q = v := by
  rw [maxDistGraph_adj] at hv1 hv2 hvm
  set e : ℂ := z uMid - z v
  have he_norm : ‖e‖ = d := by simpa [e, norm_sub_rev] using hvm.2
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact hd.ne')
  have he_mul_conj : e * starRingEnd ℂ e = ((d ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm, Complex.ofReal_pow]
  have hrot_im : ∀ a : ℂ, (a / e).im = (a * starRingEnd ℂ e).im / d ^ 2 := by
    intro a
    have hdiv : a / e = (a * starRingEnd ℂ e) / ((d ^ 2 : ℝ) : ℂ) := by
      have hstar_ne : starRingEnd ℂ e ≠ 0 := by
        intro h; apply he_ne; simpa using congrArg (starRingEnd ℂ) h
      rw [← he_mul_conj, mul_div_mul_right _ _ hstar_ne]
    rw [hdiv, Complex.div_ofReal_im]
  have hunit_re_lt : ∀ {u : Fin n}, ‖z u - z v‖ = d → ((z u - z v) / e).im ≠ 0 →
      ‖(z u - z v) / e‖ = 1 ∧ ((z u - z v) / e).re < 1 := by
    intro u huv him
    set w := (z u - z v) / e
    have hw_norm : ‖w‖ = 1 := by rw [norm_div, huv, he_norm, div_self hd.ne']
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      simpa [hw_norm] using (norm_sq_eq_re_sq_add_im_sq w).symm
    have hlt1 : w.re < 1 := by
      by_contra hle; push Not at hle
      have : 1 ≤ w.re ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hle hle
      linarith [sq_pos_iff.mpr him]
    exact ⟨hw_norm, hlt1⟩
  set w₁ := (z u₁ - z v) / e
  set w₂ := (z u₂ - z v) / e
  have hw₁_im : w₁.im < 0 := by rw [hrot_im]; exact div_neg_of_neg_of_pos him1 (sq_pos_of_pos hd)
  have hw₂_im : 0 < w₂.im := by rw [hrot_im]; exact div_pos him2 (sq_pos_of_pos hd)
  have ⟨hw₁_norm, hw₁_re⟩ := hunit_re_lt (by simpa [norm_sub_rev] using hv1.2) hw₁_im.ne
  have ⟨hw₂_norm, hw₂_re⟩ := hunit_re_lt (by simpa [norm_sub_rev] using hv2.2) hw₂_im.ne'
  have hw₁_sq : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq w₁]
    change ‖(z u₁ - z v) / e‖ ^ 2 = 1
    rw [hw₁_norm, one_pow]
  have hw₂_sq : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq w₂]
    change ‖(z u₂ - z v) / e‖ ^ 2 = 1
    rw [hw₂_norm, one_pow]
  intro q hq; by_contra hqv
  rw [maxDistGraph_adj] at hq
  set p := (z q - z v) / e
  have hp_ne : p ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hinj.ne hqv)) he_ne
  have hp_sub1 : ‖p - 1‖ = 1 := by
    have hsub : p - 1 = (z q - z uMid) / e := by
      rw [show p = (z q - z v) / e from rfl, show (1 : ℂ) = e / e from (div_self he_ne).symm,
        ← sub_div, show (z q - z v) - e = z q - z uMid by simp [e]]
    rw [hsub, norm_div, show ‖z q - z uMid‖ = d by simpa [norm_sub_rev] using hq.2,
      he_norm, div_self hd.ne']
  have hp_sub1_sq : (p.re - 1) ^ 2 + p.im ^ 2 = 1 := by
    have h := norm_sq_eq_re_sq_add_im_sq (p - 1)
    rw [hp_sub1, one_pow, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero] at h
    exact h.symm
  have hp_pos_sq : 0 < p.re ^ 2 + p.im ^ 2 := by
    rw [← norm_sq_eq_re_sq_add_im_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
  have hp_re_pos : 0 < p.re := by nlinarith
  have hp_w : ∀ {u : Fin n} (w : ℂ), w = (z u - z v) / e →
      (p.re - w.re) ^ 2 + (p.im - w.im) ^ 2 ≤ 1 := by
    intro u w hw
    have hnorm : ‖p - w‖ ≤ 1 := by
      have hsub : p - w = (z q - z u) / e := by simp only [p, hw]; ring
      rw [hsub, norm_div, he_norm, div_le_one hd]; exact hdist q u
    have h := norm_sq_eq_re_sq_add_im_sq (p - w)
    rw [Complex.sub_re, Complex.sub_im] at h
    have hle1 : ‖p - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p - w)]
    linarith
  rcases le_or_gt 0 p.im with hpim | hpim
  · have hp_w1 := hp_w w₁ rfl
    have hid : (p.re - w₁.re) ^ 2 + (p.im - w₁.im) ^ 2 =
        1 + 2 * p.re * (1 - w₁.re) + 2 * p.im * (-w₁.im) := by
      linarith [hp_sub1_sq, hw₁_sq, show (p.re - w₁.re) ^ 2 + (p.im - w₁.im) ^ 2 -
        ((p.re - 1) ^ 2 + p.im ^ 2) - (w₁.re ^ 2 + w₁.im ^ 2 - 1) =
        2 * p.re * (1 - w₁.re) + 2 * p.im * (-w₁.im) by ring]
    have hpos1 : 0 < 2 * p.re * (1 - w₁.re) :=
      mul_pos (mul_pos zero_lt_two hp_re_pos) (sub_pos.mpr hw₁_re)
    have hnn2 : 0 ≤ 2 * p.im * (-w₁.im) :=
      mul_nonneg (mul_nonneg zero_le_two hpim) (neg_nonneg.mpr hw₁_im.le)
    linarith
  · have hp_w2 := hp_w w₂ rfl
    have hid : (p.re - w₂.re) ^ 2 + (p.im - w₂.im) ^ 2 =
        1 + 2 * p.re * (1 - w₂.re) + 2 * (-p.im) * w₂.im := by
      linarith [hp_sub1_sq, hw₂_sq, show (p.re - w₂.re) ^ 2 + (p.im - w₂.im) ^ 2 -
        ((p.re - 1) ^ 2 + p.im ^ 2) - (w₂.re ^ 2 + w₂.im ^ 2 - 1) =
        2 * p.re * (1 - w₂.re) + 2 * (-p.im) * w₂.im by ring]
    have hpos1 : 0 < 2 * p.re * (1 - w₂.re) :=
      mul_pos (mul_pos zero_lt_two hp_re_pos) (sub_pos.mpr hw₂_re)
    have hnn2 : 0 ≤ 2 * (-p.im) * w₂.im :=
      mul_nonneg (mul_nonneg zero_le_two (neg_nonneg.mpr hpim.le)) hw₂_im.le
    linarith

/-- **Hopf–Pannwitz middle-neighbor lemma**: if `uMid` is a neighbor of `v` in `maxDistGraph z d`
lying strictly between two other neighbors `u₁` and `u₂` of `v` around `z v`, then `uMid` has
degree `1` (its only neighbor is `v`). -/
theorem hopf_pannwitz_middle_neighbor_degree_one {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) {d : ℝ} (hd : 0 < d) (hdist : ∀ i j : Fin n, ‖z i - z j‖ ≤ d)
    [DecidableRel (maxDistGraph z d).Adj] {v u₁ u₂ uMid : Fin n}
    (hv1 : (maxDistGraph z d).Adj v u₁) (hv2 : (maxDistGraph z d).Adj v u₂)
    (hvm : (maxDistGraph z d).Adj v uMid)
    (him1 : ((z u₁ - z v) * starRingEnd ℂ (z uMid - z v)).im < 0)
    (him2 : 0 < ((z u₂ - z v) * starRingEnd ℂ (z uMid - z v)).im) :
    ((maxDistGraph z d).neighborFinset uMid).card = 1 := by
  have hall := forall_adj_eq_of_middle hinj hd hdist hv1 hv2 hvm him1 him2
  have hset : (maxDistGraph z d).neighborFinset uMid = {v} := by
    ext q; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨hall q, fun h ↦ h ▸ hvm.symm⟩
  rw [hset, Finset.card_singleton]

/-- No vertex in `maxDistGraph z d` has three distinct neighbors each having nontrivial neighbor
sets (i.e., degree at least `2`). -/
theorem hopf_pannwitz_no_three_nontrivial_neighbors {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) {d : ℝ} (hd : 0 < d) (hdist : ∀ i j : Fin n, ‖z i - z j‖ ≤ d)
    (v u₁ u₂ u₃ : Fin n) (hv1 : (maxDistGraph z d).Adj v u₁)
    (hv2 : (maxDistGraph z d).Adj v u₂) (hv3 : (maxDistGraph z d).Adj v u₃)
    (hn1 : ((maxDistGraph z d).neighborSet u₁).Nontrivial)
    (hn2 : ((maxDistGraph z d).neighborSet u₂).Nontrivial)
    (hn3 : ((maxDistGraph z d).neighborSet u₃).Nontrivial) :
    u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  by_contra hne; push Not at hne; rcases hne with ⟨h12, h13, h23⟩
  have hnot_deg1 : ∀ {u : Fin n}, ((maxDistGraph z d).neighborSet u).Nontrivial →
      ¬ ∀ q : Fin n, (maxDistGraph z d).Adj u q → q = v := by
    rintro u ⟨a, ha, b, hb, hab⟩ hfor; exact hab ((hfor a ha).trans (hfor b hb).symm)
  have hmid : ∀ {a b m : Fin n}, (maxDistGraph z d).Adj v a → (maxDistGraph z d).Adj v b →
      (maxDistGraph z d).Adj v m → ((maxDistGraph z d).neighborSet m).Nontrivial →
      ((z a - z v) * starRingEnd ℂ (z m - z v)).im < 0 →
      0 < ((z b - z v) * starRingEnd ℂ (z m - z v)).im → False :=
    fun ha hb hm hnm him1 him2 ↦
      hnot_deg1 hnm (forall_adj_eq_of_middle hinj hd hdist ha hb hm him1 him2)
  have ha_norm : ∀ {u : Fin n}, (maxDistGraph z d).Adj v u → ‖z u - z v‖ = d := by
    intro u hu; rw [maxDistGraph_adj] at hu; simpa [norm_sub_rev] using hu.2
  have him_ne : ∀ r s : Fin n, r ≠ s → ‖z r - z v‖ = d → ‖z s - z v‖ = d →
      ((z r - z v) * starRingEnd ℂ (z s - z v)).im ≠ 0 := by
    intro r s hrs hr hs him0
    set w := (z r - z v) * starRingEnd ℂ (z s - z v)
    have hw_norm : ‖w‖ = d ^ 2 := by
      rw [show w = (z r - z v) * starRingEnd ℂ (z s - z v) from rfl, norm_mul,
        Complex.norm_conj, hr, hs, sq]
    have hw_sq : w.re ^ 2 + w.im ^ 2 = d ^ 4 := by
      have h := norm_sq_eq_re_sq_add_im_sq w; rw [hw_norm] at h
      linarith [show (d ^ 2) ^ 2 = d ^ 4 by ring]
    have hdiff_sq : ‖(z r - z v) - (z s - z v)‖ ^ 2 ≤ d ^ 2 := by
      rw [show (z r - z v) - (z s - z v) = z r - z s by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdist r s) 2
    have hre_ge : d ^ 2 / 2 ≤ w.re := by
      have h1 := norm_sq_eq_re_sq_add_im_sq ((z r - z v) - (z s - z v))
      have h2 := norm_sq_eq_re_sq_add_im_sq (z r - z v)
      have h3 := norm_sq_eq_re_sq_add_im_sq (z s - z v)
      have hw_re : w.re = (z r - z v).re * (z s - z v).re + (z r - z v).im * (z s - z v).im := by
        simp [w]; ring
      have hid : ((z r - z v).re - (z s - z v).re) ^ 2 + ((z r - z v).im - (z s - z v).im) ^ 2 =
          ((z r - z v).re ^ 2 + (z r - z v).im ^ 2) +
            ((z s - z v).re ^ 2 + (z s - z v).im ^ 2) - 2 * w.re := by rw [hw_re]; ring
      rw [hr] at h2; rw [hs] at h3; rw [Complex.sub_re, Complex.sub_im] at h1; linarith
    have hre_pos : 0 < w.re := lt_of_lt_of_le (div_pos (sq_pos_of_pos hd) zero_lt_two) hre_ge
    have hre_eq : w.re = d ^ 2 :=
      (sq_eq_sq₀ hre_pos.le (sq_nonneg d)).mp (by rw [him0] at hw_sq; linarith)
    have hw_eq : w = ((d ^ 2 : ℝ) : ℂ) := Complex.ext hre_eq him0
    have hmul : (z r - z v) * starRingEnd ℂ (z s - z v) =
        (z s - z v) * starRingEnd ℂ (z s - z v) := by
      rw [show (z r - z v) * starRingEnd ℂ (z s - z v) = w from rfl, hw_eq, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hs, Complex.ofReal_pow]
    have hs_ne : starRingEnd ℂ (z s - z v) ≠ 0 := by
      intro h; apply norm_ne_zero_iff.mp (by rw [hs]; exact hd.ne')
      simpa using congrArg (starRingEnd ℂ) h
    exact hrs (hinj (sub_left_inj.mp (mul_right_cancel₀ hs_ne hmul)))
  have hx₂_ne := him_ne u₂ u₁ h12.symm (ha_norm hv2) (ha_norm hv1)
  have hx₃_ne := him_ne u₃ u₁ h13.symm (ha_norm hv3) (ha_norm hv1)
  have hy_ne := him_ne u₃ u₂ h23.symm (ha_norm hv3) (ha_norm hv2)
  have him_swap : ∀ p q : ℂ, (p * starRingEnd ℂ q).im = -(q * starRingEnd ℂ p).im := by
    intro p q; simp; ring
  rcases lt_or_gt_of_ne hx₂_ne with hx₂ | hx₂ <;> rcases lt_or_gt_of_ne hx₃_ne with hx₃ | hx₃
  · rcases lt_or_gt_of_ne hy_ne with hy | hy
    · exact hmid hv3 hv1 hv2 hn2 hy (by rw [him_swap]; exact neg_pos.mpr hx₂)
    · exact hmid hv2 hv1 hv3 hn3 (by rw [him_swap]; exact neg_lt_zero.mpr hy)
        (by rw [him_swap]; exact neg_pos.mpr hx₃)
  · exact hmid hv2 hv3 hv1 hn1 hx₂ hx₃
  · exact hmid hv3 hv2 hv1 hn1 hx₃ hx₂
  · rcases lt_or_gt_of_ne hy_ne with hy | hy
    · exact hmid hv1 hv2 hv3 hn3 (by rw [him_swap]; exact neg_lt_zero.mpr hx₃)
        (by rw [him_swap]; exact neg_pos.mpr hy)
    · exact hmid hv1 hv3 hv2 hn2 (by rw [him_swap]; exact neg_lt_zero.mpr hx₂) hy

/-- **Hopf–Pannwitz edge bound** (for positive distance `d > 0`): an injective set of `n` points
in the plane with pairwise distances `≤ d` determines at most `n` pairs at distance `d`. -/
theorem hopf_pannwitz_edge_bound_of_pos {n : ℕ} {z : Fin n → ℂ} (hinj : Function.Injective z)
    {d : ℝ} (hd : 0 < d) (hdist : ∀ i j : Fin n, ‖z i - z j‖ ≤ d)
    [DecidableRel (maxDistGraph z d).Adj] :
    (maxDistGraph z d).edgeFinset.card ≤ n := by
  classical
  let G := maxDistGraph z d
  let V₁ : Finset (Fin n) := Finset.univ.filter fun v ↦ G.degree v = 1
  let N₁ : Fin n → Finset (Fin n) := fun v ↦ (G.neighborFinset v).filter fun u ↦ G.degree u = 1
  let N₂ : Fin n → Finset (Fin n) := fun v ↦ (G.neighborFinset v).filter fun u ↦ G.degree u ≠ 1
  have hN₂_card : ∀ v : Fin n, (N₂ v).card ≤ 2 := by
    intro v; by_contra hgt; push Not at hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (N₂ v).card)
    have hpos_erase : 0 < ((N₂ v).erase u₁ |>.erase u₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hu₂⟩),
        Finset.card_erase_of_mem hu₁]
      omega
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos_erase
    have h32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃).1
    have h31 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
    have hu₃' : u₃ ∈ N₂ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2
    have hnt : ∀ {u : Fin n}, u ∈ N₂ v → G.Adj v u ∧ (G.neighborSet u).Nontrivial := by
      intro u hu; obtain ⟨huN, hune⟩ := Finset.mem_filter.mp hu
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp huN
      have hcard : 2 ≤ (G.neighborFinset u).card := by
        have := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hvu.symm⟩
        rw [← G.card_neighborFinset_eq_degree] at hune; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u).card)
      exact ⟨hvu, ⟨a, (G.mem_neighborFinset u a).mp ha, b, (G.mem_neighborFinset u b).mp hb, hab⟩⟩
    rcases hopf_pannwitz_no_three_nontrivial_neighbors hinj hd hdist v u₁ u₂ u₃
        (hnt hu₁).1 (hnt hu₂).1 (hnt hu₃').1 (hnt hu₁).2 (hnt hu₂).2 (hnt hu₃').2 with
      h | h | h
    · exact h12 h
    · exact h31 h.symm
    · exact h32 h.symm
  have hdeg_split : ∀ v : Fin n, G.degree v ≤ (N₁ v).card + 2 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset v) (p := fun u ↦ G.degree u = 1)]
    exact Nat.add_le_add_left (hN₂_card v) _
  have hN₁_sum : ∑ v : Fin n, (N₁ v).card = V₁.card := by
    have hterm_v : ∀ v : Fin n, (N₁ v).card =
        ∑ u : Fin n, if G.Adj v u ∧ G.degree u = 1 then 1 else 0 := fun v ↦ by
      have hset : N₁ v = Finset.univ.filter fun u ↦ G.Adj v u ∧ G.degree u = 1 := by
        ext u; simp [N₁, G.mem_neighborFinset]
      rw [hset, Finset.card_filter]
    simp_rw [hterm_v]
    rw [Finset.sum_comm]
    have hterm_u : ∀ u : Fin n,
        (∑ v : Fin n, if G.Adj v u ∧ G.degree u = 1 then 1 else 0) =
          if u ∈ V₁ then 1 else 0 := fun u ↦ by
      by_cases hu : G.degree u = 1
      · have huV : u ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd huV h)]
        calc ∑ v : Fin n, (if G.Adj v u ∧ G.degree u = 1 then 1 else 0)
            = ∑ v : Fin n, (if v ∈ G.neighborFinset u then 1 else 0) :=
              Finset.sum_congr rfl fun v _ ↦ by simp [hu, G.mem_neighborFinset, adj_comm]
          _ = (G.neighborFinset u).card := by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = 1 := by rwa [G.card_neighborFinset_eq_degree]
      · have huV : u ∉ V₁ := fun h ↦ hu (Finset.mem_filter.mp h).2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huV)]
        simp [hu]
    simp_rw [hterm_u, ← Finset.card_filter]
    simp
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hpart : (∑ v : Fin n, G.degree v) =
      (∑ v ∈ V₁, G.degree v) + (∑ v ∈ Finset.univ \ V₁, G.degree v) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ V₁), add_comm]
  have hsum1 : ∑ v ∈ V₁, G.degree v = V₁.card := by
    calc ∑ v ∈ V₁, G.degree v = ∑ _v ∈ V₁, 1 :=
          Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = V₁.card := by simp
  have hsum2 : ∑ v ∈ Finset.univ \ V₁, G.degree v ≤
      (∑ v ∈ Finset.univ \ V₁, (N₁ v).card) + 2 * (Finset.univ \ V₁).card := by
    calc ∑ v ∈ Finset.univ \ V₁, G.degree v
        ≤ ∑ v ∈ Finset.univ \ V₁, ((N₁ v).card + 2) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_split v
      _ = (∑ v ∈ Finset.univ \ V₁, (N₁ v).card) + 2 * (Finset.univ \ V₁).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub_sum : ∑ v ∈ Finset.univ \ V₁, (N₁ v).card ≤ ∑ v : Fin n, (N₁ v).card :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ ↦ Nat.zero_le _)
  have hV1_card : V₁.card + (Finset.univ \ V₁).card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V₁)
    rw [Finset.card_univ, Fintype.card_fin] at h; omega
  change G.edgeFinset.card ≤ n
  omega

/-- **Hopf–Pannwitz theorem**: for every `n ≥ 3`, any set of `n`
distinct points in `ℝ²` (`ℂ`) determines at most `n` pairs of points at distance `d` (whenever all
pairwise distances are `≤ d`). -/
theorem hopf_pannwitz_edge_bound {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℂ}
    (hinj : Function.Injective z) {d : ℝ} (hdist : ∀ i j : Fin n, ‖z i - z j‖ ≤ d)
    [DecidableRel (maxDistGraph z d).Adj] :
    (maxDistGraph z d).edgeFinset.card ≤ n := by
  have hd : 0 < d := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne h01))).trans_le
      (hdist ⟨0, by omega⟩ ⟨1, by omega⟩)
  exact hopf_pannwitz_edge_bound_of_pos hinj hd hdist

/-- Specialization of Hopf–Pannwitz to `diameterGraph z` for injective diameter-`2` feasible
configurations. -/
theorem diameterGraph_edge_card_le {n : ℕ} {z : Fin n → ℂ} (hinj : Function.Injective z)
    (hfeas : IsDiamTwoFeasible z) [DecidableRel (diameterGraph z).Adj] :
    (diameterGraph z).edgeFinset.card ≤ n := by
  classical
  have hcard := hopf_pannwitz_edge_bound_of_pos hinj (by norm_num : (0 : ℝ) < 2)
    ((isDiamTwoFeasible_iff z).mp hfeas)
  have heq : (diameterGraph z).edgeFinset.card = (maxDistGraph z 2).edgeFinset.card := by
    congr 1; ext e; simp [diameterGraph_eq_maxDistGraph]
  omega

/-- Specialization of the Hopf–Pannwitz no-three-nontrivial-neighbors property to `diameterGraph z`
for injective diameter-`2` feasible configurations. -/
theorem diameterGraph_no_three_nontrivial_neighbors {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hfeas : IsDiamTwoFeasible z) (v u₁ u₂ u₃ : Fin n)
    (hv1 : (diameterGraph z).Adj v u₁) (hv2 : (diameterGraph z).Adj v u₂)
    (hv3 : (diameterGraph z).Adj v u₃)
    (hn1 : ((diameterGraph z).neighborSet u₁).Nontrivial)
    (hn2 : ((diameterGraph z).neighborSet u₂).Nontrivial)
    (hn3 : ((diameterGraph z).neighborSet u₃).Nontrivial) :
    u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
  rw [diameterGraph_eq_maxDistGraph] at hv1 hv2 hv3 hn1 hn2 hn3
  exact hopf_pannwitz_no_three_nontrivial_neighbors hinj (by norm_num : (0 : ℝ) < 2)
    ((isDiamTwoFeasible_iff z).mp hfeas) v u₁ u₂ u₃ hv1 hv2 hv3 hn1 hn2 hn3

/-! ### 2. Complex Polynomial Maximum-Modulus Contradiction & Degree ≥ 1 (`lem:degge1`) -/

private theorem not_isMaxOn_norm_eval_closedBall {c : ℂ} {r : ℝ} (hr : 0 < r)
    (P : Polynomial ℂ) (hdeg : 1 ≤ P.natDegree)
    (hmax : IsMaxOn (fun w ↦ ‖Polynomial.eval w P‖) (Metric.closedBall c r) c) : False := by
  have hdiff : Differentiable ℂ (fun w ↦ Polynomial.eval w P) := by
    have heq : (fun w ↦ Polynomial.eval w P) =
        fun w ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * w ^ i := by
      ext w; exact Polynomial.eval_eq_sum_range w
    rw [heq]; fun_prop
  have hconst : EqOn (fun w ↦ Polynomial.eval w P) (Function.const ℂ (Polynomial.eval c P))
      (Metric.closedBall c r) :=
    Complex.eqOn_closedBall_of_isMaxOn_norm hdiff.differentiableOn.diffContOnCl
      (hmax.of_subset Metric.ball_subset_closedBall)
  let Q : Polynomial ℂ := P - Polynomial.C (Polynomial.eval c P)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hdeg0 : P.natDegree = 0 := by rw [sub_eq_zero.mp h0, Polynomial.natDegree_C]
    omega
  let f : ℕ → ℂ := fun m ↦ c + ((r / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ by
    have hr1 : r / ((m₁ : ℝ) + 1) = r / ((m₂ : ℝ) + 1) :=
      Complex.ofReal_inj.mp (add_left_cancel heq)
    have hm1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm1.ne' hm2.ne'] at hr1
    have hcast : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := mul_left_cancel₀ hr.ne' hr1.symm
    exact Nat.cast_injective (add_right_cancel hcast)
  let S : Finset ℂ := (Finset.range (Q.roots.card + 1)).image f
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hw_mem : f m ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, show f m - c = ((r / ((m : ℝ) + 1) : ℝ) : ℂ) by
        simp [f], Complex.norm_real, Real.norm_of_nonneg (div_pos hr hm_pos).le]
      exact div_le_self hr.le (by linarith [show (0 : ℝ) ≤ m by positivity])
    have hroot : Q.IsRoot (f m) := by
      have hfm := hconst hw_mem
      dsimp only [Function.const_apply] at hfm
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hfm, sub_self]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hroot)
  have h1 : S.card = Q.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have h2 := (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le Q.roots)
  omega

/-- **Minimum degree at least 1**: in any diameter-`2` maximizer with
`n ≥ 2`, every vertex has at least one neighbor at distance `2`. -/
theorem exists_diam_pair_of_isMaximizer {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℂ} (hz : IsMaximizer z)
    (k : Fin n) : ∃ j : Fin n, j ≠ k ∧ ‖z k - z j‖ = 2 := by
  have hfeas := (isDiamTwoFeasible_iff z).mp hz.feasible
  by_contra hlt; push Not at hlt
  have hstrict : ∀ j : Fin n, j ≠ k → ‖z k - z j‖ < 2 := fun j hj ↦
    lt_of_le_of_ne (hfeas k j) (hlt j hj)
  let S : Finset (Fin n) := Finset.univ.erase k
  have hSne : S.Nonempty := by
    by_cases hk0 : k.val = 0
    · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro h; exact absurd (congrArg Fin.val h) (by simp [hk0])
    · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro h; exact hk0 (congrArg Fin.val h).symm
  let r : ℝ := (S.inf' hSne fun j ↦ 2 - ‖z k - z j‖) / 2
  have hr : 0 < r := div_pos ((Finset.lt_inf'_iff hSne).mpr fun j hj ↦
    sub_pos.mpr (hstrict j (Finset.mem_erase.mp hj).1)) zero_lt_two
  have hr_le : ∀ j ∈ S, r ≤ 2 - ‖z k - z j‖ := fun j hj ↦ by
    have h1 := Finset.inf'_le (fun j ↦ 2 - ‖z k - z j‖) hj
    have hpos : 0 < 2 - ‖z k - z j‖ := sub_pos.mpr (hstrict j (Finset.mem_erase.mp hj).1)
    change (S.inf' hSne fun j ↦ 2 - ‖z k - z j‖) / 2 ≤ 2 - ‖z k - z j‖
    linarith
  let P : Polynomial ℂ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (z j))
  have hP_deg : 1 ≤ P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (z j)]
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ k)]; omega
  let c : ℝ := ∏ i ∈ S, ∏ j ∈ S.erase i, ‖z i - z j‖
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne (Finset.mem_erase.mp hj).1.symm))
  have hdisc_formula : ∀ w : ℂ,
      discProd (Function.update z k w) = c * ‖Polynomial.eval w P‖ ^ 2 := by
    intro w
    rw [discProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hfirst : (∏ j ∈ Finset.univ.erase k,
        ‖Function.update z k w k - Function.update z k w j‖) = ‖Polynomial.eval w P‖ := by
      rw [Polynomial.eval_prod, Complex.norm_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hrest : (∏ i ∈ S, ∏ j ∈ Finset.univ.erase i,
        ‖Function.update z k w i - Function.update z k w j‖) =
        ‖Polynomial.eval w P‖ * c := by
      have hsplit : ∀ i ∈ S,
          (∏ j ∈ Finset.univ.erase i, ‖Function.update z k w i - Function.update z k w j‖) =
            ‖w - z i‖ * (∏ j ∈ S.erase i, ‖z i - z j‖) := by
        intro i hi
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
          Function.update_of_ne hik, Function.update_self, norm_sub_rev]
        congr 1
        rw [show (Finset.univ.erase i).erase k = S.erase i by ext j; simp [S, and_comm]]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [Polynomial.eval_prod, Complex.norm_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hfirst, hrest]; ring
  have hmax : IsMaxOn (fun w ↦ ‖Polynomial.eval w P‖) (Metric.closedBall (z k) r) (z k) := by
    intro w hw
    have hw_dist : ‖w - z k‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_feas : IsDiamTwoFeasible (Function.update z k w) := by
      rw [isDiamTwoFeasible_iff]; intro i j
      by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]; simp
      · rw [hi, Function.update_self, Function.update_of_ne hj]
        have htri : ‖w - z j‖ ≤ ‖w - z k‖ + ‖z k - z j‖ :=
          norm_sub_le_norm_sub_add_norm_sub w (z k) (z j)
        linarith [hr_le j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      · rw [hj, Function.update_of_ne hi, Function.update_self, norm_sub_rev]
        have htri : ‖w - z i‖ ≤ ‖w - z k‖ + ‖z k - z i‖ :=
          norm_sub_le_norm_sub_add_norm_sub w (z k) (z i)
        linarith [hr_le i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hfeas i j
    have hle := hz.le_discProd hw_feas
    rw [hdisc_formula w, ← Function.update_eq_self k z, hdisc_formula (z k)] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hle hc_pos)
  exact not_isMaxOn_norm_eval_closedBall hr P hP_deg hmax

/-- Every vertex in a diameter-`2` maximizer with `n ≥ 2` has degree at least `1` in
`diameterGraph z`. -/
theorem degree_pos_of_isMaximizer {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℂ} (hz : IsMaximizer z)
    [DecidableRel (diameterGraph z).Adj] (k : Fin n) :
    1 ≤ (diameterGraph z).degree k := by
  obtain ⟨j, hjk, hij⟩ := exists_diam_pair_of_isMaximizer hn hz k
  rw [← (diameterGraph z).card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨j, ((diameterGraph z).mem_neighborFinset k j).mpr
    ((diameterGraph_adj z k j).mpr ⟨hjk.symm, hij⟩)⟩

/-! ### 3. Extreme Points of the Convex Hull (`prop:extreme_point_of_conv_1`) -/

/-- Any two points in `convexHull ℝ (Set.range z)` for a diameter-`2` feasible configuration have
distance at most `2`. -/
theorem diam_convexHull_range_le_two {n : ℕ} {z : Fin n → ℂ} (hfeas : IsDiamTwoFeasible z)
    {x y : ℂ} (hx : x ∈ convexHull ℝ (Set.range z)) (hy : y ∈ convexHull ℝ (Set.range z)) :
    ‖x - y‖ ≤ 2 := by
  have hfeas' := (isDiamTwoFeasible_iff z).mp hfeas
  have hx_range : ∀ b ∈ Set.range z, x ∈ Metric.closedBall b 2 := by
    rintro b ⟨j, rfl⟩
    refine convexHull_min (fun a ha ↦ ?_) (convex_closedBall (z j) 2) hx
    rcases ha with ⟨i, rfl⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hfeas' i j
  have hsub : Set.range z ⊆ Metric.closedBall x 2 := fun b hb ↦ by
    rw [Metric.mem_closedBall, _root_.dist_comm]
    exact Metric.mem_closedBall.mp (hx_range b hb)
  simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
    convexHull_min hsub (convex_closedBall x 2) hy

private theorem mem_exposedPoints_of_diam_pair {K : Set ℂ} {d : ℝ}
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ d) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K)
    (hab : ‖a - b‖ = d) : a ∈ K.exposedPoints ℝ := by
  refine ⟨ha, ?_⟩
  let l : StrongDual ℝ ℂ :=
    { toFun := fun w ↦ (w * starRingEnd ℂ (a - b)).re
      map_add' := fun x y ↦ by simp [add_mul]
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
      cont := by fun_prop }
  refine ⟨l, fun y hy ↦ ?_⟩
  have hnorm_id : ‖y - b‖ ^ 2 = ‖y - a‖ ^ 2 + ‖a - b‖ ^ 2 + 2 * (l y - l a) := by
    have h1 := norm_sq_eq_re_sq_add_im_sq (y - b)
    have h2 := norm_sq_eq_re_sq_add_im_sq (y - a)
    have h3 := norm_sq_eq_re_sq_add_im_sq (a - b)
    have hl : l y - l a = ((y - a) * starRingEnd ℂ (a - b)).re := by
      change (y * starRingEnd ℂ (a - b)).re - (a * starRingEnd ℂ (a - b)).re =
        ((y - a) * starRingEnd ℂ (a - b)).re
      rw [← Complex.sub_re, ← sub_mul]
    rw [hl]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at *
    linarith
  have hyb_sq : ‖y - b‖ ^ 2 ≤ ‖a - b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((hdiam y hy b hb).trans_eq hab.symm) 2
  have hsq0 : 0 ≤ ‖y - a‖ ^ 2 := sq_nonneg _
  refine ⟨by linarith, fun hle ↦ ?_⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- **Extreme-point characterization**: every point `z i`
of a diameter-`2` maximizer is an extreme point of `convexHull ℝ (Set.range z)`. -/
theorem mem_extremePoints_convexHull_of_isMaximizer {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    (i : Fin n) : z i ∈ (convexHull ℝ (Set.range z)).extremePoints ℝ := by
  rcases n with _ | _ | m
  · exact i.elim0
  · have hrange : Set.range z = {z 0} := by ext w; simp [eq_comm]
    have hi0 : i = 0 := Fin.eq_zero i
    rw [hi0, hrange, convexHull_singleton, extremePoints_singleton]
    exact Set.mem_singleton (z 0)
  · obtain ⟨j, _, hij⟩ := exists_diam_pair_of_isMaximizer (by omega : 2 ≤ m + 2) hz i
    exact exposedPoints_subset_extremePoints <|
      mem_exposedPoints_of_diam_pair
        (fun _ hx _ hy ↦ diam_convexHull_range_le_two hz.feasible hx hy)
        (subset_convexHull ℝ (Set.range z) (Set.mem_range_self i))
        (subset_convexHull ℝ (Set.range z) (Set.mem_range_self j)) hij

/-- No three distinct vertices of a diameter-`2` maximizer are collinear. -/
theorem no_three_collinear_of_isMaximizer {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({z i, z j, z k} : Set ℂ) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (z i) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (z j) (by simp)
  obtain ⟨r₃, hr₃⟩ := hv (z k) (by simp)
  have h12 : r₁ ≠ r₂ := fun h ↦ hij (hz.injective (by rw [hr₁, hr₂, h]))
  have h13 : r₁ ≠ r₃ := fun h ↦ hik (hz.injective (by rw [hr₁, hr₃, h]))
  have h23 : r₂ ≠ r₃ := fun h ↦ hjk (hz.injective (by rw [hr₂, hr₃, h]))
  have hmid : ∀ {a b c : Fin n} {ra rb rc : ℝ}, a ≠ b →
      z a = ra • v +ᵥ p₀ → z b = rb • v +ᵥ p₀ → z c = rc • v +ᵥ p₀ →
      ra < rb → rb < rc → False := by
    intro a b c ra rb rc hab ha hb hc h1 h2
    have hden : 0 < rc - ra := by linarith
    let t : ℝ := (rb - ra) / (rc - ra)
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : 0 < 1 - t := by
      simp only [t]; rw [sub_pos, div_lt_one hden]; linarith
    have hmem : z b ∈ openSegment ℝ (z a) (z c) := by
      refine ⟨1 - t, t, ht1, ht0, by ring, ?_⟩
      simp only [ha, hb, hc, vadd_eq_add, smul_add, smul_smul]
      have hcoef : (1 - t) * ra + t * rc = rb := by
        simp only [t]; field_simp [hden.ne']; ring
      calc ((1 - t) * ra) • v + (1 - t) • p₀ + ((t * rc) • v + t • p₀)
          = ((1 - t) * ra + t * rc) • v + ((1 - t) + t) • p₀ := by
            simp only [add_smul]; abel
        _ = rb • v + p₀ := by rw [hcoef, sub_add_cancel, one_smul]
    exact hab (hz.injective ((mem_extremePoints_convexHull_of_isMaximizer hz b).2
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self a))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self c)) hmem))
  rcases lt_or_gt_of_ne h12 with h₁₂ | h₁₂ <;>
    rcases lt_or_gt_of_ne h13 with h₁₃ | h₁₃ <;>
    rcases lt_or_gt_of_ne h23 with h₂₃ | h₂₃
  · exact hmid hij hr₁ hr₂ hr₃ h₁₂ h₂₃
  · exact hmid hik hr₁ hr₃ hr₂ h₁₃ h₂₃
  · linarith
  · exact hmid hik.symm hr₃ hr₁ hr₂ h₁₃ h₁₂
  · exact hmid hij.symm hr₂ hr₁ hr₃ h₁₂ h₁₃
  · linarith
  · exact hmid hjk hr₂ hr₃ hr₁ h₂₃ h₁₃
  · exact hmid hjk.symm hr₃ hr₂ hr₁ h₂₃ h₁₂

/-! ### 4. Connectivity of Extremal Diameter Graphs (`lem:conn`) -/

/-- **Connectivity**: for every `n ≥ 1`, the diameter graph of a maximizer is
connected. -/
theorem diameterGraph_connected_of_isMaximizer {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : IsMaximizer z) : (diameterGraph z).Connected := by
  classical
  have hfeas := (isDiamTwoFeasible_iff z).mp hz.feasible
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  by_contra hnot; push Not at hnot
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, huv⟩ := hnot u
  let I₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ (diameterGraph z).Reachable u k
  let I₂ : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬(diameterGraph z).Reachable u k
  have hI₁_ne : I₁.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩⟩
  have hI₂_ne : I₂.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
  have hdisj : Disjoint I₁ I₂ := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hcompl : ∀ k : Fin n, k ∉ I₁ ↔ k ∈ I₂ := fun k ↦ by simp [I₁, I₂]
  have hcross_lt : ∀ p ∈ I₁ ×ˢ I₂, ‖z p.1 - z p.2‖ < 2 := by
    intro ⟨i, j⟩ hp; rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
    have hnot_adj : ¬(diameterGraph z).Adj i j := fun hadj ↦
      (Finset.mem_filter.mp hj).2 ((Finset.mem_filter.mp hi).2.trans hadj.reachable)
    exact lt_of_le_of_ne (hfeas i j) fun h ↦ hnot_adj ((diameterGraph_adj z i j).mpr ⟨hij, h⟩)
  let r : ℝ := ((I₁ ×ˢ I₂).inf' (hI₁_ne.product hI₂_ne) fun p ↦ 2 - ‖z p.1 - z p.2‖) / 2
  have hr : 0 < r := div_pos ((Finset.lt_inf'_iff (hI₁_ne.product hI₂_ne)).mpr fun p hp ↦
    sub_pos.mpr (hcross_lt p hp)) zero_lt_two
  have hr_le : ∀ i ∈ I₁, ∀ j ∈ I₂, r ≤ 2 - ‖z i - z j‖ := fun i hi j hj ↦ by
    have hp : (i, j) ∈ I₁ ×ˢ I₂ := Finset.mem_product.mpr ⟨hi, hj⟩
    have h1 := Finset.inf'_le (fun p : Fin n × Fin n ↦ 2 - ‖z p.1 - z p.2‖) hp
    dsimp only at h1
    have hpos : 0 < 2 - ‖z i - z j‖ := sub_pos.mpr (hcross_lt (i, j) hp)
    change ((I₁ ×ˢ I₂).inf' (hI₁_ne.product hI₂_ne)
      fun p ↦ 2 - ‖z p.1 - z p.2‖) / 2 ≤ 2 - ‖z i - z j‖
    linarith
  let P : Polynomial ℂ :=
    ∏ i ∈ I₁, ∏ j ∈ I₂, (Polynomial.X - Polynomial.C (z j + z u - z i))
  have hP_deg : 1 ≤ P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    have hdeg_i : ∀ i ∈ I₁,
        (∏ j ∈ I₂, (Polynomial.X - Polynomial.C (z j + z u - z i))).natDegree = I₂.card := by
      intro i _; rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hdeg_i, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_pos hI₁_ne.card_pos hI₂_ne.card_pos
  let A : ℝ := ∏ i ∈ I₁, ∏ j ∈ I₁.erase i, ‖z i - z j‖
  let B : ℝ := ∏ i ∈ I₂, ∏ j ∈ I₂.erase i, ‖z i - z j‖
  have hAB_pos : 0 < A * B := mul_pos
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne (Finset.mem_erase.mp hj).1.symm)))
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne (Finset.mem_erase.mp hj).1.symm)))
  let z' : ℂ → Fin n → ℂ := fun w k ↦ if k ∈ I₁ then z k - z u + w else z k
  have hdisc_formula : ∀ w : ℂ, discProd (z' w) = (A * B) * ‖Polynomial.eval w P‖ ^ 2 := by
    intro w
    have huniv : (Finset.univ : Finset (Fin n)) = I₁ ∪ I₂ := by ext k; simp [I₁, I₂, em]
    have hprod_univ :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) =
          (∏ i ∈ I₁, ∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) *
            (∏ i ∈ I₂, ∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) := by
      rw [← Finset.prod_union hdisj, ← huniv]
    have hpart1 : (∏ i ∈ I₁, ∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) =
        A * ‖Polynomial.eval w P‖ := by
      have hsplit : ∀ i ∈ I₁, (∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) =
          (∏ j ∈ I₁.erase i, ‖z i - z j‖) * (∏ j ∈ I₂, ‖w - (z j + z u - z i)‖) := by
        intro i hi
        have her : Finset.univ.erase i = I₁.erase i ∪ I₂ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
          constructor
          · intro hji
            by_cases hj1 : j ∈ I₁
            · exact Or.inl ⟨hji, hj1⟩
            · exact Or.inr ((hcompl j).mp hj1)
          · rintro (⟨hji, _⟩ | hj2)
            · exact hji
            · exact fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj2)
        rw [her, Finset.prod_union (hdisj.mono_left (Finset.erase_subset i I₁))]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj1 : j ∈ I₁ := (Finset.mem_erase.mp hj).2
          simp only [z', ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h)]
          ring_nf
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj1 : j ∉ I₁ := (hcompl j).mpr hj
          simp only [z', ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
          ring_nf
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      simp only [P, Polynomial.eval_prod, Complex.norm_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hpart2 : (∏ i ∈ I₂, ∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) =
        ‖Polynomial.eval w P‖ * B := by
      have hsplit : ∀ i ∈ I₂, (∏ j ∈ Finset.univ.erase i, ‖z' w i - z' w j‖) =
          (∏ j ∈ I₁, ‖w - (z i + z u - z j)‖) * (∏ j ∈ I₂.erase i, ‖z i - z j‖) := by
        intro i hi
        have her : Finset.univ.erase i = I₁ ∪ I₂.erase i := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
          constructor
          · intro hji
            by_cases hj1 : j ∈ I₁
            · exact Or.inl hj1
            · exact Or.inr ⟨hji, (hcompl j).mp hj1⟩
          · rintro (hj1 | ⟨hji, _⟩)
            · exact fun h ↦ Finset.disjoint_left.mp hdisj hj1 (h ▸ hi)
            · exact hji
        rw [her, Finset.prod_union (hdisj.mono_right (Finset.erase_subset i I₂))]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hi1 : i ∉ I₁ := (hcompl i).mpr hi
          simp only [z', ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
          rw [show z i - (z j - z u + w) = -(w - (z i + z u - z j)) by ring, norm_neg]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hi1 : i ∉ I₁ := (hcompl i).mpr hi
          have hj1 : j ∉ I₁ := (hcompl j).mpr (Finset.mem_erase.mp hj).2
          simp only [z', ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1; rw [Finset.prod_comm]
      simp only [P, Polynomial.eval_prod, Complex.norm_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [discProd_def, hprod_univ, hpart1, hpart2]; ring
  have hmax : IsMaxOn (fun w ↦ ‖Polynomial.eval w P‖) (Metric.closedBall (z u) r) (z u) := by
    intro w hw
    have hw_dist : ‖w - z u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_feas : IsDiamTwoFeasible (z' w) := by
      rw [isDiamTwoFeasible_iff]; intro i j
      by_cases hi : i ∈ I₁ <;> by_cases hj : j ∈ I₁
      · simp only [z', ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        rw [show (z i - z u + w) - (z j - z u + w) = z i - z j by ring]; exact hfeas i j
      · simp only [z', ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        rw [show (z i - z u + w) - z j = (z i - z j) + (w - z u) by ring]
        have htri : ‖(z i - z j) + (w - z u)‖ ≤ ‖z i - z j‖ + ‖w - z u‖ := norm_add_le _ _
        linarith [hr_le i hi j ((hcompl j).mp hj)]
      · simp only [z', ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        rw [show z i - (z j - z u + w) = (z i - z j) - (w - z u) by ring]
        have htri : ‖(z i - z j) - (w - z u)‖ ≤ ‖z i - z j‖ + ‖w - z u‖ := norm_sub_le _ _
        have hrev : ‖z j - z i‖ = ‖z i - z j‖ := norm_sub_rev (z j) (z i)
        linarith [hr_le j hj i ((hcompl i).mp hi)]
      · simp only [z', ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        exact hfeas i j
    have hle := hz.le_discProd hw_feas
    have hz_eq : z' (z u) = z := by ext k; by_cases hk : k ∈ I₁ <;> simp [z', hk]
    rw [hdisc_formula w, ← hz_eq, hdisc_formula (z u)] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hle hAB_pos)
  exact not_isMaxOn_norm_eval_closedBall hr P hP_deg hmax

/-! ### 5. Segment Intersection (`lem:DiametersIntersect`) and No Even Cycles (`lem:NoC4`) -/

private def orient (p q r : ℂ) : ℝ :=
  (q - p).re * (r - p).im - (q - p).im * (r - p).re

private theorem orient_eq_zero_imp_collinear {p q r : ℂ} (hpq : p ≠ q)
    (hor : orient p q r = 0) : Collinear ℝ ({p, q, r} : Set ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, fun x hx ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · have hv_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hsq : 0 < (q - p).re ^ 2 + (q - p).im ^ 2 := by
      rw [← norm_sq_eq_re_sq_add_im_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hden : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 ≠ 0 := by
      simpa [Complex.sub_re, Complex.sub_im] using hsq.ne'
    let t : ℝ := ((x - p).re * (q - p).re + (x - p).im * (q - p).im) /
      ((q - p).re ^ 2 + (q - p).im ^ 2)
    refine ⟨t, Complex.ext ?_ ?_⟩
    · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.sub_re, Complex.sub_im, t]
      simp only [orient, Complex.sub_re, Complex.sub_im] at hor
      field_simp [hden]
      have hz0 : (q.im - p.im) * ((q.re - p.re) * (x.im - p.im) -
          (q.im - p.im) * (x.re - p.re)) = 0 := by rw [hor, mul_zero]
      linarith [show (x.re - p.re) * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) -
        ((x.re - p.re) * (q.re - p.re) + (x.im - p.im) * (q.im - p.im)) * (q.re - p.re) =
        -(q.im - p.im) * ((q.re - p.re) * (x.im - p.im) -
          (q.im - p.im) * (x.re - p.re)) by ring]
    · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
        Complex.sub_re, Complex.sub_im, t]
      simp only [orient, Complex.sub_re, Complex.sub_im] at hor
      field_simp [hden]
      have hz0 : (q.re - p.re) * ((q.re - p.re) * (x.im - p.im) -
          (q.im - p.im) * (x.re - p.re)) = 0 := by rw [hor, mul_zero]
      linarith [show (x.im - p.im) * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) -
        ((x.re - p.re) * (q.re - p.re) + (x.im - p.im) * (q.im - p.im)) * (q.im - p.im) =
        (q.re - p.re) * ((q.re - p.re) * (x.im - p.im) -
          (q.im - p.im) * (x.re - p.re)) by ring]

private theorem orient_affine {p q x y : ℂ} (t : ℝ) :
    orient p q ((1 - t) • x + t • y) = (1 - t) * orient p q x + t * orient p q y := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

private theorem norm_sub_add_norm_sub_of_mem_segment {x y p : ℂ} (hp : p ∈ segment ℝ x y) :
    ‖x - p‖ + ‖p - y‖ = ‖x - y‖ := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : x - (a • x + b • y) = b • (x - y) := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]; abel
  have h2 : (a • x + b • y) - y = a • (x - y) := by
    have hb' : b = 1 - a := by linarith
    rw [hb', sub_smul, one_smul, smul_sub]; abel
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha,
    ← add_mul, add_comm b a, hab, one_mul]

private theorem mem_segment_of_norm_add_eq {x y p : ℂ}
    (heq : ‖x - p‖ + ‖p - y‖ = ‖x - y‖) : p ∈ segment ℝ x y := by
  by_cases hxp : x - p = 0
  · rw [sub_eq_zero.mp hxp]; exact left_mem_segment ℝ p y
  by_cases hpy : p - y = 0
  · rw [sub_eq_zero.mp hpy]; exact right_mem_segment ℝ x y
  have hadd : ‖(x - p) + (p - y)‖ = ‖x - p‖ + ‖p - y‖ := by
    rw [show (x - p) + (p - y) = x - y by ring, heq]
  have harg : (x - p).arg = (p - y).arg := by
    rcases Complex.norm_add_eq_iff.mp hadd with h | h | h
    · exact absurd h hxp
    · exact absurd h hpy
    · exact h
  have hray := (Complex.arg_eq_arg_iff hxp hpy).mp harg
  let r : ℝ := ‖p - y‖ / ‖x - p‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hpy) (norm_pos_iff.mpr hxp)
  have hp_eq : p = (r / (1 + r)) • x + (1 / (1 + r)) • y := by
    have hsm : r • (x - p) = p - y := by simpa [r, Complex.real_smul] using hray
    have h1r : (1 + r) ≠ 0 := by positivity
    apply eq_of_sub_eq_zero
    have hcomb : (1 + r) • (p - ((r / (1 + r)) • x + (1 / (1 + r)) • y)) = 0 := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1r,
        mul_div_cancel₀ _ h1r, one_smul, add_smul, one_smul]
      have h0 : p - y - r • (x - p) = 0 := sub_eq_zero.mpr hsm.symm
      rw [smul_sub] at h0
      calc p + r • p - (r • x + y) = p - y - (r • x - r • p) := by abel
        _ = 0 := h0
    exact (smul_eq_zero.mp hcomb).resolve_left h1r
  rw [hp_eq]
  refine ⟨r / (1 + r), 1 / (1 + r), by positivity, by positivity, ?_, rfl⟩
  field_simp; ring

private theorem mem_convexHull_three_of_weights {p₀ p₁ p₂ p₃ : ℂ} {w₀ w₁ w₂ w₃ : ℝ}
    (hsum : w₀ + w₁ + w₂ + w₃ = 0) (hlin : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = 0)
    (hw₀ : w₀ ≠ 0) (h1 : 0 < -w₁ / w₀) (h2 : 0 < -w₂ / w₀) (h3 : 0 < -w₃ / w₀) :
    p₀ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) := by
  let a₁ := -w₁ / w₀; let a₂ := -w₂ / w₀; let a₃ := -w₃ / w₀
  have ha_sum : a₁ + a₂ + a₃ = 1 := by simp only [a₁, a₂, a₃]; field_simp [hw₀]; linarith
  have hp₀ : p₀ = a₁ • p₁ + a₂ • p₂ + a₃ • p₃ := by
    have hmul : w₀ • (a₁ • p₁ + a₂ • p₂ + a₃ • p₃ - p₀) = 0 := by
      simp only [a₁, a₂, a₃, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hw₀]
      rw [show (-w₁) • p₁ + (-w₂) • p₂ + (-w₃) • p₃ - w₀ • p₀ =
          -(w₀ • p₀ + w₁ • p₁ + w₂ • p₂ + w₃ • p₃) by simp only [neg_smul]; abel,
        hlin, neg_zero]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hw₀)).symm
  have h23_pos : 0 < a₂ + a₃ := add_pos h2 h3
  let q : ℂ := (a₂ / (a₂ + a₃)) • p₂ + (a₃ / (a₂ + a₃)) • p₃
  have hq_hull : q ∈ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) :=
    segment_subset_convexHull (by simp) (by simp) ⟨a₂ / (a₂ + a₃), a₃ / (a₂ + a₃),
      div_nonneg h2.le h23_pos.le, div_nonneg h3.le h23_pos.le, by field_simp [h23_pos.ne'], rfl⟩
  have hp₀_seg : p₀ ∈ segment ℝ p₁ q := by
    refine ⟨a₁, a₂ + a₃, h1.le, h23_pos.le, by linarith, ?_⟩
    simp only [q, smul_add, smul_smul, mul_div_cancel₀ _ h23_pos.ne']; rw [hp₀, add_assoc]
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hq_hull hp₀_seg

private theorem inter_segment_of_two_pos_two_neg {p₁ p₂ q₁ q₂ : ℂ} {w₁ w₂ v₁ v₂ : ℝ}
    (hsum : w₁ + w₂ + v₁ + v₂ = 0) (hlin : w₁ • p₁ + w₂ • p₂ + v₁ • q₁ + v₂ • q₂ = 0)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hv₁ : v₁ < 0) (hv₂ : v₂ < 0) :
    (segment ℝ p₁ p₂ ∩ segment ℝ q₁ q₂).Nonempty := by
  let W : ℝ := w₁ + w₂
  have hW : 0 < W := add_pos hw₁ hw₂
  let x : ℂ := (w₁ / W) • p₁ + (w₂ / W) • p₂
  refine ⟨x, ⟨w₁ / W, w₂ / W, div_nonneg hw₁.le hW.le, div_nonneg hw₂.le hW.le,
    by simp [W]; field_simp [hW.ne'], rfl⟩, ⟨(-v₁) / W, (-v₂) / W,
      div_nonneg (neg_nonneg.mpr hv₁.le) hW.le, div_nonneg (neg_nonneg.mpr hv₂.le) hW.le,
      by field_simp [hW.ne']; linarith, ?_⟩⟩
  apply eq_of_sub_eq_zero
  have hmul : W • (((-v₁) / W) • q₁ + ((-v₂) / W) • q₂ - x) = 0 := by
    simp only [x, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hW.ne']
    rw [show (-v₁) • q₁ + (-v₂) • q₂ - (w₁ • p₁ + w₂ • p₂) =
        -(w₁ • p₁ + w₂ • p₂ + v₁ • q₁ + v₂ • q₂) by simp only [neg_smul]; abel, hlin, neg_zero]
  exact (smul_eq_zero.mp hmul).resolve_left hW.ne'

/-- **Intersecting diameters**: in the diameter graph of any
maximizer, the line segments of any two diameter edges intersect. -/
theorem diameter_segments_intersect {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {a b c d : Fin n} (hab : (diameterGraph z).Adj a b) (hcd : (diameterGraph z).Adj c d) :
    (segment ℝ (z a) (z b) ∩ segment ℝ (z c) (z d)).Nonempty := by
  have hfeas := (isDiamTwoFeasible_iff z).mp hz.feasible
  by_cases hac : a = c
  · subst hac; exact ⟨z a, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  by_cases had : a = d
  · subst had; exact ⟨z a, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  by_cases hbc : b = c
  · subst hbc; exact ⟨z b, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  by_cases hbd : b = d
  · subst hbd; exact ⟨z b, right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have hab_ne : a ≠ b := ((diameterGraph_adj z a b).mp hab).1
  have hcd_ne : c ≠ d := ((diameterGraph_adj z c d).mp hcd).1
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  let A := z a; let B := z b; let C := z c; let D := z d
  let xA : ℝ := orient B C D; let xB : ℝ := -orient A C D
  let xC : ℝ := orient A B D; let xD : ℝ := -orient A B C
  have hsum : xA + xB + xC + xD = 0 := by
    simp only [xA, xB, xC, xD, orient, Complex.sub_re, Complex.sub_im]; ring
  have hlin : xA • A + xB • B + xC • C + xD • D = 0 := by
    apply Complex.ext <;>
    · simp only [xA, xB, xC, xD, orient, Complex.add_re, Complex.add_im, Complex.zero_re,
        Complex.zero_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.sub_re, Complex.sub_im]
      ring
  have hxA_ne : xA ≠ 0 := fun h ↦ no_three_collinear_of_isMaximizer hz hbc hbd hcd_ne
    (orient_eq_zero_imp_collinear (hz.injective.ne hbc) h)
  have hxB_ne : xB ≠ 0 := fun h ↦ no_three_collinear_of_isMaximizer hz hac had hcd_ne
    (orient_eq_zero_imp_collinear (hz.injective.ne hac) (neg_eq_zero.mp h))
  have hxC_ne : xC ≠ 0 := fun h ↦ no_three_collinear_of_isMaximizer hz hab_ne had hbd
    (orient_eq_zero_imp_collinear (hz.injective.ne hab_ne) h)
  have hxD_ne : xD ≠ 0 := fun h ↦ no_three_collinear_of_isMaximizer hz hab_ne hac hbc
    (orient_eq_zero_imp_collinear (hz.injective.ne hab_ne) (neg_eq_zero.mp h))
  have hnot_hull : ∀ {p q r s : Fin n}, p ≠ q → p ≠ r → p ≠ s →
      z p ∉ convexHull ℝ ({z q, z r, z s} : Set ℂ) := by
    intro p q r s hpq hpr hps hmem
    have hsub : convexHull ℝ ({z q, z r, z s} : Set ℂ) ⊆ convexHull ℝ (Set.range z) :=
      convexHull_min (fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (Set.mem_range_self _))
        (convex_convexHull ℝ _)
    have hmem_ext := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset
        hsub ⟨hmem, mem_extremePoints_convexHull_of_isMaximizer hz p⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_ext
    rcases hmem_ext with h | h | h
    · exact hpq (hz.injective h)
    · exact hpr (hz.injective h)
    · exact hps (hz.injective h)
  have hnot_3v1 : ∀ {p₀ p₁ p₂ p₃ : ℂ} {w₀ w₁ w₂ w₃ : ℝ},
      w₀ + w₁ + w₂ + w₃ = 0 → w₀ • p₀ + w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = 0 →
      p₀ ∉ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) →
      ¬((0 < w₀ ∧ w₁ < 0 ∧ w₂ < 0 ∧ w₃ < 0) ∨ (w₀ < 0 ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃)) := by
    intro p₀ p₁ p₂ p₃ w₀ w₁ w₂ w₃ hs hl hp₀ hcase
    rcases hcase with ⟨hw0, hw1, hw2, hw3⟩ | ⟨hw0, hw1, hw2, hw3⟩
    · exact hp₀ (mem_convexHull_three_of_weights hs hl hw0.ne'
        (div_pos (neg_pos.mpr hw1) hw0) (div_pos (neg_pos.mpr hw2) hw0)
        (div_pos (neg_pos.mpr hw3) hw0))
    · exact hp₀ (mem_convexHull_three_of_weights hs hl hw0.ne
        (div_pos_of_neg_of_neg (neg_neg_of_pos hw1) hw0)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hw2) hw0)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hw3) hw0))
  have hA_not : A ∉ convexHull ℝ ({B, C, D} : Set ℂ) := hnot_hull hab_ne hac had
  have hB_not : B ∉ convexHull ℝ ({A, C, D} : Set ℂ) := hnot_hull hab_ne.symm hbc hbd
  have hC_not : C ∉ convexHull ℝ ({A, B, D} : Set ℂ) :=
    hnot_hull (Ne.symm hac) (Ne.symm hbc) hcd_ne
  have hD_not : D ∉ convexHull ℝ ({A, B, C} : Set ℂ) :=
    hnot_hull (Ne.symm had) (Ne.symm hbd) hcd_ne.symm
  have hcross_aux : ∀ wA wB wC wD : ℝ, wA + wB + wC + wD = 0 →
      wA • A + wB • B + wC • C + wD • D = 0 → 0 < wA → wB ≠ 0 → wC ≠ 0 → wD ≠ 0 →
      (segment ℝ A C ∩ segment ℝ B D).Nonempty ∨
        (segment ℝ A D ∩ segment ℝ B C).Nonempty := by
    intro wA wB wC wD ws wl hwA hwB hwC hwD
    rcases lt_or_gt_of_ne hwB with hB | hB <;>
      rcases lt_or_gt_of_ne hwC with hC | hC <;>
      rcases lt_or_gt_of_ne hwD with hD | hD
    · exact absurd (Or.inl ⟨hwA, hB, hC, hD⟩) (hnot_3v1 ws wl hA_not)
    · right; exact inter_segment_of_two_pos_two_neg (by linarith) (by rw [← wl]; abel)
        hwA hD hB hC
    · left; exact inter_segment_of_two_pos_two_neg (by linarith) (by rw [← wl]; abel)
        hwA hC hB hD
    · exact absurd (Or.inr ⟨hB, hwA, hC, hD⟩) (hnot_3v1 (by linarith) (by rw [← wl]; abel) hB_not)
    · exact absurd hempty (Set.Nonempty.ne_empty
        (inter_segment_of_two_pos_two_neg ws wl hwA hB hC hD))
    · exact absurd (Or.inr ⟨hC, hwA, hB, hD⟩) (hnot_3v1 (by linarith) (by rw [← wl]; abel) hC_not)
    · exact absurd (Or.inr ⟨hD, hwA, hB, hC⟩) (hnot_3v1 (by linarith) (by rw [← wl]; abel) hD_not)
    · linarith
  have hcross : (segment ℝ A C ∩ segment ℝ B D).Nonempty ∨
      (segment ℝ A D ∩ segment ℝ B C).Nonempty := by
    rcases lt_or_gt_of_ne hxA_ne with hA | hA
    · exact hcross_aux (-xA) (-xB) (-xC) (-xD) (by linarith)
        (by simp only [neg_smul]; rw [← neg_add, ← neg_add, ← neg_add, hlin, neg_zero])
        (neg_pos.mpr hA) (neg_ne_zero.mpr hxB_ne)
        (neg_ne_zero.mpr hxC_ne) (neg_ne_zero.mpr hxD_ne)
    · exact hcross_aux xA xB xC xD hsum hlin hA hxB_ne hxC_ne hxD_ne
  have hAB_norm : ‖A - B‖ = 2 := ((diameterGraph_adj z a b).mp hab).2
  have hCD_norm : ‖C - D‖ = 2 := ((diameterGraph_adj z c d).mp hcd).2
  have hcontra : ∀ {p : ℂ},
      (p ∈ segment ℝ A C ∧ p ∈ segment ℝ B D) ∨ (p ∈ segment ℝ A D ∧ p ∈ segment ℝ B C) →
      False := by
    intro p hp
    have hsum4 : ‖A - p‖ + ‖p - B‖ + (‖C - p‖ + ‖p - D‖) ≤ 4 := by
      rcases hp with ⟨hAC, hBD⟩ | ⟨hAD, hBC⟩
      · have h1 := norm_sub_add_norm_sub_of_mem_segment hAC
        have h2 := norm_sub_add_norm_sub_of_mem_segment hBD
        have hAC2 : ‖A - C‖ ≤ 2 := hfeas a c
        have hBD2 : ‖B - D‖ ≤ 2 := hfeas b d
        rw [norm_sub_rev C p]; rw [norm_sub_rev B p] at h2; linarith
      · have h1 := norm_sub_add_norm_sub_of_mem_segment hAD
        have h2 := norm_sub_add_norm_sub_of_mem_segment hBC
        have hAD2 : ‖A - D‖ ≤ 2 := hfeas a d
        have hBC2 : ‖B - C‖ ≤ 2 := hfeas b c
        rw [norm_sub_rev C p]; rw [norm_sub_rev B p] at h2; linarith
    have htri1 : ‖A - B‖ ≤ ‖A - p‖ + ‖p - B‖ := norm_sub_le_norm_sub_add_norm_sub A p B
    have htri2 : ‖C - D‖ ≤ ‖C - p‖ + ‖p - D‖ := norm_sub_le_norm_sub_add_norm_sub C p D
    have hmem : p ∈ segment ℝ A B ∩ segment ℝ C D :=
      ⟨mem_segment_of_norm_add_eq (by linarith), mem_segment_of_norm_add_eq (by linarith)⟩
    rw [hempty] at hmem; exact hmem
  rcases hcross with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact hcontra (Or.inl hp)
  · exact hcontra (Or.inr hp)

private theorem orient_mem_segment_nonzero_side {p q r s x : ℂ} (hpqr : orient p q r ≠ 0)
    (hpqs : orient p q s ≠ 0) (hx : x ∈ segment ℝ r s) (hx0 : orient p q x = 0) :
    orient p q r * orient p q s < 0 := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha fun h ↦ hpqs <| by
    have hb1 : b = 1 := by linarith
    simpa [← h, hb1] using hx0
  have hb0 : 0 < b := lt_of_le_of_ne hb fun h ↦ hpqr <| by
    have ha1 : a = 1 := by linarith
    simpa [← h, ha1] using hx0
  have hlin : a * orient p q r + b * orient p q s = 0 := by
    have ha' : a = 1 - b := by linarith
    rw [ha', orient_affine] at hx0; rw [ha']; linarith
  have hneg : (a * orient p q r) * (b * orient p q s) < 0 := by
    rw [show a * orient p q r = -(b * orient p q s) by linarith,
      show -(b * orient p q s) * (b * orient p q s) = -((b * orient p q s) ^ 2) by ring]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero hb0.ne' hpqs))
  rw [show (a * orient p q r) * (b * orient p q s) =
    (a * b) * (orient p q r * orient p q s) by ring] at hneg
  exact (mul_neg_iff.mp hneg).elim And.right fun ⟨h, _⟩ ↦ absurd h (mul_pos ha0 hb0).not_gt

private theorem sign_chain_alternating {g : ℕ → ℝ} {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁)
    (hg_ne : ∀ k, k₀ ≤ k → k ≤ k₁ → g k ≠ 0)
    (hflip : ∀ k, k₀ ≤ k → k < k₁ → g k * g (k + 1) < 0) :
    0 < (-1 : ℝ) ^ (k₁ - k₀) * (g k₀ * g k₁) := by
  induction k₁, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    exact mul_self_pos.mpr (hg_ne k₀ le_rfl le_rfl)
  | succ m hm ih =>
    have ih' := ih (fun k hk1 hk2 ↦ hg_ne k hk1 (hk2.trans (Nat.le_succ m)))
      (fun k hk1 hk2 ↦ hflip k hk1 (lt_trans hk2 (Nat.lt_succ_self m)))
    have hfm := hflip m hm (Nat.lt_succ_self m)
    have hsq_pos : 0 < g m ^ 2 := sq_pos_of_ne_zero (hg_ne m hm (Nat.le_succ m))
    have hprod_neg : ((-1 : ℝ) ^ (m - k₀) * (g k₀ * g m)) * (g m * g (m + 1)) < 0 :=
      mul_neg_of_pos_of_neg ih' hfm
    have hfac : ((-1 : ℝ) ^ (m - k₀) * (g k₀ * g m)) * (g m * g (m + 1)) =
        g m ^ 2 * ((-1 : ℝ) ^ (m - k₀) * (g k₀ * g (m + 1))) := by ring
    rw [hfac] at hprod_neg
    have hneg_tail : (-1 : ℝ) ^ (m - k₀) * (g k₀ * g (m + 1)) < 0 :=
      (mul_neg_iff.mp hprod_neg).elim And.right fun ⟨h, _⟩ ↦ absurd h hsq_pos.not_gt
    rw [show m + 1 - k₀ = (m - k₀) + 1 by omega, pow_succ]; linarith

private theorem line_segment_flip_of_adj {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {a b c d : Fin n} (hab : (diameterGraph z).Adj a b) (hcd : (diameterGraph z).Adj c d)
    (hc_ne : orient (z a) (z b) (z c) ≠ 0) (hd_ne : orient (z a) (z b) (z d) ≠ 0) :
    orient (z a) (z b) (z c) * orient (z a) (z b) (z d) < 0 := by
  obtain ⟨p, hpab, hpcd⟩ := diameter_segments_intersect hz hab hcd
  have hp_zero : orient (z a) (z b) p = 0 := by
    rcases hpab with ⟨s, t, _, _, hst, rfl⟩
    have hs : s = 1 - t := by linarith
    rw [hs, orient_affine]
    simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring
  exact orient_mem_segment_nonzero_side hc_ne hd_ne hpcd hp_zero

private theorem walk_getVert_inj_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (hij : c.getVert i = c.getVert j) : i = j := by
  have hc_drop : c.dropLast.IsPath := hc.isPath_dropLast
  have hlen : c.dropLast.length = c.length - 1 := c.length_dropLast
  rw [← Walk.getVert_dropLast hi, ← Walk.getVert_dropLast hj] at hij
  exact hc_drop.getVert_injOn (by simp [hlen]; omega) (by simp [hlen]; omega) hij

/-- **No even cycles**: every cycle in the diameter graph of a maximizer has
odd length. -/
theorem diameterGraph_no_even_cycle {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z) {u : Fin n}
    (c : (diameterGraph z).Walk u u) (hc : c.IsCycle) : Odd c.length := by
  by_contra hnot_odd
  have heven : Even c.length := Nat.not_odd_iff_even.mp hnot_odd
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hlen4 : 4 ≤ c.length := by rcases heven with ⟨k, hk⟩; omega
  let v : ℕ → Fin n := c.getVert
  let f : ℂ → ℝ := orient (z (v 0)) (z (v 1))
  have hv_inj : ∀ {i j : ℕ}, i < c.length → j < c.length → i ≠ j → v i ≠ v j :=
    fun hi hj hij h ↦ hij (walk_getVert_inj_of_isCycle hc hi hj h)
  have hf0 : f (z (v 0)) = 0 := by simp [f, orient]
  have hf1 : f (z (v 1)) = 0 := by simp only [f, orient]; ring
  have hf_ne : ∀ k : ℕ, 2 ≤ k → k < c.length → f (z (v k)) ≠ 0 := by
    intro k hk2 hkm hor
    have h01 := hv_inj (i := 0) (j := 1) (by omega) (by omega) (by omega)
    exact no_three_collinear_of_isMaximizer hz h01
      (hv_inj (by omega) hkm (by omega)) (hv_inj (by omega) hkm (by omega))
      (orient_eq_zero_imp_collinear (hz.injective.ne h01) hor)
  have hadj : ∀ k : ℕ, k < c.length → (diameterGraph z).Adj (v k) (v (k + 1)) :=
    fun k hk ↦ c.adj_getVert_succ hk
  have hchain := sign_chain_alternating (g := fun k ↦ f (z (v k))) (by omega : 2 ≤ c.length - 1)
    (fun k hk1 hk2 ↦ hf_ne k hk1 (by omega))
    (fun k hk1 hk2 ↦ line_segment_flip_of_adj hz (hadj 0 (by omega)) (hadj k (by omega))
      (hf_ne k hk1 (by omega)) (hf_ne (k + 1) (by omega) (by omega)))
  have hodd_step : (-1 : ℝ) ^ (c.length - 1 - 2) = -1 := by
    rcases heven with ⟨q, hq⟩
    rw [show c.length - 1 - 2 = 2 * (q - 2) + 1 by omega, pow_add, pow_mul]; norm_num
  have hopp : f (z (v 2)) * f (z (v (c.length - 1))) < 0 := by rw [hodd_step] at hchain; linarith
  have hlast_adj : (diameterGraph z).Adj (v (c.length - 1)) (v 0) := by
    have h := hadj (c.length - 1) (by omega)
    rw [show c.length - 1 + 1 = c.length by omega] at h
    simpa [v, Walk.getVert_length, Walk.getVert_zero] using h
  obtain ⟨q, hq12, hq0⟩ := diameter_segments_intersect hz (hadj 1 (by omega)) hlast_adj
  have hq_ne_v1 : q ≠ z (v 1) := fun hq1 ↦ by
    rw [hq1] at hq0; rcases hq0 with ⟨a, b, _, _, hab, hcomb⟩
    have h01 := hv_inj (i := 0) (j := 1) (by omega) (by omega) (by omega)
    have h1last := hv_inj (i := 1) (j := c.length - 1) (by omega) (by omega) (by omega)
    have hor : orient (z (v (c.length - 1))) (z (v 0)) (z (v 1)) = 0 := by
      have ha' : a = 1 - b := by linarith
      rw [ha'] at hcomb
      rw [← hcomb, orient_affine b]
      simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring
    exact no_three_collinear_of_isMaximizer hz hlast_adj.ne h1last.symm h01
      (orient_eq_zero_imp_collinear (hz.injective.ne hlast_adj.ne) hor)
  have hq_ne_v0 : q ≠ z (v 0) := fun hq0' ↦ by
    rw [hq0'] at hq12; rcases hq12 with ⟨a, b, _, _, hab, hcomb⟩
    have h01 := hv_inj (i := 0) (j := 1) (by omega) (by omega) (by omega)
    have h02 := hv_inj (i := 0) (j := 2) (by omega) (by omega) (by omega)
    have h12 := hv_inj (i := 1) (j := 2) (by omega) (by omega) (by omega)
    have hor : orient (z (v 1)) (z (v 2)) (z (v 0)) = 0 := by
      have ha' : a = 1 - b := by linarith
      rw [ha'] at hcomb
      rw [← hcomb, show (1 : ℕ) + 1 = 2 from rfl, orient_affine b]
      simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring
    exact no_three_collinear_of_isMaximizer hz h12 h01.symm h02.symm
      (orient_eq_zero_imp_collinear (hz.injective.ne h12) hor)
  obtain ⟨t₁, ht₁, hfq1⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ f q = t₁ * f (z (v 2)) := by
    rcases hq12 with ⟨a, b, _, hb, hab, rfl⟩
    refine ⟨b, lt_of_le_of_ne hb fun h ↦ hq_ne_v1 <| by
      have ha1 : a = 1 := by linarith
      rw [← h, zero_smul, add_zero, ha1, one_smul], ?_⟩
    rw [show a = 1 - b by linarith, show f ((1 - b) • z (v 1) + b • z (v 2)) =
      (1 - b) * f (z (v 1)) + b * f (z (v 2)) from orient_affine b, hf1]; ring
  obtain ⟨t₂, ht₂, hfq2⟩ : ∃ t₂ : ℝ, 0 < t₂ ∧ f q = t₂ * f (z (v (c.length - 1))) := by
    rcases hq0 with ⟨a, b, ha, _, hab, rfl⟩
    refine ⟨a, lt_of_le_of_ne ha fun h ↦ hq_ne_v0 <| by
      have hb1 : b = 1 := by linarith
      rw [← h, zero_smul, zero_add, hb1, one_smul], ?_⟩
    rw [show a = 1 - b by linarith, show f ((1 - b) • z (v (c.length - 1)) + b • z (v 0)) =
      (1 - b) * f (z (v (c.length - 1))) + b * f (z (v 0)) from orient_affine b, hf0]; ring
  have hsq : t₁ * t₂ * (f (z (v 2)) * f (z (v (c.length - 1)))) = f q ^ 2 := by
    calc t₁ * t₂ * (f (z (v 2)) * f (z (v (c.length - 1))))
        = (t₁ * f (z (v 2))) * (t₂ * f (z (v (c.length - 1)))) := by ring
      _ = f q * f q := by rw [← hfq1, ← hfq2]
      _ = f q ^ 2 := (sq _).symm
  have hfq_ne : f q ≠ 0 := by rw [hfq1]; exact mul_ne_zero ht₁.ne' (hf_ne 2 (by omega) (by omega))
  have hpos_prod : 0 < t₁ * t₂ * (f (z (v 2)) * f (z (v (c.length - 1)))) := by
    rw [hsq]; exact sq_pos_of_ne_zero hfq_ne
  nlinarith [mul_pos ht₁ ht₂]

/-! ### 6. Structure of the Diameter Graph (`thm:Woodall` & `thr:structure_diametergraph`) -/

private theorem no_chord_of_isCycle {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {u : Fin n} {c : (diameterGraph z).Walk u u} (hc : c.IsCycle)
    {a b : Fin n} (ha : a ∈ c.support) (hb : b ∈ c.support)
    (hadj : (diameterGraph z).Adj a b) : s(a, b) ∈ c.edges := by
  classical
  by_contra hnot
  let c' := c.rotate a ha
  have hc' : c'.IsCycle := hc.rotate ha
  have hmem_b : b ∈ c'.support := (c.mem_support_rotate_iff a ha).mpr hb
  have hnot' : s(a, b) ∉ c'.edges := fun h ↦ hnot ((c.rotate_edges a ha).mem_iff.mp h)
  rcases hce : c' with _ | @⟨_, w, _, hadj1, p⟩
  · exact hc'.ne_nil hce
  · have hp_path : p.IsPath := by
      rw [hce] at hc'; exact ((Walk.cons_isCycle_iff p hadj1).mp hc').1
    have hb_supp : b ∈ p.support := by
      have hsupp : c'.support = a :: p.support := by rw [hce, Walk.support_cons]
      rw [hsupp, List.mem_cons] at hmem_b; exact hmem_b.resolve_left hadj.ne'
    let q₁ : (diameterGraph z).Walk w b := p.takeUntil b hb_supp
    let q₂ : (diameterGraph z).Walk b a := p.dropUntil b hb_supp
    have hspec : q₁.append q₂ = p := p.take_spec hb_supp
    have hc₂ : (Walk.cons hadj q₂).IsCycle := (Walk.cons_isCycle_iff q₂ hadj).mpr
      ⟨hp_path.dropUntil hb_supp, fun h ↦ hnot' (by
        rw [hce, Walk.edges_cons]
        exact List.mem_cons_of_mem _ ((p.edges_dropUntil_subset_edges hb_supp) h))⟩
    have ha_not_q1 : a ∉ q₁.support := by
      have hq2_nn : ¬q₂.Nil := Walk.not_nil_of_ne hadj.ne'
      have ha_q2 : a ∈ q₂.tail.support := by
        rw [Walk.support_tail_of_not_nil q₂ hq2_nn]
        exact q₂.end_mem_tail_support hq2_nn
      exact fun haq1 ↦
        Walk.IsPath.disjoint_support_of_append (hspec ▸ hp_path) hq2_nn haq1 ha_q2
    have hc₁ : (Walk.cons hadj.symm (Walk.cons hadj1 q₁)).IsCycle := by
      refine (Walk.cons_isCycle_iff (Walk.cons hadj1 q₁) hadj.symm).mpr
        ⟨(Walk.cons_isPath_iff hadj1 q₁).mpr ⟨hp_path.takeUntil hb_supp, ha_not_q1⟩, fun h ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at h; apply hnot'; rw [hce, Walk.edges_cons]
      rcases h with h | h
      · rw [Sym2.eq_swap] at h; rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Sym2.eq_swap ▸ p.edges_takeUntil_subset_edges hb_supp h)
    have hodd_c' : Odd c'.length := by
      rw [show c'.length = c.length from c.length_rotate a ha]
      exact diameterGraph_no_even_cycle hz c hc
    have hlen_sum : (Walk.cons hadj.symm (Walk.cons hadj1 q₁)).length +
        (Walk.cons hadj q₂).length = c'.length + 2 := by
      have hlen_p : q₁.length + q₂.length = p.length := by rw [← Walk.length_append, hspec]
      have hlen_c' : c'.length = p.length + 1 := by rw [hce, Walk.length_cons]
      simp only [Walk.length_cons]; omega
    obtain ⟨m₁, hm₁⟩ := diameterGraph_no_even_cycle hz _ hc₁
    obtain ⟨m₂, hm₂⟩ := diameterGraph_no_even_cycle hz _ hc₂
    obtain ⟨mc, hmc⟩ := hodd_c'
    omega

private theorem no_edge_disjoint_from_odd_cycle {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z)
    {u : Fin n} {c : (diameterGraph z).Walk u u} (hodd : Odd c.length)
    {x y : Fin n} (hadj : (diameterGraph z).Adj x y) (hx : x ∉ c.support)
    (hy : y ∉ c.support) : False := by
  have hf_ne : ∀ w ∈ c.support, orient (z x) (z y) (z w) ≠ 0 := fun w hw hor ↦
    no_three_collinear_of_isMaximizer hz hadj.ne (fun h ↦ hx (h ▸ hw)) (fun h ↦ hy (h ▸ hw))
      (orient_eq_zero_imp_collinear (hz.injective.ne hadj.ne) hor)
  have hchain := sign_chain_alternating (g := fun k ↦ orient (z x) (z y) (z (c.getVert k)))
    (Nat.zero_le c.length)
    (fun k _ _ ↦ hf_ne _ (c.getVert_mem_support k))
    (fun k _ hk ↦ line_segment_flip_of_adj hz hadj (c.adj_getVert_succ hk)
      (hf_ne _ (c.getVert_mem_support k)) (hf_ne _ (c.getVert_mem_support (k + 1))))
  rw [Nat.sub_zero, Walk.getVert_zero, Walk.getVert_length, hodd.neg_one_pow] at hchain
  linarith [mul_self_nonneg (orient (z x) (z y) (z u))]

/-- **Woodall structure theorem**: for every `n ≥ 1`, the diameter graph
of a maximizer is either a caterpillar or consists of an odd cycle with pendant vertices attached
to it. -/
theorem diameterGraph_isCaterpillar_or_isOddCycleWithPendants {n : ℕ} (hn : 1 ≤ n)
    {z : Fin n → ℂ} (hz : IsMaximizer z) :
    (diameterGraph z).IsCaterpillar ∨ IsOddCycleWithPendants (diameterGraph z) := by
  classical
  let G := diameterGraph z
  have hconn : G.Connected := diameterGraph_connected_of_isMaximizer hn hz
  by_cases hacyc : G.IsAcyclic
  · left
    rw [SimpleGraph.isCaterpillar_iff, SimpleGraph.isCaterpillarForest_iff]
    exact ⟨⟨hconn, hacyc⟩, hacyc, fun v u₁ u₂ u₃ hv1 hv2 hv3 hn1 hn2 hn3 ↦
      diameterGraph_no_three_nontrivial_neighbors hz.injective hz.feasible
        v u₁ u₂ u₃ hv1 hv2 hv3 hn1 hn2 hn3⟩
  · right
    have hn3 : 3 ≤ n := by simpa using G.three_le_card_of_not_isAcyclic hacyc
    have hE_le : G.edgeFinset.card ≤ n := diameterGraph_edge_card_le hz.injective hz.feasible
    have hE_ge : n ≤ G.edgeFinset.card + 1 := by
      have h := hconn.card_vert_le_card_edgeSet_add_one
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
        ← SimpleGraph.edgeFinset_card] at h
    have hE_ne : G.edgeFinset.card + 1 ≠ n := fun heq ↦ hacyc <|
      (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.edgeFinset_card]
        exact heq⟩).isAcyclic
    have hE_eq : G.edgeFinset.card = n := by omega
    obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hacyc
    have hodd : Odd c.length := diameterGraph_no_even_cycle hz c hc
    have hchords : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b ↔ s(a, b) ∈ c.edges :=
      fun a ha b hb ↦ ⟨fun hadj ↦ no_chord_of_isCycle hz hc ha hb hadj, c.adj_of_mem_edges⟩
    have hno_disj : ∀ x y : Fin n, G.Adj x y → x ∈ c.support ∨ y ∈ c.support := by
      intro x y hadj; by_contra hnot; push Not at hnot
      exact no_edge_disjoint_from_odd_cycle hz hodd hadj hnot.1 hnot.2
    let S : Finset (Fin n) := c.support.toFinset
    let Ecyc : Finset (Sym2 (Fin n)) := c.edges.toFinset
    have hEcyc_sub : Ecyc ⊆ G.edgeFinset := fun e he ↦
      G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hEcyc_card : Ecyc.card = S.card := by
      have h1 : Ecyc.card = c.edges.length := List.toFinset_card_of_nodup hc.edges_nodup
      have h2 : c.edges.length = c.length := c.length_edges
      have h4 : c.support.tail.toFinset = S := by
        ext v; simp only [S, List.mem_toFinset]
        refine ⟨List.mem_of_mem_tail, fun hv ↦ ?_⟩
        have hhead : c.support = u :: c.support.tail := by
          cases hsupp : c.support with
          | nil => exact absurd hsupp c.support_ne_nil
          | cons a t => simpa [hsupp] using c.head_support
        rw [hhead, List.mem_cons] at hv
        exact hv.elim
          (fun h ↦ h ▸ c.end_mem_tail_support (mt Walk.eq_nil_iff_nil.mpr hc.ne_nil)) id
      have h5 : S.card = c.support.tail.length := by
        rw [← h4, List.toFinset_card_of_nodup hc.support_nodup]
      have h6 : c.support.tail.length = c.length := by
        have := c.length_support
        cases hsupp : c.support with
        | nil => exact absurd hsupp c.support_ne_nil
        | cons _ t => simp [hsupp] at this ⊢; omega
      omega
    let Eout : Finset (Sym2 (Fin n)) := G.edgeFinset \ Ecyc
    have hEout_card1 : Eout.card = (Finset.univ \ S).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hEcyc_sub
      change Eout.card + Ecyc.card = G.edgeFinset.card at h1
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at h2; omega
    have hEout_card2 : Eout.card = ∑ v ∈ Finset.univ \ S, G.degree v := by
      have hbij : ((Finset.univ \ S).sigma fun v ↦ G.neighborFinset v).card = Eout.card := by
        refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
        · rintro ⟨v, w⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
            SimpleGraph.mem_neighborFinset] at hp
          refine Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hp.2, fun hmem ↦ hp.1 ?_⟩
          exact List.mem_toFinset.mpr (c.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hmem))
        · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
            SimpleGraph.mem_neighborFinset] at hp₁ hp₂
          have hw₂ : w₂ ∈ S := List.mem_toFinset.mpr
            ((hno_disj v₂ w₂ hp₂.2).resolve_left fun h ↦ hp₂.1 (List.mem_toFinset.mpr h))
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd hw₂ hp₁.1
        · intro e he; obtain ⟨heG, heNotCyc⟩ := Finset.mem_sdiff.mp he
          rw [G.mem_edgeFinset] at heG
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at heG
            by_cases ha : a ∈ S
            · by_cases hb : b ∈ S
              · exact absurd (List.mem_toFinset.mpr
                  ((hchords a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)).mp heG))
                  heNotCyc
              · refine ⟨⟨b, a⟩, ?_, Sym2.eq_swap⟩
                simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  SimpleGraph.mem_neighborFinset]
                exact ⟨hb, heG.symm⟩
            · refine ⟨⟨a, b⟩, ?_, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
                SimpleGraph.mem_neighborFinset]
              exact ⟨ha, heG⟩
      rw [← hbij, Finset.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ G.card_neighborFinset_eq_degree v
    have hdeg_ge1 : ∀ v ∈ Finset.univ \ S, 1 ≤ G.degree v := fun v _ ↦
      degree_pos_of_isMaximizer (by omega : 2 ≤ n) hz v
    have hdeg_eq1 : ∀ v ∈ Finset.univ \ S, G.degree v = 1 := by
      intro v hv; by_contra hne
      have hsum_lt : (∑ _w ∈ Finset.univ \ S, 1) < ∑ w ∈ Finset.univ \ S, G.degree w :=
        Finset.sum_lt_sum hdeg_ge1 ⟨v, hv, by have := hdeg_ge1 v hv; omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_lt; omega
    rw [isOddCycleWithPendants_def]
    refine ⟨u, c, hc, hodd, hchords, fun v hv ↦ ?_⟩
    have hdeg1 := hdeg_eq1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
      fun h ↦ hv (List.mem_toFinset.mp h)⟩)
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨w, hw⟩ := hdeg1
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (by simp [hw])
    refine ⟨w, (hno_disj v w hvw).resolve_left hv, fun x ↦ ?_⟩
    rw [← G.mem_neighborFinset v x, hw, Finset.mem_singleton]

/-- **Main structural theorem**: for every `n ≥ 1`, the
diameter graph of a maximizer is either unicyclic or a caterpillar. -/
theorem diameterGraph_isUnicyclic_or_isCaterpillar {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : IsMaximizer z) [DecidableRel (diameterGraph z).Adj] :
    (diameterGraph z).IsUnicyclic ∨ (diameterGraph z).IsCaterpillar :=
  (diameterGraph_isCaterpillar_or_isOddCycleWithPendants hn hz).elim Or.inr
    fun h ↦ Or.inl h.isUnicyclic

end Papers.arxiv_2603_07088
