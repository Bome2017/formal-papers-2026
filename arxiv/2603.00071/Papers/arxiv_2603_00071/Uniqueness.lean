module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00071.Formulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Papers.arxiv_2603_00071.Existence
import Papers.arxiv_2603_00071.Optimality
import Papers.arxiv_2603_00071.Preliminaries

/-!
# Uniqueness of Optimal Solutions for the Generalized Heron–Waist Problem

This module formalizes Section 3.2 (`Uniqueness of Optimal Solutions`: Remark 3.5 and
Theorem 3.6, lines 859–992 of `Heron_Waist_Final.tex`,
`arXiv:2603.00071v1`) for the Generalized Heron–Waist Problem (GHWP).

## Main declarations

- **Strict separation & Remark 3.5**:
  `Papers.arxiv_2603_00071.sum_weighted_unit_sub_ne_zero_of_strict_sep`,
  `Papers.arxiv_2603_00071.sum_unit_sub_ne_zero_of_strict_sep`,
  `Papers.arxiv_2603_00071.mem_frontier_of_neg_sum_unit_mem_normalCone`,
  `Papers.arxiv_2603_00071.exists_lt_ghpObj_of_mem_interior`,
  `Papers.arxiv_2603_00071.sInf_ghpObj_lt_of_mem_interior`.
- **Interior hyperplane separation & `m = 1` equivalence**:
  `Papers.arxiv_2603_00071.exists_strictSep_of_mem_interior_disjoint_convex`,
  `Papers.arxiv_2603_00071.isGeneralPosition_one_iff_isSymmetricGeneralPosition`.
- **Uniqueness theorems (sharp repairs of Theorem 3.6)**:
  `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition`,
  `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isGeneralPosition`,
  `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_one`.

## Source correspondence

Anchored to Section 3.2 (`\label{subsec:uniqueness}`, lines 859–992) of
`Heron_Waist_Final.tex`:
- `\label{rem:boundary_characterization}` (Remark 3.5, lines 884–898):
  `Papers.arxiv_2603_00071.sum_weighted_unit_sub_ne_zero_of_strict_sep`,
  `Papers.arxiv_2603_00071.sum_unit_sub_ne_zero_of_strict_sep`,
  `Papers.arxiv_2603_00071.mem_frontier_of_neg_sum_unit_mem_normalCone`,
  `Papers.arxiv_2603_00071.exists_lt_ghpObj_of_mem_interior`,
  `Papers.arxiv_2603_00071.sInf_ghpObj_lt_of_mem_interior`.
- `\label{thm:uniqueness}` (Theorem 3.6, lines 901–992):
  `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition`
  (all `m ≥ 1`), `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isGeneralPosition`
  (`3 ≤ m`), and `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_one` (`m = 1`).

## Formalization notes

- **Remark 3.5 (`\label{rem:boundary_characterization}`, line 892)**: the forward implication
  from the normal-cone inclusion `-(∑ i, ‖x̄ - x_i‖⁻¹ • (x̄ - x_i)) ∈ N_S(x̄)` to
  `x̄ ∈ \mathrm{bd}(S)` holds under strict hyperplane separation
  (`Papers.arxiv_2603_00071.mem_frontier_of_neg_sum_unit_mem_normalCone`), together with strict
  non-optimality of every interior point
  (`Papers.arxiv_2603_00071.exists_lt_ghpObj_of_mem_interior` and
  `Papers.arxiv_2603_00071.sInf_ghpObj_lt_of_mem_interior`). The displayed `\iff` converse fails
  at boundary points in general.
- **Theorem 3.6 (`\label{thm:uniqueness}`, lines 901–908)**:
  - For `m = 2`, the source's `Definition 3.1` (`IsGeneralPosition C S`) does not exclude
    `S ∩ \mathrm{conv}(⋃ i, C i) ≠ ∅`, allowing two optimal solutions to agree on all chain
    coordinates and differ only at the hub coordinate.
  - Adding symmetric general position (`IsSymmetricGeneralPosition C S`) yields uniqueness for
    all `m ≥ 1`
    (`Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition`).
  - Under the original `IsGeneralPosition C S`, uniqueness holds for `m = 1`
    (`Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_one`, via
    `Papers.arxiv_2603_00071.isGeneralPosition_one_iff_isSymmetricGeneralPosition`) and for all
    `3 ≤ m` even when `S` is only assumed convex
    (`Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isGeneralPosition`), because shared
    chain coordinates with distinct hubs force `{a_0, a_1, a_2}` to be collinear.
  - Moreover, strict positivity `0 < ρ_i` of the cyclic waist weights is unnecessary: `0 ≤ ρ_i`
    together with `0 < ω_i` already suffices for both existence and uniqueness.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2603_00071

/-! ### Strict hyperplane separation and Remark 3.5 -/

section BoundaryCharacterization

/-- A nonnegative weighted sum of normalized direction vectors `(z - y_i) / ‖z - y_i‖` with at
least one strictly positive weight cannot vanish whenever `z` is strictly separated from `{y_i}` by
a hyperplane `⟪v, z⟫_ℝ < α ≤ ⟪v, y_i⟫_ℝ`. -/
theorem sum_weighted_unit_sub_ne_zero_of_strict_sep {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) {y : ι → E} {z v : E} {α : ℝ} (hz : ⟪v, z⟫_ℝ < α)
    (hy : ∀ i, α ≤ ⟪v, y i⟫_ℝ) :
    ∑ i : ι, w i • (‖z - y i‖⁻¹ • (z - y i)) ≠ 0 := by
  intro hsum
  have hinner0 : ⟪v, ∑ i : ι, w i • (‖z - y i‖⁻¹ • (z - y i))⟫_ℝ = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_sum] at hinner0
  have hterm_nonpos : ∀ i : ι, ⟪v, w i • (‖z - y i‖⁻¹ • (z - y i))⟫_ℝ ≤ 0 := by
    intro i
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right]
    have hdiff : ⟪v, z⟫_ℝ - ⟪v, y i⟫_ℝ < 0 := by linarith [hy i]
    exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg i)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hdiff.le)
  obtain ⟨i₀, hi₀_pos⟩ := hw_pos
  have hi₀_lt : ⟪v, w i₀ • (‖z - y i₀‖⁻¹ • (z - y i₀))⟫_ℝ < 0 := by
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right]
    have hdiff : ⟪v, z⟫_ℝ - ⟪v, y i₀⟫_ℝ < 0 := by linarith [hy i₀]
    have hne : z - y i₀ ≠ 0 := by
      intro h0
      have heq : z = y i₀ := sub_eq_zero.1 h0
      rw [heq] at hz
      linarith [hy i₀]
    have hinv : 0 < ‖z - y i₀‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
    exact mul_neg_of_pos_of_neg hi₀_pos (mul_neg_of_pos_of_neg hinv hdiff)
  have hsum_lt : (∑ i : ι, ⟪v, w i • (‖z - y i‖⁻¹ • (z - y i))⟫_ℝ) < 0 := by
    calc
      (∑ i : ι, ⟪v, w i • (‖z - y i‖⁻¹ • (z - y i))⟫_ℝ)
          < ∑ _i : ι, (0 : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ hterm_nonpos i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
      _ = 0 := by simp
  linarith

/-- Unit-weight specialization of `sum_weighted_unit_sub_ne_zero_of_strict_sep`: over a nonempty
finite index type, `∑ i, ‖z - y i‖⁻¹ • (z - y i) ≠ 0` under `⟪v, z⟫_ℝ < α ≤ ⟪v, y i⟫_ℝ`. -/
theorem sum_unit_sub_ne_zero_of_strict_sep {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {z v : E} {α : ℝ}
    (hz : ⟪v, z⟫_ℝ < α) (hy : ∀ i, α ≤ ⟪v, y i⟫_ℝ) :
    ∑ i : ι, ‖z - y i‖⁻¹ • (z - y i) ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [one_smul] using
    sum_weighted_unit_sub_ne_zero_of_strict_sep (w := fun _ : ι ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) ⟨i₀, zero_lt_one⟩ hz hy

/-- Forward implication of the boundary characterization: when `{xPts i}` is strictly separated from
`S` by a hyperplane and
`-(∑ i, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)) ∈ Optimization.normalCone S xBar`,
the point `xBar` necessarily belongs to `frontier S`. -/
theorem mem_frontier_of_neg_sum_unit_mem_normalCone {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {xPts : ι → E} {xBar v : E}
    {α : ℝ} (hsep_S : ∀ y ∈ S, ⟪v, y⟫_ℝ < α) (hsep_pts : ∀ i : ι, α < ⟪v, xPts i⟫_ℝ)
    (hnorm : -(∑ i : ι, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)) ∈ Optimization.normalCone S xBar) :
    xBar ∈ frontier S := by
  have hxS : xBar ∈ S := (Optimization.mem_normalCone_iff.1 hnorm).1
  refine ⟨subset_closure hxS, fun hx_int ↦ ?_⟩
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hx_int, Set.mem_singleton_iff,
    neg_eq_zero] at hnorm
  exact sum_unit_sub_ne_zero_of_strict_sep (hsep_S xBar hxS) (fun i ↦ (hsep_pts i).le) hnorm

/-- Any interior point `xBar ∈ interior S` strictly separated from `{xPts i}` can be strictly
improved within `S` for the unweighted singleton Heron objective `x ↦ ∑ i, ‖x - xPts i‖`. -/
theorem exists_lt_ghpObj_of_mem_interior {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {xPts : ι → E} {xBar v : E}
    {α : ℝ} (hsep_S : ∀ y ∈ S, ⟪v, y⟫_ℝ < α) (hsep_pts : ∀ i : ι, α < ⟪v, xPts i⟫_ℝ)
    (hxBar : xBar ∈ interior S) :
    ∃ y ∈ S, (∑ i : ι, ‖y - xPts i‖) < ∑ i : ι, ‖xBar - xPts i‖ := by
  let g : E := ∑ i : ι, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)
  have hxBar_S : xBar ∈ S := interior_subset hxBar
  have hg_ne : g ≠ 0 :=
    sum_unit_sub_ne_zero_of_strict_sep (hsep_S xBar hxBar_S) fun i ↦ (hsep_pts i).le
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  have hderiv_i : ∀ i : ι, HasFDerivAt (fun x : E ↦ ‖x - xPts i‖)
      (‖xBar - xPts i‖⁻¹ • innerSL ℝ (xBar - xPts i)) xBar := by
    intro i
    have hne_i : xBar - xPts i ≠ 0 := by
      intro h0
      have heq : xBar = xPts i := sub_eq_zero.1 h0
      have hlt1 := hsep_S xBar hxBar_S
      have hlt2 := hsep_pts i
      rw [heq] at hlt1
      linarith
    have hsub : HasFDerivAt (fun y : E ↦ y - xPts i) (ContinuousLinearMap.id ℝ E) xBar :=
      (hasFDerivAt_id xBar).sub_const (xPts i)
    have hsq : HasFDerivAt (fun y : E ↦ ‖y - xPts i‖ ^ 2)
        (2 • innerSL ℝ (xBar - xPts i)) xBar := by
      simpa using HasFDerivAt.norm_sq hsub
    have hpos : 0 < ‖xBar - xPts i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne_i)
    have hsqrt := HasFDerivAt.sqrt hsq hpos.ne'
    have hnorm_eq : (fun y : E ↦ Real.sqrt (‖y - xPts i‖ ^ 2)) = fun y : E ↦ ‖y - xPts i‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hnorm_eq] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [(norm_pos_iff.2 hne_i).ne']
  have hderiv_sum : HasFDerivAt (fun x : E ↦ ∑ i : ι, ‖x - xPts i‖)
      (∑ i : ι, ‖xBar - xPts i‖⁻¹ • innerSL ℝ (xBar - xPts i)) xBar :=
    HasFDerivAt.fun_sum fun i _ ↦ hderiv_i i
  have hline : HasDerivAt (fun t : ℝ ↦ xBar + t • (-g)) (-g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-g)).const_add xBar
  have hcomp : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, ‖(xBar + t • (-g)) - xPts i‖)
      (-‖g‖ ^ 2) 0 := by
    have hfd : HasFDerivAt (fun x : E ↦ ∑ i : ι, ‖x - xPts i‖)
        (∑ i : ι, ‖xBar - xPts i‖⁻¹ • innerSL ℝ (xBar - xPts i)) (xBar + (0 : ℝ) • (-g)) := by
      simpa using hderiv_sum
    refine (hfd.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
    rw [sum_apply]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_right, mul_neg,
      Finset.sum_neg_distrib, ← real_inner_smul_left, ← sum_inner]
    change -⟪g, g⟫_ℝ = -‖g‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have hslope := hcomp.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * ((∑ i : ι, ‖(xBar + t • (-g)) - xPts i‖) - ∑ i : ι, ‖xBar - xPts i‖) < 0 := by
    have hlt := hslope.eventually (isOpen_Iio.mem_nhds (by nlinarith [hg_pos] : -‖g‖ ^ 2 < 0))
    refine hlt.mono fun t ht ↦ ?_
    simpa [zero_add, zero_smul, add_zero, smul_eq_mul] using ht
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hxBar)
  have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r / ‖g‖ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (div_pos hr_pos hg_pos)) fun _ ht ↦ ht
  obtain ⟨t, ht_neg, ht_pos, ht_lt⟩ := (hev_neg.and hev_ball).exists
  refine ⟨xBar + t • (-g), hr_ball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
      Real.norm_of_nonneg ht_pos.le]
    exact (lt_div_iff₀ hg_pos).1 ht_lt
  · have hmul : (∑ i : ι, ‖(xBar + t • (-g)) - xPts i‖) - ∑ i : ι, ‖xBar - xPts i‖ < 0 := by
      nlinarith [inv_pos.2 ht_pos]
    linarith

/-- Any interior point `xBar ∈ interior S` strictly separated from `{xPts i}` attains an
objective value strictly greater than `sInf ((fun x ↦ ∑ i, ‖x - xPts i‖) '' S)`. -/
theorem sInf_ghpObj_lt_of_mem_interior {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {xPts : ι → E} {xBar v : E}
    {α : ℝ} (hsep_S : ∀ y ∈ S, ⟪v, y⟫_ℝ < α) (hsep_pts : ∀ i : ι, α < ⟪v, xPts i⟫_ℝ)
    (hxBar : xBar ∈ interior S) :
    sInf ((fun x ↦ ∑ i : ι, ‖x - xPts i‖) '' S) < ∑ i : ι, ‖xBar - xPts i‖ := by
  obtain ⟨y, hyS, hlt⟩ := exists_lt_ghpObj_of_mem_interior hsep_S hsep_pts hxBar
  have hbdd : BddBelow ((fun x : E ↦ ∑ i : ι, ‖x - xPts i‖) '' S) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ norm_nonneg _⟩
  exact (csInf_le hbdd ⟨y, hyS, rfl⟩).trans_lt hlt

end BoundaryCharacterization

/-! ### Interior hyperplane separation and `m = 1` equivalence -/

section SeparationHelpers

/-- In a finite-dimensional real inner product space, any interior point `x ∈ interior A` of a
convex set `A` disjoint from a nonempty convex set `B` is strictly separated from `B` by a nonzero
linear functional `v` with `⟪v, x⟫_ℝ < α` and `α ≤ ⟪v, y⟫_ℝ` for all `y ∈ B`. -/
theorem exists_strictSep_of_mem_interior_disjoint_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E} (hB_ne : B.Nonempty)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B) (hdisj : Disjoint A B) {x : E}
    (hx : x ∈ interior A) :
    ∃ v : E, v ≠ 0 ∧ ∃ α : ℝ, ⟪v, x⟫_ℝ < α ∧ ∀ y ∈ B, α ≤ ⟪v, y⟫_ℝ := by
  obtain ⟨v, hv_ne, α, hA_le, hB_ge⟩ :=
    exists_hyperplane_sep_disjoint_convex ⟨x, interior_subset hx⟩ hB_ne hA_conv hB_conv hdisj
  refine ⟨v, hv_ne, α, lt_of_le_of_ne (hA_le x (interior_subset hx)) ?_, hB_ge⟩
  intro hxeq
  have hv_cone : v ∈ Optimization.normalCone A x := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨interior_subset hx, fun z hz ↦ ?_⟩
    rw [inner_sub_right, hxeq]
    linarith [hA_le z hz]
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hx, Set.mem_singleton_iff]
    at hv_cone
  exact hv_ne hv_cone

private lemma disjoint_hub_of_isGeneralPosition {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S) (i : Fin m) :
    Disjoint (C i) S :=
  (hgp i).mono_right fun _ hx ↦ subset_convexHull ℝ _ (Or.inr hx)

private lemma disjoint_chain_of_isGeneralPosition {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (C i) (C j) :=
  (hgp i).mono_right fun _ hx ↦
    subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion hij.symm hx))

private lemma mem_exclConvexHull_of_between {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} {i j k : Fin m} (hij : j ≠ i) (hik : k ≠ i)
    {p q v p₀ : E} (hp : p ∈ C j) (hq : q ∈ C k)
    {r₀ r₁ r₂ : ℝ} (hp_eq : p = r₁ • v +ᵥ p₀) (hq_eq : q = r₂ • v +ᵥ p₀)
    (hr1 : r₁ ≤ r₀) (hr2 : r₀ ≤ r₂) (hne : r₁ ≠ r₂) :
    r₀ • v +ᵥ p₀ ∈ exclConvexHull C S i := by
  have hden : 0 < r₂ - r₁ := sub_pos.2 (lt_of_le_of_ne (hr1.trans hr2) hne)
  let t : ℝ := (r₀ - r₁) / (r₂ - r₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hr1) hden.le
  have ht1 : 0 ≤ 1 - t := by
    rw [sub_nonneg]
    exact (div_le_one hden).2 (sub_le_sub_right hr2 r₁)
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hp_mem : p ∈ (⋃ l ∈ ({l : Fin m | l ≠ i}), C l) ∪ S :=
    Or.inl (Set.mem_biUnion hij hp)
  have hq_mem : q ∈ (⋃ l ∈ ({l : Fin m | l ≠ i}), C l) ∪ S :=
    Or.inl (Set.mem_biUnion hik hq)
  have hconv := (convex_convexHull ℝ ((⋃ l ∈ ({l : Fin m | l ≠ i}), C l) ∪ S))
    (subset_convexHull ℝ _ hp_mem) (subset_convexHull ℝ _ hq_mem) ht1 ht0 hsum
  have hpt : (1 - t) • p + t • q = r₀ • v +ᵥ p₀ := by
    rw [hp_eq, hq_eq, vadd_eq_add, vadd_eq_add, vadd_eq_add]
    have hcoeff : (1 - t) * r₁ + t * r₂ = r₀ := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    calc (1 - t) • (r₁ • v + p₀) + t • (r₂ • v + p₀)
        = ((1 - t) * r₁ + t * r₂) • v + ((1 - t) + t) • p₀ := by module
      _ = r₀ • v + p₀ := by rw [hcoeff, hsum, one_smul]
  rwa [hpt] at hconv

private lemma not_collinear_of_isGeneralPosition {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hgp : IsGeneralPosition C S) {a : Fin m → E}
    (ha : ∀ i, a i ∈ C i) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcol : Collinear ℝ ({a i, a j, a k} : Set E)) : False := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨r₀, hr₀⟩ := hv (a i) (by simp)
  obtain ⟨r₁, hr₁⟩ := hv (a j) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (a k) (by simp)
  have h01 : r₀ ≠ r₁ := fun h ↦
    (disjoint_chain_of_isGeneralPosition hgp hij).notMem_of_mem_left (ha i)
      (by rw [hr₀, h, ← hr₁]; exact ha j)
  have h02 : r₀ ≠ r₂ := fun h ↦
    (disjoint_chain_of_isGeneralPosition hgp hik).notMem_of_mem_left (ha i)
      (by rw [hr₀, h, ← hr₂]; exact ha k)
  have h12 : r₁ ≠ r₂ := fun h ↦
    (disjoint_chain_of_isGeneralPosition hgp hjk).notMem_of_mem_left (ha j)
      (by rw [hr₁, h, ← hr₂]; exact ha k)
  rcases le_total r₁ r₀ with h10 | h01'
  · rcases le_total r₀ r₂ with h02' | h20
    · exact (hgp i).notMem_of_mem_left (ha i)
        (hr₀ ▸ mem_exclConvexHull_of_between hij.symm hik.symm (ha j) (ha k) hr₁ hr₂ h10 h02' h12)
    · rcases le_total r₁ r₂ with h12' | h21
      · exact (hgp k).notMem_of_mem_left (ha k)
          (hr₂ ▸ mem_exclConvexHull_of_between hjk hik (ha j) (ha i) hr₁ hr₀ h12' h20 h01.symm)
      · exact (hgp j).notMem_of_mem_left (ha j)
          (hr₁ ▸ mem_exclConvexHull_of_between hjk.symm hij (ha k) (ha i) hr₂ hr₀ h21 h10 h02.symm)
  · rcases le_total r₁ r₂ with h12' | h21
    · exact (hgp j).notMem_of_mem_left (ha j)
        (hr₁ ▸ mem_exclConvexHull_of_between hij hjk.symm (ha i) (ha k) hr₀ hr₂ h01' h12' h02)
    · rcases le_total r₀ r₂ with h02' | h20
      · exact (hgp k).notMem_of_mem_left (ha k)
          (hr₂ ▸ mem_exclConvexHull_of_between hik hjk (ha i) (ha j) hr₀ hr₁ h02' h21 h01)
      · exact (hgp i).notMem_of_mem_left (ha i)
          (hr₀ ▸ mem_exclConvexHull_of_between hik.symm hij.symm (ha k) (ha j) hr₂ hr₁ h20 h01'
            h12.symm)

/-- When `m = 1` and `C 0` is convex, `IsGeneralPosition C S` is equivalent to
`IsSymmetricGeneralPosition C S`. -/
theorem isGeneralPosition_one_iff_isSymmetricGeneralPosition {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {C : Fin 1 → Set E} {S : Set E} (hC0 : Convex ℝ (C 0)) :
    IsGeneralPosition C S ↔ IsSymmetricGeneralPosition C S := by
  rw [isSymmetricGeneralPosition_iff]
  refine ⟨fun hgp ↦ ⟨hgp, ?_⟩, fun h ↦ h.1⟩
  have hUnion : (⋃ i : Fin 1, C i) = C 0 := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ Subsingleton.elim i 0 ▸ hi, fun hz ↦ ⟨0, hz⟩⟩
  rw [hUnion, hC0.convexHull_eq]
  exact (disjoint_hub_of_isGeneralPosition hgp 0).symm

end SeparationHelpers

/-! ### Sharp repairs of the uniqueness theorem -/

section Uniqueness

private lemma ne_add_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := by
  intro heq
  have h01 : (1 : Fin m) = 0 := by simpa using heq.symm
  have hval := congrArg Fin.val h01
  rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
  omega

private lemma chain_coord_notMem_interior_of_isGHWPOptimal {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Fin m → Set E} {S : Set E} (hneS : S.Nonempty)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hS_conv : Convex ℝ S) (hgp : IsGeneralPosition C S)
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i)
    {u : GHWPPoint m E} (hopt : IsGHWPOptimal ρ ω C S u) {k : Fin m}
    (hk : u.ofLp.1 k ∈ interior (C k)) : False := by
  have hzero := chainForce_eq_zero_of_isGHWPOptimal_of_mem_interior hC_conv hS_conv
    (fun _ _ hij ↦ disjoint_chain_of_isGeneralPosition hgp hij)
    (disjoint_hub_of_isGeneralPosition hgp) hρ (fun i ↦ (hω i).le) hopt hk
  have hu := hopt.1
  rw [mem_ghwpFeasible_iff] at hu
  by_cases hm2 : 2 ≤ m
  · have hne_add : k + 1 ≠ k := (ne_add_one_of_two_le hm2 k).symm
    have hne_sub : k - 1 ≠ k := fun h ↦
      ne_add_one_of_two_le hm2 (k - 1) (by rw [sub_add_cancel]; exact h)
    have hexcl_ne : (exclConvexHull C S k).Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hneS
      exact ⟨s₀, subset_convexHull ℝ _ (Or.inr hs₀)⟩
    obtain ⟨v, _, α, hsep_k, hsep_excl⟩ :=
      exists_strictSep_of_mem_interior_disjoint_convex hexcl_ne (hC_conv k)
        (convex_convexHull ℝ _) (hgp k) hk
    let w : Fin 3 → ℝ := ![ρ (k - 1), ρ k, ω k]
    let y : Fin 3 → E := ![u.ofLp.1 (k - 1), u.ofLp.1 (k + 1), u.ofLp.2]
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact hρ (k - 1)
      · exact hρ k
      · exact (hω k).le
    have hw_pos : ∃ i₀ : Fin 3, 0 < w i₀ := ⟨2, hω k⟩
    have hy_sep : ∀ i : Fin 3, α ≤ ⟪v, y i⟫_ℝ := by
      intro i
      fin_cases i
      · exact hsep_excl _ (subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion hne_sub (hu.1 (k - 1)))))
      · exact hsep_excl _ (subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion hne_add (hu.1 (k + 1)))))
      · exact hsep_excl _ (subset_convexHull ℝ _ (Or.inr hu.2))
    have hne0 := sum_weighted_unit_sub_ne_zero_of_strict_sep hw_nonneg hw_pos hsep_k hy_sep
    have hsum_eq :
        ∑ i : Fin 3, w i • (‖u.ofLp.1 k - y i‖⁻¹ • (u.ofLp.1 k - y i)) =
          ghwpChainForce ρ ω u k := by
      rw [Fin.sum_univ_three, ghwpChainForce_def]
      simp [w, y, add_assoc]
    exact hne0 (hsum_eq.trans hzero)
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    have hsub : k - 1 = k := Subsingleton.elim (k - 1) k
    have hadd : k + 1 = k := Subsingleton.elim (k + 1) k
    rw [ghwpChainForce_def, hsub, hadd, sub_self, norm_zero, inv_zero, smul_zero, smul_zero,
      zero_add, zero_add] at hzero
    have hrad : u.ofLp.1 k ≠ u.ofLp.2 := fun h ↦
      (disjoint_hub_of_isGeneralPosition hgp k).notMem_of_mem_left (hu.1 k) (h ▸ hu.2)
    have hnorm_pos : 0 < ‖u.ofLp.1 k - u.ofLp.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hrad)
    rcases smul_eq_zero.1 hzero with hω0 | hdir0
    · exact (hω k).ne' hω0
    · rcases smul_eq_zero.1 hdir0 with hinv0 | hvec0
      · exact (inv_pos.2 hnorm_pos).ne' hinv0
      · exact sub_ne_zero.2 hrad hvec0

private lemma eq_smul_of_norm_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E} (h : ‖p + q‖ = ‖p‖ + ‖q‖) : ‖q‖ • p = ‖p‖ • q := by
  have hsq : ‖p + q‖ ^ 2 = (‖p‖ + ‖q‖) ^ 2 := by rw [h]
  rw [norm_add_sq_real] at hsq
  have hinner : ⟪p, q⟫_ℝ = ‖p‖ * ‖q‖ := by linarith
  have hdiff_sq : ‖‖q‖ • p - ‖p‖ • q‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))

/-- **Uniqueness under Symmetric General Position (all `m ≥ 1`)**: when `C_1, ..., C_m, S` are
nonempty, closed, strictly convex, in symmetric general position (`IsSymmetricGeneralPosition C S`),
at least one constraint set is bounded, `0 ≤ ρ_i`, and `0 < ω_i`, the GHWP admits a unique optimal
solution. -/
theorem existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Fin m → Set E} {S : Set E} (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hC_strict : ∀ i, StrictConvex ℝ (C i)) (hS_strict : StrictConvex ℝ S)
    (hgp : IsSymmetricGeneralPosition C S)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin m, Bornology.IsBounded (C i))
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i) :
    ∃! u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u := by
  have hC_conv : ∀ i, Convex ℝ (C i) := fun i ↦ (hC_strict i).convex
  have hS_conv : Convex ℝ S := hS_strict.convex
  obtain ⟨u₀, hu₀⟩ := exists_isGHWPOptimal_of_pos_omega hneC hneS hclosedC hclosedS hρ hω hbdd
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  by_contra hne
  let mPt : GHWPPoint m E := (1 / 2 : ℝ) • (u + u₀)
  have hmPt_opt : IsGHWPOptimal ρ ω C S mPt :=
    isGHWPOptimal_midpoint hρ (fun i ↦ (hω i).le) hC_conv hS_conv hu hu₀
  rcases exists_midpoint_mem_interior_of_ne hC_strict hS_strict hu.1 hu₀.1 hne with
      ⟨k, hk_int⟩ | hS_int
  · have hk_int' : mPt.ofLp.1 k ∈ interior (C k) := by
      simpa [mPt, WithLp.ofLp_smul, WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply,
        PiLp.smul_apply] using hk_int
    exact chain_coord_notMem_interior_of_isGHWPOptimal hneS hC_conv hS_conv hgp.1 hρ hω
      hmPt_opt hk_int'
  · have hS_int' : mPt.ofLp.2 ∈ interior S := by
      simpa [mPt, WithLp.ofLp_smul, WithLp.ofLp_add, Prod.snd_add] using hS_int
    have hhub0 := hubForce_eq_zero_of_isGHWPOptimal_of_mem_interior hC_conv hS_conv
      (fun _ _ hij ↦ disjoint_chain_of_isGeneralPosition hgp.1 hij)
      (disjoint_hub_of_isGeneralPosition hgp.1) hρ (fun i ↦ (hω i).le) hmPt_opt hS_int'
    let B : Set E := convexHull ℝ (⋃ i : Fin m, C i)
    have hB_ne : B.Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hneC 0
      exact ⟨c₀, subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨0, hc₀⟩)⟩
    obtain ⟨v, _, α, hsep_S, hsep_B⟩ :=
      exists_strictSep_of_mem_interior_disjoint_convex hB_ne hS_conv (convex_convexHull ℝ _)
        hgp.2 hS_int'
    have hy_sep : ∀ i : Fin m, α ≤ ⟪v, mPt.ofLp.1 i⟫_ℝ := fun i ↦
      hsep_B _ (subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨i, hmPt_opt.1.1 i⟩))
    have hne0 := sum_weighted_unit_sub_ne_zero_of_strict_sep (fun i ↦ (hω i).le) ⟨0, hω 0⟩
      hsep_S hy_sep
    rw [ghwpHubForce_def] at hhub0
    exact hne0 hhub0

/-- **Uniqueness under General Position (`3 ≤ m`, convex `S`)**: under `IsGeneralPosition` with
`3 ≤ m`, strict convexity of every `C_i`, convexity of `S`, nonemptiness, closedness, boundedness
of at least one constraint set, `0 ≤ ρ_i`, and `0 < ω_i`, the GHWP admits a unique optimal
solution. -/
theorem existsUnique_isGHWPOptimal_of_isGeneralPosition {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Fin m → Set E} {S : Set E} (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hC_strict : ∀ i, StrictConvex ℝ (C i)) (hS_conv : Convex ℝ S)
    (hgp : IsGeneralPosition C S)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin m, Bornology.IsBounded (C i))
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i) :
    ∃! u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u := by
  have hC_conv : ∀ i, Convex ℝ (C i) := fun i ↦ (hC_strict i).convex
  obtain ⟨u₀, hu₀⟩ := exists_isGHWPOptimal_of_pos_omega hneC hneS hclosedC hclosedS hρ hω hbdd
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  by_contra hne
  let mPt : GHWPPoint m E := (1 / 2 : ℝ) • (u + u₀)
  have hmPt_opt : IsGHWPOptimal ρ ω C S mPt :=
    isGHWPOptimal_midpoint hρ (fun i ↦ (hω i).le) hC_conv hS_conv hu hu₀
  by_cases hchain : ∃ k : Fin m, u.ofLp.1 k ≠ u₀.ofLp.1 k
  · obtain ⟨k, hk_ne⟩ := hchain
    have hk_int : mPt.ofLp.1 k ∈ interior (C k) := by
      have hmem := hC_strict k (hu.1.1 k) (hu₀.1.1 k) hk_ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa [mPt, WithLp.ofLp_smul, WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply,
        PiLp.smul_apply, smul_add] using hmem
    exact chain_coord_notMem_interior_of_isGHWPOptimal hneS hC_conv hS_conv hgp hρ hω
      hmPt_opt hk_int
  · push Not at hchain
    have hhub_ne : u.ofLp.2 ≠ u₀.ofLp.2 := fun hhub ↦ hne (ghwpMk_ext hchain hhub)
    let a : Fin m → E := fun i ↦ u.ofLp.1 i
    let x : E := u.ofLp.2
    let y : E := u₀.ofLp.2
    have hmPt_chain : ∀ i : Fin m, mPt.ofLp.1 i = a i := fun i ↦ by
      simp only [mPt, WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_fst, Prod.fst_add,
        PiLp.smul_apply, PiLp.add_apply, a, hchain i]
      module
    have hmPt_hub : mPt.ofLp.2 = (1 / 2 : ℝ) • (x + y) := rfl
    have hwaist_eq :
        ghwpWaist ρ mPt = (1 / 2 : ℝ) * ghwpWaist ρ u + (1 / 2 : ℝ) * ghwpWaist ρ u₀ := by
      simp only [ghwpWaist_apply, hmPt_chain, a, hchain]
      ring
    have hobj_eq : ghwpObj ρ ω mPt = (1 / 2 : ℝ) * ghwpObj ρ ω u +
        (1 / 2 : ℝ) * ghwpObj ρ ω u₀ := by
      have h1 : ghwpObj ρ ω mPt = ghwpObj ρ ω u :=
        le_antisymm (hmPt_opt.2 u hu.1) (hu.2 mPt hmPt_opt.1)
      have h2 : ghwpObj ρ ω mPt = ghwpObj ρ ω u₀ :=
        le_antisymm (hmPt_opt.2 u₀ hu₀.1) (hu₀.2 mPt hmPt_opt.1)
      linarith
    have hheron_eq :
        (∑ i : Fin m, ω i * ‖a i - (1 / 2 : ℝ) • (x + y)‖) =
          ∑ i : Fin m, ω i * ((1 / 2 : ℝ) * ‖a i - x‖ + (1 / 2 : ℝ) * ‖a i - y‖) := by
      have hsplit := hobj_eq
      rw [ghwpObj_def, ghwpObj_def, ghwpObj_def, hwaist_eq] at hsplit
      have hher : ghwpHeron ω mPt = (1 / 2 : ℝ) * ghwpHeron ω u +
          (1 / 2 : ℝ) * ghwpHeron ω u₀ := by linarith
      rw [ghwpHeron_apply, ghwpHeron_apply, ghwpHeron_apply] at hher
      have hlhs : (∑ i : Fin m, ω i * ‖mPt.ofLp.1 i - mPt.ofLp.2‖) =
          ∑ i : Fin m, ω i * ‖a i - (1 / 2 : ℝ) • (x + y)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hmPt_chain i, hmPt_hub]
      have hrhs : (1 / 2 : ℝ) * (∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖) +
            (1 / 2 : ℝ) * (∑ i : Fin m, ω i * ‖u₀.ofLp.1 i - u₀.ofLp.2‖) =
          ∑ i : Fin m, ω i * ((1 / 2 : ℝ) * ‖a i - x‖ + (1 / 2 : ℝ) * ‖a i - y‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a, x, y, hchain i]
        ring
      rw [← hlhs, ← hrhs]
      exact hher
    have hterm_le : ∀ i ∈ Finset.univ,
        ω i * ‖a i - (1 / 2 : ℝ) • (x + y)‖ ≤
          ω i * ((1 / 2 : ℝ) * ‖a i - x‖ + (1 / 2 : ℝ) * ‖a i - y‖) := fun i _ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hω i).le
      have hsplit : a i - (1 / 2 : ℝ) • (x + y) =
          (1 / 2 : ℝ) • (a i - x) + (1 / 2 : ℝ) • (a i - y) := by module
      rw [hsplit]
      calc ‖(1 / 2 : ℝ) • (a i - x) + (1 / 2 : ℝ) • (a i - y)‖
          ≤ ‖(1 / 2 : ℝ) • (a i - x)‖ + ‖(1 / 2 : ℝ) • (a i - y)‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖a i - x‖ + (1 / 2 : ℝ) * ‖a i - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1 hheron_eq
    have hline : ∀ i : Fin m, ∃ r : ℝ, a i = r • (y - x) +ᵥ x := by
      intro i
      have hi := mul_left_cancel₀ (hω i).ne' (hterm_eq i (Finset.mem_univ i))
      have hadd_eq : ‖(a i - x) + (a i - y)‖ = ‖a i - x‖ + ‖a i - y‖ := by
        have h1 : (a i - x) + (a i - y) = (2 : ℝ) • (a i - (1 / 2 : ℝ) • (x + y)) := by module
        rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), hi]
        ring
      have hsmul := eq_smul_of_norm_add_eq hadd_eq
      have hrearr : (‖a i - x‖ - ‖a i - y‖) • (a i - x) = ‖a i - x‖ • (y - x) := by
        have h1 : ‖a i - y‖ • (a i - x) = ‖a i - x‖ • (a i - x) - ‖a i - x‖ • (y - x) := by
          rw [hsmul, show a i - y = (a i - x) - (y - x) by abel, smul_sub]
        rw [sub_smul, h1]
        abel
      have hax_ne : a i - x ≠ 0 := sub_ne_zero.2 fun h ↦ by
        change u.ofLp.1 i = u.ofLp.2 at h
        exact (disjoint_hub_of_isGeneralPosition hgp i).notMem_of_mem_left (hu.1.1 i) (h ▸ hu.1.2)
      have hnorm_diff : ‖a i - x‖ - ‖a i - y‖ ≠ 0 := by
        intro h0
        have hrearr0 := hrearr
        rw [h0, zero_smul] at hrearr0
        rcases smul_eq_zero.1 hrearr0.symm with hn | hv
        · exact (norm_pos_iff.2 hax_ne).ne' hn
        · exact hhub_ne (sub_eq_zero.1 hv).symm
      refine ⟨‖a i - x‖ / (‖a i - x‖ - ‖a i - y‖), ?_⟩
      have hmul_eq : a i - x = (‖a i - x‖ / (‖a i - x‖ - ‖a i - y‖)) • (y - x) := by
        calc a i - x = (‖a i - x‖ - ‖a i - y‖)⁻¹ • ((‖a i - x‖ - ‖a i - y‖) • (a i - x)) := by
              rw [smul_smul, inv_mul_cancel₀ hnorm_diff, one_smul]
          _ = (‖a i - x‖ - ‖a i - y‖)⁻¹ • (‖a i - x‖ • (y - x)) := by rw [hrearr]
          _ = (‖a i - x‖ / (‖a i - x‖ - ‖a i - y‖)) • (y - x) := by
              rw [smul_smul, div_eq_inv_mul]
      rw [vadd_eq_add, ← hmul_eq]
      abel
    have hcol : Collinear ℝ ({a 0, a 1, a 2} : Set E) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨x, y - x, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact hline 0
      · exact hline 1
      · exact hline 2
    have hne_fin : ∀ (c d : ℕ), c < m → d < m → c ≠ d → Fin.ofNat m c ≠ Fin.ofNat m d :=
      fun c d hc hd hcd h ↦ hcd (by
        have hv := congrArg Fin.val h
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] using hv)
    have h01 : (0 : Fin m) ≠ 1 := hne_fin 0 1 (by omega) (by omega) (by decide)
    have h02 : (0 : Fin m) ≠ 2 := hne_fin 0 2 (by omega) (by omega) (by decide)
    have h12 : (1 : Fin m) ≠ 2 := hne_fin 1 2 (by omega) (by omega) (by decide)
    exact not_collinear_of_isGeneralPosition hgp (fun i ↦ hu.1.1 i) h01 h02 h12 hcol

/-- **Uniqueness for `m = 1` under General Position**: when `m = 1` and `C 0`, `S` are nonempty,
closed, strictly convex, in general position (`IsGeneralPosition C S`), at least one of them is
bounded, `0 ≤ ρ 0`, and `0 < ω 0`, the GHWP admits a unique optimal solution. -/
theorem existsUnique_isGHWPOptimal_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Fin 1 → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hC0 : StrictConvex ℝ (C 0)) (hS_strict : StrictConvex ℝ S)
    (hgp : IsGeneralPosition C S)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin 1, Bornology.IsBounded (C i))
    {ρ ω : Fin 1 → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i) :
    ∃! u : GHWPPoint 1 E, IsGHWPOptimal ρ ω C S u :=
  existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition hneC hneS hclosedC hclosedS
    (fun i ↦ Subsingleton.elim i 0 ▸ hC0) hS_strict
    ((isGeneralPosition_one_iff_isSymmetricGeneralPosition hC0.convex).1 hgp) hbdd hρ hω

end Uniqueness

end Papers.arxiv_2603_00071
