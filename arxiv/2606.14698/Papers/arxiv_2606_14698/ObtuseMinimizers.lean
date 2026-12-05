module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2606_14698.ObtuseReciprocal
import Papers.arxiv_2606_14698.RolleCounting

/-!
# Obtuse Regime Minimizer Structure and Elimination of Three-Value Minimizers

This module formalizes Sections 2.1 and 2.2 of `arXiv:2606.14698v1` (*Resolving the Edge of a
Quantum Pyramid* by Alvan Arulandu) under standard Lean axioms, classifying unit-sphere local and
global minimizers of `obtuseObj ν₀` in the obtuse regime (`ν₀ > 0`) and eliminating three-value
local minimizers without zero coordinates.

## Main declarations

- `Papers.arxiv_2606_14698.IsUpToPermNeg.isLocalMinOn_obtuseObj`,
  `Papers.arxiv_2606_14698.IsUpToPermNeg.coordImage_card_eq`,
  `Papers.arxiv_2606_14698.IsUpToPermNeg.no_zero_coord_iff`: permutation-and-sign invariance
  for sphere local minimizers, zero-coordinate absence, and distinct-coordinate counts.
- `obtuse_zero_coord_minimizer`: Lemma 2.3 classifying global minimizers with a zero coordinate.
- `Papers.arxiv_2606_14698.obtuse_three_values`: Lemma 2.4
  bounding the number of distinct coordinate values of nonzero sphere local extremizers to at most
  three via Rolle's theorem and convexity.
- `obtuse_localMin_no_zero_shape`: Lemma 2.5 showing nonzero local minimizers have one positive
  coordinate and
  at most two distinct negative coordinate values.
- `Papers.arxiv_2606_14698.obtuse_localMin_no_zero_three_shape`,
  `Papers.arxiv_2606_14698.obtuse_localMin_no_zero_atMostTwo_shape`,
  `obtuse_localMin_no_zero_shape_final`: Lemma 2.6 restricting the larger negative value to
  multiplicity one.
- `Papers.arxiv_2606_14698.obtuse_no_three_values`,
  `obtuse_localMin_no_zero_two_value_shape`: Lemma 2.7 eliminating three-value local minimizers
  via second-order
  Lagrangian indefiniteness and `obtuse_reciprocal_ineq`.

## Source correspondence

- `obtuse.tex`:
  - Lemma `\label{lemma:obtuse-zero}` (lines 34–51): `obtuse_zero_coord_minimizer`
  - Lemma `\label{lemma:obtuse-three}` (lines 54–61): `obtuse_three_values`
  - Lemma `\label{lemma:obtuse-shape}` (lines 64–81): `obtuse_localMin_no_zero_shape`
  - Lemma `\label{lemma:obtuse-shape-final}` (lines 84–98):
    `obtuse_localMin_no_zero_three_shape`, `obtuse_localMin_no_zero_atMostTwo_shape`,
    `obtuse_localMin_no_zero_shape_final`
  - Lemma `\label{lemma:obtuse-no-three}` (lines 102–188): `obtuse_no_three_values`,
    `obtuse_localMin_no_zero_two_value_shape`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped InnerProductSpace Topology

/-! ### Part 1: Permutation-Sign Invariance and Lagrangian Quadratic Form Helpers -/

section Helpers

/-- Permutation and global negation preserve having no zero coordinates. -/
theorem IsUpToPermNeg.no_zero_coord_iff {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) : (∀ j : Fin m, x.ofLp j ≠ 0) ↔ (∀ j : Fin m, v.ofLp j ≠ 0) := by
  obtain ⟨σ, s, hs, hxv⟩ := isUpToPermNeg_iff.mp h
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun hx j hv ↦ ?_, fun hv j hx ↦ ?_⟩
  · have hj := hx (σ.symm j)
    rw [hxv (σ.symm j), Equiv.apply_symm_apply, hv, mul_zero] at hj
    exact hj rfl
  · rw [hxv j, mul_eq_zero] at hx
    exact hx.elim hs0 (fun hv' ↦ hv (σ j) hv')

/-- Permutation and global negation preserve the number of distinct coordinate values. -/
theorem IsUpToPermNeg.coordImage_card_eq {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) :
    (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card =
      (Finset.univ.image fun j : Fin m ↦ v.ofLp j).card := by
  classical
  obtain ⟨σ, s, hs, hxv⟩ := isUpToPermNeg_iff.mp h
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have himg : (Finset.univ.image fun j : Fin m ↦ x.ofLp j) =
      (Finset.univ.image fun j : Fin m ↦ v.ofLp j).image (s * ·) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨j, rfl⟩; exact ⟨v.ofLp (σ j), ⟨σ j, rfl⟩, (hxv j).symm⟩,
      by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨σ.symm j, by rw [hxv, Equiv.apply_symm_apply]⟩⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hs0)]

/-- Permutation and global negation preserve unit-sphere local minimizers of `obtuseObj ν₀`. -/
theorem IsUpToPermNeg.isLocalMinOn_obtuseObj {m : ℕ} {ν₀ : ℝ}
    {x x' : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermNeg x x') (hx : ‖x‖ = 1)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x' := by
  obtain ⟨σ, s, hs, hxv⟩ := isUpToPermNeg_iff.mp h
  let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ WithLp.toLp 2 fun j ↦ s * w.ofLp (σ j)
  have hT_perm : ∀ w, IsUpToPermNeg (T w) w := fun w ↦
    isUpToPermNeg_iff.mpr ⟨σ, s, hs, fun _ ↦ rfl⟩
  have hTx' : T x' = x := by ext j; exact (hxv j).symm
  have hT_iso : Isometry T := by
    refine isometry_iff_dist_eq.2 fun u v ↦ ?_
    simp only [dist_eq_norm, EuclideanSpace.norm_eq]
    congr 1
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hsum : (∑ j : Fin m, ‖(T u - T v).ofLp j‖ ^ 2) =
        ∑ j : Fin m, ‖(u - v).ofLp (σ j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [T, PiLp.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul, habs, one_mul]
    exact hsum.trans (Equiv.sum_comp σ fun j ↦ ‖(u - v).ofLp j‖ ^ 2)
  have hcomp : IsLocalMinOn (obtuseObj ν₀ ∘ T) {w | ‖w‖ = 1} x' :=
    (hTx' ▸ hmin).comp_continuousOn (fun w hw ↦ (hT_perm w).norm_eq.trans hw)
      hT_iso.continuous.continuousOn (h.symm.norm_eq.trans hx)
  have hfun : obtuseObj ν₀ ∘ T = obtuseObj ν₀ := by ext w; exact (hT_perm w).obtuseObj_eq ν₀
  rwa [hfun] at hcomp

private lemma sum_sq_of_norm_eq_one_obtuse {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    ∑ j : Fin m, (x.ofLp j) ^ 2 = 1 := by
  rw [← one_pow 2, ← hx, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma obtuseLagrangeHess_quad_eq (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, ∑ j : Fin m, obtuseLagrangeHess ν₀ x l i j * y.ofLp i * y.ofLp j) =
      (∑ j : Fin m, -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (y.ofLp j) ^ 2) +
        2 * ν₀ * (realCoordSum y) ^ 2 := by
  simp only [obtuseLagrangeHess_apply, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin m, ∑ j : Fin m,
      -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (if i = j then 1 else 0) *
        y.ofLp i * y.ofLp j) =
      ∑ j : Fin m, -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (y.ofLp j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp; ring
  have hoff : (∑ i : Fin m, ∑ j : Fin m, 2 * ν₀ * y.ofLp i * y.ofLp j) =
      2 * ν₀ * (realCoordSum y) ^ 2 := by
    simp only [realCoordSum_eq, sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, hoff]

private def pairTestVec {m : ℕ} (i k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if j = i then (1 : ℝ) else if j = k then -1 else 0

private lemma sum_pairTestVec_support {m : ℕ} {i k : Fin m} (hik : i ≠ k)
    (F : Fin m → ℝ → ℝ) (h0 : ∀ j, F j 0 = 0) :
    (∑ j : Fin m, F j ((pairTestVec i k).ofLp j)) = F i 1 + F k (-1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      have hji : j ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      simp [pairTestVec, hji, hjk, h0]), add_zero]
  simp [pairTestVec, hik.symm]

private lemma pairTestVec_inner_eq_zero {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {i k : Fin m}
    (hik : i ≠ k) (heq : x.ofLp i = x.ofLp k) : ⟪x, pairTestVec i k⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, sum_pairTestVec_support hik (fun j t ↦ ⟪x.ofLp j, t⟫_ℝ)
    (fun _ ↦ by simp)]
  simp [heq]

private lemma pairTestVec_realCoordSum {m : ℕ} {i k : Fin m} (hik : i ≠ k) :
    realCoordSum (pairTestVec i k) = 0 := by
  rw [realCoordSum_eq, sum_pairTestVec_support hik (fun _ t ↦ t) (fun _ ↦ rfl)]
  ring

private lemma pairTestVec_hessian_eq {m : ℕ} {ν₀ l cval : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {i k : Fin m} (hik : i ≠ k)
    (heq : x.ofLp i = x.ofLp k) (hlog : Real.log ((x.ofLp i) ^ 2) + 1 + l = cval) :
    (∑ a : Fin m, ∑ b : Fin m,
      obtuseLagrangeHess ν₀ x l a b * (pairTestVec i k).ofLp a * (pairTestVec i k).ofLp b) =
      -4 * (cval + 2) := by
  rw [obtuseLagrangeHess_quad_eq, pairTestVec_realCoordSum hik, zero_pow two_ne_zero,
    mul_zero, add_zero, sum_pairTestVec_support hik
      (fun j t ↦ -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * t ^ 2) (fun _ ↦ by simp)]
  rw [← heq]
  linarith

end Helpers

/-! ### Part 2: Global Minimizers With a Zero Coordinate -/

section ZeroCoord

private lemma isUpToPermNeg_pairDiff_of_single_pos_neg {m : ℕ} (hm : 2 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {iPos iNeg : Fin m} (hne : iPos ≠ iNeg)
    (hpos : x.ofLp iPos = (Real.sqrt 2)⁻¹) (hneg : x.ofLp iNeg = -(Real.sqrt 2)⁻¹)
    (hzero : ∀ j : Fin m, j ≠ iPos → j ≠ iNeg → x.ofLp j = 0) :
    IsUpToPermNeg x (pairDiffVec m hm) := by
  rw [isUpToPermNeg_iff]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  let σ : Equiv.Perm (Fin m) := Equiv.swap iPos i0
  let ρ : Equiv.Perm (Fin m) := σ.trans (Equiv.swap (σ iNeg) i1)
  have hσ_pos : σ iPos = i0 := Equiv.swap_apply_left iPos i0
  have hσ_neg_ne : σ iNeg ≠ i0 := fun h ↦ hne (σ.injective (h.trans hσ_pos.symm)).symm
  have hρ_pos : ρ iPos = i0 := by
    change Equiv.swap (σ iNeg) i1 (σ iPos) = i0
    rw [hσ_pos]; exact Equiv.swap_apply_of_ne_of_ne hσ_neg_ne.symm h01
  have hρ_neg : ρ iNeg = i1 := Equiv.swap_apply_left (σ iNeg) i1
  refine ⟨ρ, 1, Or.inl rfl, fun j ↦ ?_⟩
  rw [one_mul, pairDiffVec_apply]
  have hj0 : (ρ j).1 = 0 ↔ j = iPos :=
    ⟨fun h ↦ ρ.injective (Fin.ext (by simpa [hρ_pos, i0] using h)), fun h ↦ by rw [h, hρ_pos]⟩
  have hj1 : (ρ j).1 = 1 ↔ j = iNeg :=
    ⟨fun h ↦ ρ.injective (Fin.ext (by simpa [hρ_neg, i1] using h)), fun h ↦ by rw [h, hρ_neg]⟩
  by_cases hp : j = iPos
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hj0.2 hp) h), hp, hpos]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mt hj0.1 hp))]
    by_cases hn : j = iNeg
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hj1.2 hn) h), hn, hneg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mt hj1.1 hn)), hzero j hp hn]

/-- Lemma 2.3 (`\label{lemma:obtuse-zero}`, `obtuse.tex:34-51`): for `m ≥ 3` and `ν₀ ≠ 0`, any
global minimizer `x` of `obtuseObj ν₀` on the unit sphere having at least one zero coordinate has
the form `(2^{-1/2}, -2^{-1/2}, 0, ..., 0)` up to permutation and negation, and achieves
`obtuseObj ν₀ x = Real.log 2`. -/
theorem obtuse_zero_coord_minimizer {m : ℕ} (hm : 3 ≤ m) {ν₀ : ℝ} (hν : ν₀ ≠ 0)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hzero : ∃ k : Fin m, x.ofLp k = 0)
    (hmin : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → obtuseObj ν₀ x ≤ obtuseObj ν₀ w) :
    IsUpToPermNeg x (pairDiffVec m (by omega)) ∧ obtuseObj ν₀ x = Real.log 2 := by
  classical
  have hex_local : IsLocalExtrOn (obtuseObj ν₀) {w | ‖w‖ = 1} x :=
    Or.inl (eventually_nhdsWithin_of_forall fun w hw ↦ hmin w hw)
  obtain ⟨l, hl⟩ := obtuse_localExtr_firstOrder ν₀ hx hex_local
  obtain ⟨k, hxk⟩ := hzero
  have hsum_x : realCoordSum x = 0 := by
    have hk := hl k
    rw [obtuseLagrangeGrad_apply, hxk] at hk
    have hmul : 2 * ν₀ * realCoordSum x = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero two_ne_zero hν)
  have hgrad_nz : ∀ j : Fin m, x.ofLp j ≠ 0 → Real.log ((x.ofLp j) ^ 2) = -(1 + l) := by
    intro j hxj
    have hj := hl j
    rw [obtuseLagrangeGrad_apply, hsum_x, mul_zero, add_zero] at hj
    have hfac : Real.log ((x.ofLp j) ^ 2) + 1 + l = 0 :=
      (mul_eq_zero.1 hj).resolve_left (mul_ne_zero (by norm_num) hxj)
    linarith
  let s : ℝ := Real.sqrt (Real.exp (-(1 + l)))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (Real.exp_pos _)
  have hsq_eq : ∀ j : Fin m, x.ofLp j ≠ 0 → (x.ofLp j) ^ 2 = s ^ 2 := fun j hxj ↦ by
    rw [Real.sq_sqrt (Real.exp_pos _).le, ← hgrad_nz j hxj, Real.exp_log (sq_pos_of_ne_zero hxj)]
  let P : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < x.ofLp j
  let N : Finset (Fin m) := Finset.univ.filter fun j ↦ x.ofLp j < 0
  have hP_val : ∀ j ∈ P, x.ofLp j = s := fun j hj ↦ by
    nlinarith [hsq_eq j (Finset.mem_filter.1 hj).2.ne', (Finset.mem_filter.1 hj).2]
  have hN_val : ∀ j ∈ N, x.ofLp j = -s := fun j hj ↦ by
    nlinarith [hsq_eq j (Finset.mem_filter.1 hj).2.ne, (Finset.mem_filter.1 hj).2]
  have hdisj : Disjoint P N := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.not_gt h2
  have hPN : P ∪ N = Finset.univ.filter fun j : Fin m ↦ x.ofLp j ≠ 0 := by
    ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  have hPN_card : P.card = N.card := by
    have hsum := hsum_x
    rw [realCoordSum_eq, ← Finset.sum_filter_ne_zero (f := fun j ↦ x.ofLp j), ← hPN,
      Finset.sum_union hdisj] at hsum
    have hP_sum : ∑ j ∈ P, x.ofLp j = (P.card : ℝ) * s := by
      rw [Finset.sum_congr rfl hP_val, Finset.sum_const, nsmul_eq_mul]
    have hN_sum : ∑ j ∈ N, x.ofLp j = -((N.card : ℝ) * s) := by
      rw [Finset.sum_congr rfl hN_val, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hP_sum, hN_sum] at hsum
    have hcast : (P.card : ℝ) = (N.card : ℝ) := by
      have hmul : ((P.card : ℝ) - (N.card : ℝ)) * s = 0 := by linarith
      linarith [(mul_eq_zero.1 hmul).resolve_right hs_pos.ne']
    exact_mod_cast hcast
  have hnorm_sq : 2 * (P.card : ℝ) * s ^ 2 = 1 := by
    have h1 := sum_sq_of_norm_eq_one_obtuse hx
    have hPN_sq : P ∪ N = Finset.univ.filter fun j : Fin m ↦ (x.ofLp j) ^ 2 ≠ 0 := by
      ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, sq_eq_zero_iff]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hP_sq : ∑ j ∈ P, (x.ofLp j) ^ 2 = (P.card : ℝ) * s ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hP_val j hj], Finset.sum_const, nsmul_eq_mul]
    have hN_sq : ∑ j ∈ N, (x.ofLp j) ^ 2 = (N.card : ℝ) * s ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hN_val j hj, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_filter_ne_zero (f := fun j ↦ (x.ofLp j) ^ 2), ← hPN_sq,
      Finset.sum_union hdisj, hP_sq, hN_sq, ← hPN_card] at h1
    linarith
  have hr_pos : 1 ≤ P.card := by
    by_contra h0; have hP0 : P.card = 0 := by omega
    rw [hP0] at hnorm_sq; norm_num at hnorm_sq
  have h2r_pos : 0 < 2 * (P.card : ℝ) := by positivity
  have hs2_eq : s ^ 2 = (2 * (P.card : ℝ))⁻¹ := by
    field_simp [h2r_pos.ne'] at hnorm_sq ⊢; linarith
  have hobj_x : obtuseObj ν₀ x = Real.log (2 * (P.card : ℝ)) := by
    rw [obtuseObj_eq, hsum_x, zero_pow two_ne_zero, mul_zero, add_zero, realCoordEntropy_eq]
    have hP_ent : ∑ j ∈ P, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2) =
        (P.card : ℝ) * (s ^ 2 * Real.log (s ^ 2)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hP_val j hj], Finset.sum_const, nsmul_eq_mul]
    have hN_ent : ∑ j ∈ N, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2) =
        (N.card : ℝ) * (s ^ 2 * Real.log (s ^ 2)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hN_val j hj, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    have hPN_ent : (∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)) =
        (∑ j ∈ P, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)) +
          (∑ j ∈ N, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)) := by
      rw [← Finset.sum_union hdisj, hPN, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : x.ofLp j = 0 <;> simp [hj]
    rw [hPN_ent, hP_ent, hN_ent, ← hPN_card,
      show -((P.card : ℝ) * (s ^ 2 * Real.log (s ^ 2)) +
        (P.card : ℝ) * (s ^ 2 * Real.log (s ^ 2))) =
        -(2 * (P.card : ℝ) * s ^ 2) * Real.log (s ^ 2) by ring,
      hnorm_sq, neg_one_mul, hs2_eq, Real.log_inv, neg_neg]
  have hobj_pair : obtuseObj ν₀ (pairDiffVec m (by omega)) = Real.log 2 := by
    rw [obtuseObj_eq, realCoordEntropy_pairDiffVec, realCoordSum_pairDiffVec,
      zero_pow two_ne_zero, mul_zero, add_zero]
  have hr_eq_one : P.card = 1 := by
    have hle := hmin (pairDiffVec m (by omega)) (norm_pairDiffVec m (by omega))
    rw [hobj_x, hobj_pair] at hle
    have h2r_le : 2 * (P.card : ℝ) ≤ 2 := (Real.log_le_log_iff h2r_pos zero_lt_two).1 hle
    have hcard_le : P.card ≤ 1 := by exact_mod_cast (by linarith : (P.card : ℝ) ≤ 1)
    omega
  have hN1 : N.card = 1 := by omega
  obtain ⟨iPos, hiPos⟩ := Finset.card_eq_one.1 hr_eq_one
  obtain ⟨iNeg, hiNeg⟩ := Finset.card_eq_one.1 hN1
  have hiPosP : iPos ∈ P := hiPos ▸ Finset.mem_singleton_self iPos
  have hiNegN : iNeg ∈ N := hiNeg ▸ Finset.mem_singleton_self iNeg
  have hne : iPos ≠ iNeg := fun h ↦ by
    have h1 := (Finset.mem_filter.1 hiPosP).2
    have h2 := (Finset.mem_filter.1 (h ▸ hiNegN)).2
    linarith
  have hs_eq_sqrt : s = (Real.sqrt 2)⁻¹ := by
    rw [hr_eq_one] at hs2_eq
    have hsq : s ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]; simpa using hs2_eq
    nlinarith [inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)]
  have hzero_rest : ∀ j : Fin m, j ≠ iPos → j ≠ iNeg → x.ofLp j = 0 := fun j hj1 hj2 ↦ by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hn | hp
    · exact hj2 (Finset.mem_singleton.1 (hiNeg ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hn⟩))
    · exact hj1 (Finset.mem_singleton.1 (hiPos ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hp⟩))
  refine ⟨isUpToPermNeg_pairDiff_of_single_pos_neg (by omega) hne
    ((hP_val iPos hiPosP).trans hs_eq_sqrt)
    ((hN_val iNeg hiNegN).trans (by rw [hs_eq_sqrt])) hzero_rest, ?_⟩
  rw [hobj_x, hr_eq_one]; norm_num

end ZeroCoord

/-! ### Part 3: At Most Three Distinct Values -/

section ThreeValues

private def obtuseLogRootFn (l b t : ℝ) : ℝ := t * Real.log (t ^ 2) + (1 + l) * t + b

private lemma hasDerivAt_obtuseLogRootFn (l b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (obtuseLogRootFn l b) (Real.log (t ^ 2) + l + 3) t := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    convert (hasDerivAt_id' t).fun_pow 2 using 1; ring
  have hlog : HasDerivAt (fun u : ℝ ↦ u * Real.log (u ^ 2)) (Real.log (t ^ 2) + 2) t := by
    convert (hasDerivAt_id' t).fun_mul (hsq.log (pow_ne_zero 2 ht)) using 1
    field_simp [ht]
  have hlin : HasDerivAt (fun u : ℝ ↦ (1 + l) * u + b) (1 + l) t := by
    simpa using ((hasDerivAt_id' t).const_mul (1 + l)).add_const b
  have hsum := hlog.fun_add hlin
  have hfun : (fun u : ℝ ↦ u * Real.log (u ^ 2) + ((1 + l) * u + b)) = obtuseLogRootFn l b := by
    ext u; dsimp [obtuseLogRootFn]; ring
  rw [hfun] at hsum
  convert hsum using 1
  ring

private lemma continuousOn_obtuseLogRootFn_Ici (l b : ℝ) :
    ContinuousOn (obtuseLogRootFn l b) (Ici 0) := by
  have heq : EqOn (obtuseLogRootFn l b)
      (fun t : ℝ ↦ 2 * (t * Real.log t) + (1 + l) * t + b) (Ici 0) := fun t ht ↦ by
    dsimp [obtuseLogRootFn]
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht_pos
    · simp
    · rw [Real.log_pow]; push_cast; ring
  exact (((continuous_const.mul Real.continuous_mul_log).add
    (continuous_const.mul continuous_id)).add continuous_const).continuousOn.congr heq

private lemma obtuseLogRootFn_neg_arg (l b t : ℝ) :
    obtuseLogRootFn l b (-t) = -obtuseLogRootFn l (-b) t := by
  simp only [obtuseLogRootFn, neg_sq]; ring

private lemma atMostTwo_pos_roots_obtuseLogRootFn (l b : ℝ) :
    ∀ r₀ r₁ r₂ : ℝ, 0 < r₀ → r₀ < r₁ → r₁ < r₂ →
      obtuseLogRootFn l b r₀ = 0 → obtuseLogRootFn l b r₁ = 0 →
      obtuseLogRootFn l b r₂ = 0 → False := by
  intro r₀ r₁ r₂ hr₀ h01 h12 hz₀ hz₁ hz₂
  have hcont : ContinuousOn (obtuseLogRootFn l b) (Icc r₀ r₂) :=
    (continuousOn_obtuseLogRootFn_Ici l b).mono fun _ ht ↦ (hr₀.trans_le ht.1).le
  have hderiv : ∀ x ∈ Ioo r₀ r₂, ∀ y ∈ Ioo r₀ r₂,
      deriv (obtuseLogRootFn l b) x = 0 → deriv (obtuseLogRootFn l b) y = 0 → x = y := by
    intro x hx y hy hdx hdy
    have hx_pos : 0 < x := hr₀.trans hx.1
    have hy_pos : 0 < y := hr₀.trans hy.1
    rw [(hasDerivAt_obtuseLogRootFn l b hx_pos.ne').deriv] at hdx
    rw [(hasDerivAt_obtuseLogRootFn l b hy_pos.ne').deriv] at hdy
    have hsq_eq : x ^ 2 = y ^ 2 :=
      (Real.log_injOn_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hy_pos)) (by linarith)
    nlinarith
  exact atMostTwo_roots_of_atMostOne_deriv_root hcont hderiv h01 h12 le_rfl le_rfl hz₀ hz₁ hz₂

private lemma atMostOne_pos_root_obtuseLogRootFn {l b : ℝ} (hb : b ≤ 0) :
    ∀ s t : ℝ, 0 < s → 0 < t →
      obtuseLogRootFn l b s = 0 → obtuseLogRootFn l b t = 0 → s = t := by
  intro s t hs ht hfs hft
  by_contra hne
  wlog hst : s < t generalizing s t
  · exact this t s ht hs hft hfs (Ne.symm hne) ((ne_iff_lt_or_gt.1 hne).resolve_left hst)
  have hcont_st : ContinuousOn (obtuseLogRootFn l b) (Icc s t) :=
    (continuousOn_obtuseLogRootFn_Ici l b).mono fun _ h ↦ hs.le.trans h.1
  obtain ⟨c, hc_oo, hc_deriv⟩ := exists_deriv_eq_zero hst hcont_st (hfs.trans hft.symm)
  have hc_pos : 0 < c := hs.trans hc_oo.1
  rw [(hasDerivAt_obtuseLogRootFn l b hc_pos.ne').deriv] at hc_deriv
  have hanti : StrictAntiOn (obtuseLogRootFn l b) (Icc 0 s) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s)
      ((continuousOn_obtuseLogRootFn_Ici l b).mono fun _ h ↦ h.1) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := hu.1
    have huc : u < c := hu.2.trans hc_oo.1
    have hlog : Real.log (u ^ 2) < Real.log (c ^ 2) :=
      Real.log_lt_log (sq_pos_of_pos hu_pos) (by nlinarith)
    rw [(hasDerivAt_obtuseLogRootFn l b hu_pos.ne').deriv]
    linarith
  have hlt : obtuseLogRootFn l b s < obtuseLogRootFn l b 0 :=
    hanti ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
  have h0 : obtuseLogRootFn l b 0 = b := by simp [obtuseLogRootFn]
  linarith

private lemma finset_card_le_two_of_no_three_lt (S : Finset ℝ)
    (hno : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c) : S.card ≤ 2 := by
  by_contra! hgt
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  let a := S.min' hne
  let c := S.max' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hc : c ∈ S := Finset.max'_mem S hne
  have hac : a < c := by
    rcases eq_or_lt_of_le (Finset.min'_le S c hc) with heq | hlt
    · exfalso
      have hle1 : S.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
        linarith [Finset.min'_le S x hx, Finset.le_max' S x hx,
          Finset.min'_le S y hy, Finset.le_max' S y hy]
      omega
    · exact hlt
  have hrem_ne : ((S.erase a).erase c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hcard_er : ((S.erase a).erase c).card = 0 := by rw [hem, Finset.card_empty]
    have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
    have h2 : ((S.erase a).erase c).card = (S.erase a).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hac.ne', hc⟩)
    omega
  obtain ⟨b, hb⟩ := hrem_ne
  have hbc : b ≠ c := (Finset.mem_erase.1 hb).1
  have hb_er : b ∈ S.erase a := (Finset.mem_erase.1 hb).2
  have hba : b ≠ a := (Finset.mem_erase.1 hb_er).1
  have hbS : b ∈ S := (Finset.mem_erase.1 hb_er).2
  exact hno ⟨a, ha, b, hbS, c, hc, lt_of_le_of_ne (Finset.min'_le S b hbS) hba.symm,
    lt_of_le_of_ne (Finset.le_max' S b hbS) hbc⟩

/-- Lemma 2.4 (`\label{lemma:obtuse-three}`, `obtuse.tex:54-61`): for `ν₀ ≥ 0`, any sphere local
extremizer `x` of `obtuseObj ν₀` with no zero coordinate has at most three distinct coordinate
values; moreover, if `0 ≤ realCoordSum x` there is at most one distinct positive coordinate value,
and if `realCoordSum x ≤ 0` there is at most one distinct negative coordinate value. -/
theorem obtuse_three_values {m : ℕ} {ν₀ : ℝ} (hν : 0 ≤ ν₀) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hextr : IsLocalExtrOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card ≤ 3 ∧
      (0 ≤ realCoordSum x →
        ∀ i j : Fin m, 0 < x.ofLp i → 0 < x.ofLp j → x.ofLp i = x.ofLp j) ∧
      (realCoordSum x ≤ 0 →
        ∀ i j : Fin m, x.ofLp i < 0 → x.ofLp j < 0 → x.ofLp i = x.ofLp j) := by
  classical
  obtain ⟨l, hl⟩ := obtuse_localExtr_firstOrder ν₀ hx hextr
  let b : ℝ := -ν₀ * realCoordSum x
  have hroot : ∀ j : Fin m, obtuseLogRootFn l b (x.ofLp j) = 0 := fun j ↦ by
    have hj := hl j; rw [obtuseLagrangeGrad_apply] at hj; dsimp [obtuseLogRootFn, b]; linarith
  let img := Finset.univ.image fun j : Fin m ↦ x.ofLp j
  let Spos := img.filter (0 < ·)
  let Sneg := img.filter (· < 0)
  have himg_eq : img = Spos ∪ Sneg := by
    ext t; simp only [img, Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨j, rfl⟩; rcases lt_or_gt_of_ne (hx_ne j) with hn | hp
              · exact Or.inr ⟨⟨j, rfl⟩, hn⟩
              · exact Or.inl ⟨⟨j, rfl⟩, hp⟩,
      by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hroot_img : ∀ t ∈ img, obtuseLogRootFn l b t = 0 := fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht; exact hroot j
  have hpos_le2 : Spos.card ≤ 2 := by
    refine finset_card_le_two_of_no_three_lt Spos ?_
    rintro ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, h01, h12⟩
    exact atMostTwo_pos_roots_obtuseLogRootFn l b r₀ r₁ r₂ (Finset.mem_filter.1 hr₀).2 h01 h12
      (hroot_img r₀ (Finset.mem_filter.1 hr₀).1) (hroot_img r₁ (Finset.mem_filter.1 hr₁).1)
      (hroot_img r₂ (Finset.mem_filter.1 hr₂).1)
  have hneg_le2 : Sneg.card ≤ 2 := by
    refine finset_card_le_two_of_no_three_lt Sneg ?_
    rintro ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, h01, h12⟩
    have hneg_rt : ∀ {u}, u ∈ Sneg → obtuseLogRootFn l (-b) (-u) = 0 := fun {u} hu ↦ by
      have := hroot_img u (Finset.mem_filter.1 hu).1
      rw [← neg_neg u, obtuseLogRootFn_neg_arg] at this; linarith
    exact atMostTwo_pos_roots_obtuseLogRootFn l (-b) (-r₂) (-r₁) (-r₀)
      (neg_pos.2 (Finset.mem_filter.1 hr₂).2) (by linarith) (by linarith)
      (hneg_rt hr₂) (hneg_rt hr₁) (hneg_rt hr₀)
  have hpos_uniq_b : b ≤ 0 →
      ∀ i j : Fin m, 0 < x.ofLp i → 0 < x.ofLp j → x.ofLp i = x.ofLp j :=
    fun hb i j hi hj ↦ atMostOne_pos_root_obtuseLogRootFn hb _ _ hi hj (hroot i) (hroot j)
  have hneg_uniq_b : 0 ≤ b →
      ∀ i j : Fin m, x.ofLp i < 0 → x.ofLp j < 0 → x.ofLp i = x.ofLp j := by
    intro hb i j hi hj
    have neg_rt : ∀ k : Fin m, obtuseLogRootFn l (-b) (-x.ofLp k) = 0 := fun k ↦ by
      have := hroot k; rw [← neg_neg (x.ofLp k), obtuseLogRootFn_neg_arg] at this; linarith
    have heq := atMostOne_pos_root_obtuseLogRootFn (show -b ≤ 0 by linarith)
      (-x.ofLp i) (-x.ofLp j) (neg_pos.2 hi) (neg_pos.2 hj) (neg_rt i) (neg_rt j)
    linarith
  have hcard_le3 : img.card ≤ 3 := by
    have hunion : img.card ≤ Spos.card + Sneg.card := himg_eq ▸ Finset.card_union_le Spos Sneg
    rcases le_total b 0 with hb | hb
    · have hpos1 : Spos.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv ↦ by
        obtain ⟨⟨i, _, rfl⟩, hui⟩ := (Finset.mem_filter.1 hu).imp_left Finset.mem_image.1
        obtain ⟨⟨j, _, rfl⟩, hvj⟩ := (Finset.mem_filter.1 hv).imp_left Finset.mem_image.1
        exact hpos_uniq_b hb i j hui hvj
      omega
    · have hneg1 : Sneg.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv ↦ by
        obtain ⟨⟨i, _, rfl⟩, hui⟩ := (Finset.mem_filter.1 hu).imp_left Finset.mem_image.1
        obtain ⟨⟨j, _, rfl⟩, hvj⟩ := (Finset.mem_filter.1 hv).imp_left Finset.mem_image.1
        exact hneg_uniq_b hb i j hui hvj
      omega
  exact ⟨hcard_le3, fun hS ↦ hpos_uniq_b (by dsimp [b]; nlinarith),
    fun hS ↦ hneg_uniq_b (by dsimp [b]; nlinarith)⟩

end ThreeValues

/-! ### Part 4: Minimizer Shape Reductions (`lemma:obtuse-shape` and `lemma:obtuse-shape-final`) -/

section Shape

private lemma exists_pos_coord_of_localMin {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    ∃ i : Fin m, 0 < x.ofLp i := by
  by_contra! hall
  have hall_neg : ∀ j : Fin m, x.ofLp j < 0 := fun j ↦ lt_of_le_of_ne (hall j) (hx_ne j)
  have hsum_neg : realCoordSum x ≤ 0 := by
    rw [realCoordSum_eq]
    exact (Finset.sum_neg (fun j _ ↦ hall_neg j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).le
  have huniq := (obtuse_three_values hν.le hx hx_ne (Or.inl hmin)).2.2 hsum_neg
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  let t : ℝ := x.ofLp i0
  have hall_eq : ∀ j : Fin m, x.ofLp j = t := fun j ↦ huniq j i0 (hall_neg j) (hall_neg i0)
  have hsum_eq : realCoordSum x = (m : ℝ) * t := by
    rw [realCoordSum_eq, Finset.sum_congr rfl fun j _ ↦ hall_eq j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨l, hl, hhess⟩ := obtuse_localMin_lagrange ν₀ hx hx_ne hmin
  have hcval : Real.log (t ^ 2) + 1 + l = ν₀ * (m : ℝ) := by
    have h0 := hl i0; rw [obtuseLagrangeGrad_apply, hsum_eq] at h0
    have hfac : -2 * t * (Real.log (t ^ 2) + 1 + l - ν₀ * (m : ℝ)) = 0 := by
      dsimp [t] at h0 ⊢; linarith
    have := (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero (by norm_num) (hall_neg i0).ne)
    linarith
  have hhess0 := hhess (pairTestVec i0 i1) (pairTestVec_inner_eq_zero h01 (hall_eq i1).symm)
  rw [pairTestVec_hessian_eq h01 (hall_eq i1).symm hcval] at hhess0
  have hpos : 0 < ν₀ * (m : ℝ) + 2 := by positivity
  linarith

private lemma monotone_filter_lt_iff {m : ℕ} {v : Fin m → ℝ} (hm : Monotone v) (c : ℝ)
    (i : Fin m) :
    i.1 < (Finset.univ.filter fun j : Fin m ↦ v j < c).card ↔ v i < c := by
  classical
  let A := Finset.univ.filter fun j : Fin m ↦ v j < c
  constructor
  · intro hi; by_contra! hge
    have hsub : A ⊆ Finset.Iio i := fun j hj ↦ by
      rw [Finset.mem_Iio, Fin.lt_def]; by_contra! hle
      linarith [(Finset.mem_filter.1 hj).2, hm hle]
    have hle_card : A.card ≤ i.1 := by simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    exact absurd hi (not_lt.mpr hle_card)
  · intro hi
    have hsub : Finset.Iic i ⊆ A := fun j hj ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ j, (hm (Finset.mem_Iic.1 hj)).trans_lt hi⟩
    have hle_card : i.1 + 1 ≤ A.card := by simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    exact Nat.lt_of_succ_le hle_card

/-- Lemma 2.5 (`\label{lemma:obtuse-shape}`, `obtuse.tex:64-81`): for `m ≥ 2` and `ν₀ > 0`, any
local minimizer `x` of `obtuseObj ν₀` on the unit sphere with no zero coordinate agrees up to
permutation and sign with a vector `x'` having `0 ≤ realCoordSum x'`, `m - 1` negative
coordinates taking at most two values `-s₀, -s₁` (`0 < s₀ ≤ s₁`), and one positive coordinate
`s₂ > 0`. -/
theorem obtuse_localMin_no_zero_shape {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    ∃ (x' : EuclideanSpace ℝ (Fin m)) (k₀ : ℕ) (s₀ s₁ s₂ : ℝ),
      IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧
      1 ≤ k₀ ∧ k₀ ≤ m - 1 ∧ 0 < s₀ ∧ s₀ ≤ s₁ ∧ 0 < s₂ ∧
      (s₀ = s₁ → k₀ = m - 1) ∧ (s₀ < s₁ → k₀ < m - 1) ∧
      ∀ j : Fin m, x'.ofLp j =
        if j.1 < k₀ then -s₀ else if j.1 < m - 1 then -s₁ else s₂ := by
  classical
  have hpos_x : ∃ i : Fin m, 0 < x.ofLp i := exists_pos_coord_of_localMin hm hν hx hx_ne hmin
  have hneg_x : ∃ i : Fin m, x.ofLp i < 0 := by
    have hperm_neg : IsUpToPermNeg x (-x) :=
      isUpToPermNeg_iff.mpr ⟨Equiv.refl _, -1, Or.inr rfl, fun j ↦ by simp⟩
    obtain ⟨i, hi⟩ := exists_pos_coord_of_localMin hm hν (by simpa using hx)
      (fun j ↦ by simp [hx_ne j]) (hperm_neg.isLocalMinOn_obtuseObj hx hmin)
    exact ⟨i, by simp only [PiLp.neg_apply, neg_pos] at hi; exact hi⟩
  let sgn : ℝ := if 0 ≤ realCoordSum x then 1 else -1
  let x₀ : EuclideanSpace ℝ (Fin m) := sgn • x
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hperm₀ : IsUpToPermNeg x x₀ := by
    rw [isUpToPermNeg_iff]
    have hs2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
    refine ⟨Equiv.refl _, sgn, hsgn, fun j ↦ ?_⟩
    simp only [x₀, Equiv.refl_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -x.ofLp j * hs2
  have hx₀_norm : ‖x₀‖ = 1 := hperm₀.symm.norm_eq.trans hx
  have hx₀_ne : ∀ j : Fin m, x₀.ofLp j ≠ 0 := (hperm₀.no_zero_coord_iff).1 hx_ne
  have hmin₀ : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x₀ :=
    hperm₀.isLocalMinOn_obtuseObj hx hmin
  have hx₀_sum : 0 ≤ realCoordSum x₀ := by
    dsimp [x₀, sgn]; rw [realCoordSum_smul]; split_ifs <;> linarith
  have hpos₀ : ∃ i : Fin m, 0 < x₀.ofLp i := by
    dsimp [x₀, sgn]; split_ifs
    · obtain ⟨i, hi⟩ := hpos_x; exact ⟨i, by simpa⟩
    · obtain ⟨i, hi⟩ := hneg_x; exact ⟨i, by simpa⟩
  have hneg₀ : ∃ i : Fin m, x₀.ofLp i < 0 := by
    dsimp [x₀, sgn]; split_ifs
    · obtain ⟨i, hi⟩ := hneg_x; exact ⟨i, by simpa⟩
    · obtain ⟨i, hi⟩ := hpos_x; exact ⟨i, by simpa⟩
  obtain ⟨iPos, hiPos⟩ := hpos₀
  obtain ⟨l, hl, hhess⟩ := obtuse_localMin_lagrange ν₀ hx₀_norm hx₀_ne hmin₀
  have hthree := obtuse_three_values hν.le hx₀_norm hx₀_ne (Or.inl hmin₀)
  have hiPos_uniq : ∀ j : Fin m, 0 < x₀.ofLp j → j = iPos := fun j hj ↦ by
    by_contra hji
    have heq := hthree.2.1 hx₀_sum j iPos hj hiPos
    have hcval : Real.log ((x₀.ofLp j) ^ 2) + 1 + l = ν₀ * realCoordSum x₀ / x₀.ofLp j := by
      have hgrad := hl j; rw [obtuseLagrangeGrad_apply] at hgrad
      field_simp [hj.ne']; linarith
    have hhess_jk := hhess (pairTestVec j iPos) (pairTestVec_inner_eq_zero hji heq)
    rw [pairTestVec_hessian_eq hji heq hcval] at hhess_jk
    have hnonneg : 0 ≤ ν₀ * realCoordSum x₀ / x₀.ofLp j := by positivity
    linarith
  let s₂ : ℝ := x₀.ofLp iPos
  have hs₂_pos : 0 < s₂ := hiPos
  have hrest_neg : ∀ j : Fin m, j ≠ iPos → x₀.ofLp j < 0 := fun j hj ↦
    lt_of_not_ge fun hge ↦ hj (hiPos_uniq j (lt_of_le_of_ne hge (hx₀_ne j).symm))
  let negImg : Finset ℝ := (Finset.univ.erase iPos).image fun j ↦ -x₀.ofLp j
  have hnegImg_pos : ∀ t ∈ negImg, 0 < t := fun t ht ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    exact neg_pos.2 (hrest_neg j (Finset.mem_erase.1 hj).1)
  have hnegImg_ne : negImg.Nonempty := by
    obtain ⟨iNeg, hiNeg⟩ := hneg₀
    have hne : iNeg ≠ iPos := fun h ↦ by linarith [h ▸ hiPos]
    exact ⟨-x₀.ofLp iNeg, Finset.mem_image.2 ⟨iNeg, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩,
      rfl⟩⟩
  have hnegImg_card : negImg.card ≤ 2 := by
    have himg_eq : (Finset.univ.image fun j : Fin m ↦ x₀.ofLp j) =
        insert s₂ (negImg.image (-·)) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_erase, negImg]
      exact ⟨by rintro ⟨j, rfl⟩; by_cases hj : j = iPos
                · exact Or.inl (by rw [hj])
                · exact Or.inr ⟨-x₀.ofLp j, ⟨j, ⟨hj, trivial⟩, rfl⟩, neg_neg _⟩,
        by rintro (rfl | ⟨_, ⟨j, ⟨_, _⟩, rfl⟩, rfl⟩)
           · exact ⟨iPos, rfl⟩
           · exact ⟨j, (neg_neg _).symm⟩⟩
    have hs₂_nmem : s₂ ∉ negImg.image (-·) := fun hmem ↦ by
      obtain ⟨t, ht, _⟩ := Finset.mem_image.1 hmem; linarith [hnegImg_pos t ht]
    have hcard_eq : (Finset.univ.image fun j : Fin m ↦ x₀.ofLp j).card = 1 + negImg.card := by
      rw [himg_eq, Finset.card_insert_of_notMem hs₂_nmem,
        Finset.card_image_of_injective _ neg_injective]
      omega
    linarith [hthree.1]
  let s₀ : ℝ := negImg.min' hnegImg_ne
  let s₁ : ℝ := negImg.max' hnegImg_ne
  have hs₀_pos : 0 < s₀ := hnegImg_pos s₀ (Finset.min'_mem negImg hnegImg_ne)
  have hs₀₁ : s₀ ≤ s₁ := Finset.min'_le negImg s₁ (Finset.max'_mem negImg hnegImg_ne)
  have hneg_cases : ∀ j : Fin m, j ≠ iPos → -x₀.ofLp j = s₀ ∨ -x₀.ofLp j = s₁ := by
    intro j hj
    have hmem : -x₀.ofLp j ∈ negImg :=
      Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩
    by_cases h1 : -x₀.ofLp j = s₀
    · exact Or.inl h1
    · by_cases h2 : -x₀.ofLp j = s₁
      · exact Or.inr h2
      · exfalso
        have hsub : {s₀, -x₀.ofLp j, s₁} ⊆ negImg := fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.min'_mem negImg hnegImg_ne
          · exact hmem
          · exact Finset.max'_mem negImg hnegImg_ne
        have hlt1 : s₀ < -x₀.ofLp j := lt_of_le_of_ne (Finset.min'_le negImg _ hmem) (Ne.symm h1)
        have hlt2 : -x₀.ofLp j < s₁ := lt_of_le_of_ne (Finset.le_max' negImg _ hmem) h2
        have hcard3 : ({s₀, -x₀.ofLp j, s₁} : Finset ℝ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hlt2.ne]
          · simp [hlt1.ne, (hlt1.trans hlt2).ne]
        linarith [Finset.card_le_card hsub]
  let key : Fin m → ℝ := fun j ↦ if j = iPos then 2 else if -x₀.ofLp j = s₀ then 0 else 1
  let σ : Equiv.Perm (Fin m) := Tuple.sort key
  let x' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (x₀.ofLp ∘ σ)
  have hperm' : IsUpToPermNeg x₀ x' := by
    rw [isUpToPermNeg_iff]; exact ⟨σ.symm, 1, Or.inl rfl, fun j ↦ by simp [x']⟩
  have hx'_sum : 0 ≤ realCoordSum x' := by
    have hsum_eq : realCoordSum x' = realCoordSum x₀ := by
      simp only [realCoordSum_eq, x', Function.comp_apply]
      exact Equiv.sum_comp σ fun j ↦ x₀.ofLp j
    linarith
  let v : Fin m → ℝ := key ∘ σ
  have hv_mono : Monotone v := Tuple.monotone_sort key
  let A₀ : Finset (Fin m) := Finset.univ.filter fun j ↦ v j < 1
  let A₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ v j < 2
  have hA₀_eq : A₀ = Finset.univ.filter fun j ↦ σ j ≠ iPos ∧ -x₀.ofLp (σ j) = s₀ := by
    ext j; simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, v, Function.comp_apply, key]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, h2]
    · simp [h1, h2]
  have hA₁_eq : A₁ = Finset.univ.filter fun j ↦ σ j ≠ iPos := by
    ext j; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, v, Function.comp_apply, key]
    split_ifs with h1 <;> simp [h1]
  have hA₁_card : A₁.card = m - 1 := by
    rw [hA₁_eq]
    have himg : (Finset.univ.filter fun j : Fin m ↦ σ j ≠ iPos) =
        (Finset.univ.erase iPos).image σ.symm := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase]
      exact ⟨fun hj ↦ ⟨σ j, ⟨hj, trivial⟩, Equiv.symm_apply_apply σ j⟩,
        by rintro ⟨k, ⟨hk, _⟩, rfl⟩; simpa using hk⟩
    rw [himg, Finset.card_image_of_injective _ σ.symm.injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hA₀_ge1 : 1 ≤ A₀.card := by
    rw [Finset.one_le_card, hA₀_eq]
    obtain ⟨j₀, hj₀, hjs₀⟩ := Finset.mem_image.1 (Finset.min'_mem negImg hnegImg_ne)
    exact ⟨σ.symm j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_erase.1 hj₀).1, by simpa using hjs₀⟩⟩
  have hA₀_le : A₀.card ≤ m - 1 := by
    rw [← hA₁_card]
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [hA₀_eq] at hj; rw [hA₁_eq]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
  have heq_k₀ : s₀ = s₁ → A₀.card = m - 1 := fun hs_eq ↦ by
    rw [← hA₁_card]
    refine congr_arg Finset.card ?_
    ext j; rw [hA₀_eq, hA₁_eq, Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    rcases hneg_cases (σ j) hne with h | h
    · exact h
    · exact h.trans hs_eq.symm
  have hlt_k₀ : s₀ < s₁ → A₀.card < m - 1 := fun hs_lt ↦ by
    rw [← hA₁_card]
    obtain ⟨j₁, hj₁, hjs₁⟩ := Finset.mem_image.1 (Finset.max'_mem negImg hnegImg_ne)
    have hj₁_ne : j₁ ≠ iPos := (Finset.mem_erase.1 hj₁).1
    refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
    · rw [hA₀_eq] at hj; rw [hA₁_eq]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
    · have hmem1 : σ.symm j₁ ∈ A₁ := by
        rw [hA₁_eq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hj₁_ne⟩
      have h01 := (Finset.mem_filter.1 (hA₀_eq ▸ hsub hmem1)).2.2
      simp only [Equiv.apply_symm_apply] at h01
      linarith
  refine ⟨x', A₀.card, s₀, s₁, s₂, hperm₀.trans hperm', hx'_sum, hA₀_ge1, hA₀_le, hs₀_pos,
    hs₀₁, hs₂_pos, heq_k₀, hlt_k₀, fun j ↦ ?_⟩
  by_cases hj0 : j.1 < A₀.card
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
    have hmem : j ∈ A₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (monotone_filter_lt_iff hv_mono 1 j).1 hj0⟩
    rw [hA₀_eq] at hmem
    have hval := (Finset.mem_filter.1 hmem).2.2
    change x₀.ofLp (σ j) = -s₀
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
    have hge1 : 1 ≤ v j := not_lt.1 fun h ↦ hj0 ((monotone_filter_lt_iff hv_mono 1 j).2 h)
    by_cases hj1 : j.1 < m - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h)]
      rw [← hA₁_card] at hj1
      have hmem : j ∈ A₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (monotone_filter_lt_iff hv_mono 2 j).1 hj1⟩
      rw [hA₁_eq] at hmem
      have hne : σ j ≠ iPos := (Finset.mem_filter.1 hmem).2
      have hnot0 : -x₀.ofLp (σ j) ≠ s₀ := fun h ↦ by
        have hv0 : v j = 0 := by simp [v, key, hne, h]
        linarith
      have hval : -x₀.ofLp (σ j) = s₁ := (hneg_cases (σ j) hne).resolve_left hnot0
      change x₀.ofLp (σ j) = -s₁
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
      rw [← hA₁_card] at hj1
      have hge2 : 2 ≤ v j := not_lt.1 fun h ↦ hj1 ((monotone_filter_lt_iff hv_mono 2 j).2 h)
      have hσ_eq : σ j = iPos := by
        by_contra hne
        have hv_lt : v j < 2 := by
          dsimp [v, key]; split_ifs <;> norm_num
        linarith
      change x₀.ofLp (σ j) = s₂
      rw [hσ_eq]

/-- Lemma 2.6 (3-value branch, `obtuse.tex:84-98`): if `x`
has three distinct coordinate values, then the larger negative value `-s₁` has multiplicity one. -/
theorem obtuse_localMin_no_zero_three_shape {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x)
    (hcard : (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 3) :
    3 ≤ m ∧ ∃ (x' : EuclideanSpace ℝ (Fin m)) (s₀ s₁ s₂ : ℝ),
      IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧ 0 < s₀ ∧ s₀ < s₁ ∧ 0 < s₂ ∧
      ∀ j : Fin m, x'.ofLp j =
        if j.1 < m - 2 then -s₀ else if j.1 = m - 2 then -s₁ else s₂ := by
  classical
  obtain ⟨x', k₀, s₀, s₁, s₂, hperm, hx'_sum, hk₀_ge1, _, hs₀_pos, hs₀₁, hs₂_pos,
    heq_k₀, hlt_k₀, hx'_eq⟩ := obtuse_localMin_no_zero_shape hm hν hx hx_ne hmin
  have hs_lt : s₀ < s₁ := by
    by_contra! hle
    have hk₀_eq : k₀ = m - 1 := heq_k₀ (le_antisymm hs₀₁ hle)
    have hsub : (Finset.univ.image fun j : Fin m ↦ x'.ofLp j) ⊆ {-s₀, s₂} := fun t ht ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
      rw [hx'_eq j, hk₀_eq]; split_ifs <;> simp
    have hle2 : (Finset.univ.image fun j : Fin m ↦ x'.ofLp j).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [← hperm.coordImage_card_eq, hcard] at hle2
    omega
  have hk₀_lt : k₀ < m - 1 := hlt_k₀ hs_lt
  have hm3 : 3 ≤ m := by omega
  have hx'_norm : ‖x'‖ = 1 := hperm.symm.norm_eq.trans hx
  have hx'_ne : ∀ j : Fin m, x'.ofLp j ≠ 0 := (hperm.no_zero_coord_iff).1 hx_ne
  obtain ⟨l, hl, hhess⟩ := obtuse_localMin_lagrange ν₀ hx'_norm hx'_ne
    (hperm.isLocalMinOn_obtuseObj hx hmin)
  have hk₀_eq : k₀ = m - 2 := by
    by_contra hne
    have hk₀_le2 : k₀ < m - 2 := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i : Fin m := ⟨k₀, by omega⟩
    let k : Fin m := ⟨k₀ + 1, by omega⟩
    have hik : i ≠ k := fun h ↦ by have := congr_arg Fin.val h; dsimp [i, k] at this; omega
    have hxi0 : x'.ofLp i0 = -s₀ := by
      rw [hx'_eq i0, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [i0]; omega : i0.1 < k₀) h)]
    have hxi : x'.ofLp i = -s₁ := by
      rw [hx'_eq i, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [i]; omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [i]; omega : i.1 < m - 1) h)]
    have hxk : x'.ofLp k = -s₁ := by
      rw [hx'_eq k, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [k]; omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [k]; omega : k.1 < m - 1) h)]
    let r : ℝ := s₁ / s₀
    let c : ℝ := ν₀ * realCoordSum x' / s₀
    have hr_gt1 : 1 < r := (one_lt_div hs₀_pos).2 hs_lt
    have hs₁_pos : 0 < s₁ := hs₀_pos.trans hs_lt
    have hlog0 : Real.log (s₀ ^ 2) + 1 + l = -c := by
      have h0 := hl i0; rw [obtuseLagrangeGrad_apply, hxi0, neg_sq] at h0
      dsimp [c]; field_simp [hs₀_pos.ne']; linarith
    have hlog1 : Real.log (s₁ ^ 2) + 1 + l = -(c / r) := by
      have hi := hl i; rw [obtuseLagrangeGrad_apply, hxi, neg_sq] at hi
      dsimp [c, r]; field_simp [hs₀_pos.ne', hs₁_pos.ne']; linarith
    have hlog_r : Real.log r = (c * (r - 1)) / (2 * r) := by
      have hs₁_eq : s₁ = r * s₀ := by dsimp [r]; field_simp [hs₀_pos.ne']
      have hdiff : Real.log (s₁ ^ 2) - Real.log (s₀ ^ 2) = c - c / r := by linarith
      have hsq_eq : Real.log (s₁ ^ 2) - Real.log (s₀ ^ 2) = 2 * Real.log r := by
        rw [hs₁_eq, mul_pow, Real.log_mul (sq_pos_of_pos (by linarith)).ne'
          (sq_pos_of_pos hs₀_pos).ne', Real.log_pow]
        push_cast; ring
      rw [hsq_eq] at hdiff
      field_simp [(by linarith : 0 < r).ne'] at hdiff ⊢
      linarith
    have hcr : c / r = 2 * Real.log r / (r - 1) := by
      rw [hlog_r]; field_simp [(by linarith : 0 < r).ne', (sub_pos.2 hr_gt1).ne']
    have hlog_s1 : Real.log ((x'.ofLp i) ^ 2) + 1 + l = -(c / r) := by
      rw [hxi, neg_sq]; exact hlog1
    have hhess_ik := hhess (pairTestVec i k) (pairTestVec_inner_eq_zero hik (hxi.trans hxk.symm))
    rw [pairTestVec_hessian_eq hik (hxi.trans hxk.symm) hlog_s1] at hhess_ik
    have hdiv_lt : Real.log r / (r - 1) < 1 :=
      (div_lt_one (sub_pos.2 hr_gt1)).2 (Real.log_lt_sub_one_of_pos (by linarith) hr_gt1.ne')
    have hlt0 : -4 * (-(c / r) + 2) < 0 := by
      have : -(c / r) + 2 = 2 * (1 - Real.log r / (r - 1)) := by rw [hcr]; ring
      linarith
    linarith
  refine ⟨hm3, x', s₀, s₁, s₂, hperm, hx'_sum, hs₀_pos, hs_lt, hs₂_pos, fun j ↦ ?_⟩
  rw [hx'_eq j, hk₀_eq]
  split_ifs <;> first | rfl | omega

/-- Lemma 2.6 (at-most-two-value branch, `obtuse.tex:84-98`):
if `x` has at most two distinct coordinate values, then it actually has two distinct values and
matches `(-s₀, ..., -s₀, s₂)` up to permutation and negation. -/
theorem obtuse_localMin_no_zero_atMostTwo_shape {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x)
    (hcard : (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card ≤ 2) :
    (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 2 ∧
      ∃ (x' : EuclideanSpace ℝ (Fin m)) (s₀ s₂ : ℝ),
        IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧ 0 < s₀ ∧ 0 < s₂ ∧
        ∀ j : Fin m, x'.ofLp j = if j.1 = m - 1 then s₂ else -s₀ := by
  classical
  obtain ⟨x', k₀, s₀, s₁, s₂, hperm, hx'_sum, hk₀_ge1, _, hs₀_pos, hs₀₁, hs₂_pos,
    heq_k₀, hlt_k₀, hx'_eq⟩ := obtuse_localMin_no_zero_shape hm hν hx hx_ne hmin
  have hs_eq : s₀ = s₁ := by
    by_contra hne
    have hs_lt : s₀ < s₁ := lt_of_le_of_ne hs₀₁ hne
    have hk₀_lt : k₀ < m - 1 := hlt_k₀ hs_lt
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨k₀, by omega⟩
    let j2 : Fin m := ⟨m - 1, by omega⟩
    have hv0 : x'.ofLp j0 = -s₀ := by
      rw [hx'_eq j0, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [j0]; omega : j0.1 < k₀) h)]
    have hv1 : x'.ofLp j1 = -s₁ := by
      rw [hx'_eq j1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j1]; omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk₀_lt h)]
    have hv2 : x'.ofLp j2 = s₂ := by
      rw [hx'_eq j2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j2]; omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j2]; omega))]
    have hsub : {-s₁, -s₀, s₂} ⊆ (Finset.univ.image fun j : Fin m ↦ x'.ofLp j) := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_image.2 ⟨j1, Finset.mem_univ _, hv1⟩
      · exact Finset.mem_image.2 ⟨j0, Finset.mem_univ _, hv0⟩
      · exact Finset.mem_image.2 ⟨j2, Finset.mem_univ _, hv2⟩
    have hcard3 : ({-s₁, -s₀, s₂} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [(by linarith : -s₀ ≠ s₂)]
      · simp [(by linarith : -s₁ ≠ -s₀), (by linarith : -s₁ ≠ s₂)]
    have hge3 : 3 ≤ (Finset.univ.image fun j : Fin m ↦ x'.ofLp j).card :=
      hcard3 ▸ Finset.card_le_card hsub
    rw [← hperm.coordImage_card_eq] at hge3
    omega
  have hx'_form : ∀ j : Fin m, x'.ofLp j = if j.1 = m - 1 then s₂ else -s₀ := fun j ↦ by
    rw [hx'_eq j, heq_k₀ hs_eq]; split_ifs <;> first | rfl | omega
  have hcard2 : (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 2 := by
    rw [hperm.coordImage_card_eq]
    have himg : (Finset.univ.image fun j : Fin m ↦ x'.ofLp j) = {-s₀, s₂} := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨j, rfl⟩; rw [hx'_form j]; split_ifs <;> simp,
        by rintro (rfl | rfl)
           · refine ⟨⟨0, by omega⟩, ?_⟩
             rw [hx'_form ⟨0, by omega⟩]; simp [show (0 : ℕ) ≠ m - 1 by omega]
           · exact ⟨⟨m - 1, by omega⟩, by rw [hx'_form ⟨m - 1, by omega⟩]; simp⟩⟩
    rw [himg, Finset.card_insert_of_notMem (by simp [(by linarith : -s₀ ≠ s₂)]),
      Finset.card_singleton]
  exact ⟨hcard2, x', s₀, s₂, hperm, hx'_sum, hs₀_pos, hs₂_pos, hx'_form⟩

/-- Lemma 2.6 (`\label{lemma:obtuse-shape-final}`, `obtuse.tex:84-98`): complete refined shape
classification for nonzero local minimizers of `obtuseObj ν₀` on the unit sphere. -/
theorem obtuse_localMin_no_zero_shape_final {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    ((Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 3 →
      3 ≤ m ∧ ∃ (x' : EuclideanSpace ℝ (Fin m)) (s₀ s₁ s₂ : ℝ),
        IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧ 0 < s₀ ∧ s₀ < s₁ ∧ 0 < s₂ ∧
        ∀ j : Fin m, x'.ofLp j =
          if j.1 < m - 2 then -s₀ else if j.1 = m - 2 then -s₁ else s₂) ∧
    ((Finset.univ.image fun j : Fin m ↦ x.ofLp j).card ≤ 2 →
      (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 2 ∧
      ∃ (x' : EuclideanSpace ℝ (Fin m)) (s₀ s₂ : ℝ),
        IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧ 0 < s₀ ∧ 0 < s₂ ∧
        ∀ j : Fin m, x'.ofLp j = if j.1 = m - 1 then s₂ else -s₀) :=
  ⟨obtuse_localMin_no_zero_three_shape hm hν hx hx_ne hmin,
   obtuse_localMin_no_zero_atMostTwo_shape hm hν hx hx_ne hmin⟩

end Shape

/-! ### Part 5: Elimination of Three-Value Minimizers -/

section NoThreeValues

private lemma sum_three_block {m : ℕ} (hm : 3 ≤ m) (a b c : ℝ) (f : Fin m → ℝ)
    (ha : ∀ j : Fin m, j.1 < m - 2 → f j = a)
    (hb : ∀ j : Fin m, j.1 = m - 2 → f j = b)
    (hc : ∀ j : Fin m, j.1 = m - 1 → f j = c) :
    (∑ j : Fin m, f j) = ((m - 2 : ℕ) : ℝ) * a + b + c := by
  let i1 : Fin m := ⟨m - 2, by omega⟩
  let i2 : Fin m := ⟨m - 1, by omega⟩
  have h12 : i1 ≠ i2 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩)]
  have hrest_eq : ∀ j ∈ (Finset.univ.erase i1).erase i2, f j = a := fun j hj ↦ by
    have hj2 : j ≠ i2 := (Finset.mem_erase.1 hj).1
    have hj1 : j ≠ i1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    exact ha j (by
      have : j.1 ≠ m - 2 := fun h ↦ hj1 (Fin.ext h)
      have : j.1 ≠ m - 1 := fun h ↦ hj2 (Fin.ext h)
      omega)
  have hcard_rest : ((Finset.univ.erase i1).erase i2).card = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_fin]
    omega
  rw [Finset.sum_congr rfl hrest_eq, Finset.sum_const, hcard_rest, nsmul_eq_mul,
    hb i1 rfl, hc i2 rfl]
  ring

private def threeBlockVec {m : ℕ} (α β γ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if j.1 < m - 2 then α else if j.1 = m - 2 then β else γ

private def obtusePk (kr r s c : ℝ) : ℝ :=
  -c ^ 2 * kr - c ^ 2 * r ^ 2 - c ^ 2 * s ^ 2 + 2 * c * kr * r - 2 * c * kr * s -
    2 * c * r ^ 2 * s + 2 * c * r ^ 2 + 2 * c * r * s ^ 2 + 2 * c * s ^ 2 + 4 * kr * r * s +
    4 * r ^ 2 * s - 4 * r * s ^ 2

private def obtuseK (σ t κ : ℝ) : ℝ :=
  κ ^ 2 * (σ ^ 2 + t ^ 2 + 1) +
    κ * (σ ^ 2 * (t - 1) - σ * (t ^ 2 + 1) - t * (t - 1)) + σ * t * (t - σ - 1)

private lemma threeBlockVec_hessian_eq (kr r s c ν₀ M₁₁ M₁₂ M₂₂ α β : ℝ)
    (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hM11 : M₁₁ = kr * (-2 * (2 - c)) + (kr ^ 2 / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * kr ^ 2 * (1 + 1 / s) ^ 2)
    (hM12 : M₁₂ = (kr * r / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * kr * (1 + 1 / s) * (1 + r / s))
    (hM22 : M₂₂ = (-2 * (2 - c / r)) + (r ^ 2 / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * (1 + r / s) ^ 2) :
    let γ := (kr * α + r * β) / s
    kr * (-2 * (2 - c)) * α ^ 2 + (-2 * (2 - c / r)) * β ^ 2 +
        (-2 * (2 + c / s)) * γ ^ 2 + 2 * ν₀ * (kr * α + β + γ) ^ 2 =
      M₁₁ * α ^ 2 + 2 * M₁₂ * α * β + M₂₂ * β ^ 2 := by
  intro γ; rw [hM11, hM12, hM22]; dsimp [γ]; field_simp [hs0, hr0]; ring

private lemma threeBlock_det_eq (kr r s c ν₀ M₁₁ M₁₂ M₂₂ : ℝ)
    (hs0 : s ≠ 0) (hr0 : r ≠ 0) (hden : s - kr - r ≠ 0) (hν₀ : ν₀ = c / (s - kr - r))
    (hM11 : M₁₁ = kr * (-2 * (2 - c)) + (kr ^ 2 / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * kr ^ 2 * (1 + 1 / s) ^ 2)
    (hM12 : M₁₂ = (kr * r / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * kr * (1 + 1 / s) * (1 + r / s))
    (hM22 : M₂₂ = (-2 * (2 - c / r)) + (r ^ 2 / s ^ 2) * (-2 * (2 + c / s)) +
      2 * ν₀ * (1 + r / s) ^ 2) :
    M₁₁ * M₂₂ - M₁₂ ^ 2 =
      -(4 * kr * (kr + r ^ 2 + s ^ 2) / (r * s ^ 3 * (s - kr - r))) * obtusePk kr r s c := by
  rw [hM11, hM12, hM22, hν₀]; dsimp [obtusePk]; field_simp [hs0, hr0, hden]; ring

private lemma threeBlock_Pk_split (kr r s c : ℝ) :
    obtusePk kr r s c = obtusePk 1 r s c + (kr - 1) * (2 * r - c) * (c + 2 * s) := by
  dsimp [obtusePk]; ring

private lemma threeBlock_P1_eq_K (σ t κ : ℝ) (hσ : σ ≠ 0) :
    obtusePk 1 (1 / σ) (t / σ) (2 * κ / σ) = -(4 / σ ^ 4) * obtuseK σ t κ := by
  dsimp [obtusePk, obtuseK]; field_simp [hσ]; ring

private lemma threeBlock_K_factor (α κ β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (h1α : 1 + α ≠ 0)
    (hκ : κ ≠ 0) (h1κ : 1 - κ ≠ 0) (hβ1 : β - 1 ≠ 0) :
    obtuseK (κ / β) (κ / α) κ =
      (κ ^ 2 / (α ^ 2 * β ^ 2)) * (α * (1 + α) * κ * (1 - κ) * β * (β - 1)) *
        (1 / (κ * (1 - κ)) - 1 / (α * (1 + α)) - 1 / (β * (β - 1))) := by
  dsimp [obtuseK]; field_simp [hα, hβ, h1α, hκ, h1κ, hβ1]; ring

private lemma obtuseK_neg_of_curve {σ t κ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (ht1 : 1 < t)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκ_σ : κ = -σ * Real.log σ / (1 - σ))
    (hκ_t : κ = t * Real.log t / (1 + t)) : obtuseK σ t κ < 0 := by
  have ht0 : 0 < t := by linarith
  let α' : ℝ := κ / t
  let β' : ℝ := κ / σ
  have hα'_pos : 0 < α' := div_pos hκ0 ht0
  have hα'_lt : α' < κ := div_lt_self hκ0 ht1
  have hβ'_gt1 : 1 < β' := by
    have hβ'_eq : β' = -Real.log σ / (1 - σ) := by
      dsimp [β']; rw [hκ_σ]; field_simp [hσ0.ne', (sub_pos.2 hσ1).ne']
    rw [hβ'_eq, one_lt_div (sub_pos.2 hσ1)]
    linarith [Real.log_lt_sub_one_of_pos hσ0 hσ1.ne]
  have heq₁ : α' * Real.exp α' = κ * Real.exp (-κ) := by
    have hα'_log : α' = Real.log t / (1 + t) := by
      dsimp [α']; rw [hκ_t]; field_simp [ht0.ne', (by positivity : 1 + t ≠ 0)]
    have hlog_t : Real.log t = α' + κ := by
      have ht_eq : t = κ / α' := by dsimp [α']; field_simp [hκ0.ne', ht0.ne']
      have hmul1 : α' * (1 + t) = Real.log t := by
        field_simp [(by positivity : 1 + t ≠ 0)] at hα'_log; linarith
      calc Real.log t = α' + α' * t := by linarith
        _ = α' + κ := by rw [ht_eq]; field_simp [hα'_pos.ne']
    have hexp_t : κ / α' = Real.exp α' * Real.exp κ := by
      have ht_eq : t = κ / α' := by dsimp [α']; field_simp [hκ0.ne', ht0.ne']
      rw [← ht_eq, ← Real.exp_add, ← hlog_t, Real.exp_log ht0]
    have h1 : κ = α' * Real.exp α' * Real.exp κ := by
      field_simp [hα'_pos.ne'] at hexp_t ⊢; exact hexp_t
    calc α' * Real.exp α' = α' * Real.exp α' * (Real.exp κ * Real.exp (-κ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = (α' * Real.exp α' * Real.exp κ) * Real.exp (-κ) := by ring
      _ = κ * Real.exp (-κ) := by rw [← h1]
  have heq₂ : κ * Real.exp (-κ) = β' * Real.exp (-β') := by
    have hβ'_log : β' = -Real.log σ / (1 - σ) := by
      dsimp [β']; rw [hκ_σ]; field_simp [hσ0.ne', (sub_pos.2 hσ1).ne']
    have hlog_σ : Real.log σ = κ - β' := by
      have hσ_eq : σ = κ / β' := by dsimp [β']; field_simp [hκ0.ne', hσ0.ne']
      have hmul1 : β' * (1 - σ) = -Real.log σ := by
        field_simp [(sub_pos.2 hσ1).ne'] at hβ'_log; linarith
      calc Real.log σ = β' * σ - β' := by linarith
        _ = κ - β' := by rw [hσ_eq]; field_simp [(by linarith : β' ≠ 0)]
    have hexp_σ : κ / β' = Real.exp κ * Real.exp (-β') := by
      have hσ_eq : σ = κ / β' := by dsimp [β']; field_simp [hκ0.ne', hσ0.ne']
      rw [← hσ_eq, ← Real.exp_add, ← sub_eq_add_neg, ← hlog_σ, Real.exp_log hσ0]
    have h1 : κ = β' * Real.exp κ * Real.exp (-β') := by
      field_simp [(by linarith : β' ≠ 0)] at hexp_σ ⊢; exact hexp_σ
    calc κ * Real.exp (-κ) = (β' * Real.exp κ * Real.exp (-β')) * Real.exp (-κ) := by rw [← h1]
      _ = β' * Real.exp (-β') * (Real.exp κ * Real.exp (-κ)) := by ring
      _ = β' * Real.exp (-β') := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrecip := obtuse_reciprocal_ineq hα'_pos hα'_lt hκ1 hβ'_gt1 heq₁ heq₂
  have hσ_eq : σ = κ / β' := by dsimp [β']; field_simp [hκ0.ne', hσ0.ne']
  have ht_eq : t = κ / α' := by dsimp [α']; field_simp [hκ0.ne', ht0.ne']
  rw [hσ_eq, ht_eq, threeBlock_K_factor α' κ β' hα'_pos.ne' (by linarith) (by positivity)
    hκ0.ne' (sub_pos.2 hκ1).ne' (sub_pos.2 hβ'_gt1).ne']
  have hpre_pos : 0 < (κ ^ 2 / (α' ^ 2 * β' ^ 2)) *
      (α' * (1 + α') * κ * (1 - κ) * β' * (β' - 1)) := by
    have h1 : 0 < 1 - κ := sub_pos.2 hκ1
    have h2 : 0 < β' - 1 := sub_pos.2 hβ'_gt1
    positivity
  exact mul_neg_of_pos_of_neg hpre_pos (by linarith)

private lemma exists_neg_quad_of_det_neg {M₁₁ M₁₂ M₂₂ : ℝ} (hdet : M₁₁ * M₂₂ - M₁₂ ^ 2 < 0) :
    ∃ α β : ℝ, M₁₁ * α ^ 2 + 2 * M₁₂ * α * β + M₂₂ * β ^ 2 < 0 := by
  rcases lt_trichotomy M₁₁ 0 with hneg | rfl | hpos
  · exact ⟨1, 0, by simpa using hneg⟩
  · have hM12 : M₁₂ ≠ 0 := fun h ↦ by simp [h] at hdet
    refine ⟨-(M₂₂ + 1) / (2 * M₁₂), 1, ?_⟩
    have heq : 0 * (-(M₂₂ + 1) / (2 * M₁₂)) ^ 2 +
        2 * M₁₂ * (-(M₂₂ + 1) / (2 * M₁₂)) * 1 + M₂₂ * 1 ^ 2 = -1 := by
      field_simp [hM12]; ring
    linarith
  · refine ⟨-M₁₂, M₁₁, ?_⟩
    have heq : M₁₁ * (-M₁₂) ^ 2 + 2 * M₁₂ * (-M₁₂) * M₁₁ + M₂₂ * M₁₁ ^ 2 =
        M₁₁ * (M₁₁ * M₂₂ - M₁₂ ^ 2) := by ring
    exact heq ▸ mul_neg_of_pos_of_neg hpos hdet

/-- Lemma 2.7 (`\label{lemma:obtuse-no-three}`, `obtuse.tex:102-188`): for `ν₀ > 0`, there is no
unit-sphere local minimizer of `obtuseObj ν₀` with no zero coordinate and three distinct
coordinate values. -/
theorem obtuse_no_three_values {m : ℕ} {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x)
    (hcard : (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 3) : False := by
  have hm3 : 3 ≤ m := by
    have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun j ↦ x.ofLp j)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  obtain ⟨_, x', s₀, s₁, s₂, hperm, _, hs₀_pos, hs_lt, hs₂_pos, hx'_eq⟩ :=
    obtuse_localMin_no_zero_three_shape (by omega) hν hx hx_ne hmin hcard
  have hx'_norm : ‖x'‖ = 1 := hperm.symm.norm_eq.trans hx
  have hx'_ne : ∀ j : Fin m, x'.ofLp j ≠ 0 := (hperm.no_zero_coord_iff).1 hx_ne
  obtain ⟨l, hl, hhess⟩ := obtuse_localMin_lagrange ν₀ hx'_norm hx'_ne
    (hperm.isLocalMinOn_obtuseObj hx hmin)
  let k : ℕ := m - 2
  let kr : ℝ := (k : ℝ)
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkr1 : (1 : ℝ) ≤ kr := show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1
  have hkr_pos : 0 < kr := by linarith
  let r : ℝ := s₁ / s₀
  let s : ℝ := s₂ / s₀
  have hs₁_pos : 0 < s₁ := hs₀_pos.trans hs_lt
  have hr_gt1 : 1 < r := (one_lt_div hs₀_pos).2 hs_lt
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := div_pos hs₂_pos hs₀_pos
  have hs₁_eq : s₁ = r * s₀ := by dsimp [r]; field_simp [hs₀_pos.ne']
  have hs₂_eq : s₂ = s * s₀ := by dsimp [s]; field_simp [hs₀_pos.ne']
  let c : ℝ := ν₀ * realCoordSum x' / s₀
  have hx'_sum_formula : realCoordSum x' = s₀ * (s - kr - r) := by
    rw [realCoordSum_eq, sum_three_block hm3 (-s₀) (-s₁) s₂ (fun j ↦ x'.ofLp j)
      (fun j hj ↦ by rw [hx'_eq j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)])
      (fun j hj ↦ by rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h)])
      (fun j hj ↦ by rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])]
    dsimp [kr, k]; rw [hs₁_eq, hs₂_eq]; ring
  have hc_formula : c = ν₀ * (s - kr - r) := by
    dsimp [c]; rw [hx'_sum_formula]; field_simp [hs₀_pos.ne']
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨m - 2, by omega⟩
  let j2 : Fin m := ⟨m - 1, by omega⟩
  have hxj0 : x'.ofLp j0 = -s₀ := by
    rw [hx'_eq j0, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [j0]; omega : j0.1 < m - 2) h)]
  have hxj1 : x'.ofLp j1 = -s₁ := by
    rw [hx'_eq j1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j1]; omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : j1.1 = m - 2) h)]
  have hxj2 : x'.ofLp j2 = s₂ := by
    rw [hx'_eq j2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j2]; omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [j2]; omega))]
  have hlog0 : Real.log (s₀ ^ 2) + 1 + l = -c := by
    have h0 := hl j0; rw [obtuseLagrangeGrad_apply, hxj0, neg_sq] at h0
    dsimp [c]; field_simp [hs₀_pos.ne']; linarith
  have hlog1 : Real.log (s₁ ^ 2) + 1 + l = -(c / r) := by
    have h1 := hl j1; rw [obtuseLagrangeGrad_apply, hxj1, neg_sq] at h1
    dsimp [c, r]; field_simp [hs₀_pos.ne', hs₁_pos.ne']; linarith
  have hlog2 : Real.log (s₂ ^ 2) + 1 + l = c / s := by
    have h2 := hl j2; rw [obtuseLagrangeGrad_apply, hxj2] at h2
    dsimp [c, s]; field_simp [hs₀_pos.ne', hs₂_pos.ne']; linarith
  have hc_log_r : c = 2 * r * Real.log r / (r - 1) := by
    have hdiff : Real.log (s₁ ^ 2) - Real.log (s₀ ^ 2) = c - c / r := by linarith
    have hsq : Real.log (s₁ ^ 2) - Real.log (s₀ ^ 2) = 2 * Real.log r := by
      rw [hs₁_eq, mul_pow, Real.log_mul (sq_pos_of_pos hr_pos).ne' (sq_pos_of_pos hs₀_pos).ne',
        Real.log_pow]
      push_cast; ring
    rw [hsq] at hdiff
    field_simp [hr_pos.ne', (sub_pos.2 hr_gt1).ne'] at hdiff ⊢; linarith
  have hc_pos : 0 < c := by
    rw [hc_log_r]
    exact div_pos (mul_pos (mul_pos two_pos hr_pos) (Real.log_pos hr_gt1)) (sub_pos.2 hr_gt1)
  have hs_gt : kr + r < s := by
    have hpos_den : 0 < s - kr - r := by nlinarith [hc_formula]
    linarith
  have hν₀_eq : ν₀ = c / (s - kr - r) := by
    rw [hc_formula]; field_simp [(by linarith : 0 < s - kr - r).ne']
  have hs_log_eq : s * Real.log s / (1 + s) = r * Real.log r / (r - 1) := by
    have hdiff : Real.log (s₂ ^ 2) - Real.log (s₀ ^ 2) = c / s + c := by linarith
    have hsq : Real.log (s₂ ^ 2) - Real.log (s₀ ^ 2) = 2 * Real.log s := by
      rw [hs₂_eq, mul_pow, Real.log_mul (sq_pos_of_pos hs_pos).ne' (sq_pos_of_pos hs₀_pos).ne',
        Real.log_pow]
      push_cast; ring
    rw [hsq] at hdiff
    have hc2 : c / 2 = r * Real.log r / (r - 1) := by rw [hc_log_r]; ring
    rw [← hc2]; field_simp [hs_pos.ne', (by positivity : 1 + s ≠ 0)] at hdiff ⊢; linarith
  let σ : ℝ := 1 / r
  let t : ℝ := s / r
  have hσ_pos : 0 < σ := one_div_pos.2 hr_pos
  have hσ_lt1 : σ < 1 := (div_lt_one hr_pos).2 hr_gt1
  have ht_gt1 : 1 < t := (one_lt_div hr_pos).2 (by linarith)
  have ht_pos : 0 < t := by linarith
  have hr_inv : r = 1 / σ := by dsimp [σ]; rw [one_div_one_div]
  have hs_inv : s = t / σ := by dsimp [σ, t]; field_simp [hr_pos.ne']
  let κ : ℝ := -σ * Real.log σ / (1 - σ)
  have hκ_eq_r : κ = Real.log r / (r - 1) := by
    dsimp [κ, σ]; rw [one_div, Real.log_inv]
    field_simp [hr_pos.ne', (sub_pos.2 hr_gt1).ne']
  have hc_eq_κ : c = 2 * κ / σ := by
    rw [hc_log_r, hκ_eq_r, hr_inv]; field_simp [hσ_pos.ne']
  have hκ_eq_t : κ = t * Real.log t / (1 + t) := by
    have hrt : s = r * t := by dsimp [t]; field_simp [hr_pos.ne']
    rw [hrt, Real.log_mul hr_pos.ne' ht_pos.ne'] at hs_log_eq
    have hr1 : r - 1 ≠ 0 := (sub_pos.2 hr_gt1).ne'
    field_simp [(by positivity : 1 + r * t ≠ 0), hr1] at hs_log_eq
    have hzero : t * (r - 1) * Real.log t - (1 + t) * Real.log r = 0 := by linarith
    rw [hκ_eq_r]; field_simp [hr1, (by positivity : 1 + t ≠ 0)]; linarith
  have hκ_pos : 0 < κ := by
    rw [hκ_eq_r]; exact div_pos (Real.log_pos hr_gt1) (sub_pos.2 hr_gt1)
  have hκ_lt1 : κ < 1 := by
    rw [hκ_eq_r]
    exact (div_lt_one (sub_pos.2 hr_gt1)).2 (Real.log_lt_sub_one_of_pos hr_pos hr_gt1.ne')
  have hK_neg : obtuseK σ t κ < 0 :=
    obtuseK_neg_of_curve hσ_pos hσ_lt1 ht_gt1 hκ_pos hκ_lt1 rfl hκ_eq_t
  have hP1_pos : 0 < obtusePk 1 r s c := by
    rw [hr_inv, hs_inv, hc_eq_κ, threeBlock_P1_eq_K σ t κ hσ_pos.ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (by norm_num) (pow_pos hσ_pos 4))) hK_neg
  have hPk_pos : 0 < obtusePk kr r s c := by
    rw [threeBlock_Pk_split]
    have hc_lt : c < 2 * r := by
      have hdiv_lt : Real.log r / (r - 1) < 1 :=
        (div_lt_one (sub_pos.2 hr_gt1)).2 (Real.log_lt_sub_one_of_pos hr_pos hr_gt1.ne')
      have hmul := mul_lt_mul_of_pos_left hdiv_lt (by positivity : 0 < 2 * r)
      rw [hc_log_r]; linarith [show 2 * r * (Real.log r / (r - 1)) = 2 * r * Real.log r / (r - 1)
        by ring]
    have hrem_nn : 0 ≤ (kr - 1) * (2 * r - c) * (c + 2 * s) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hkr1) (sub_pos.2 hc_lt).le) (by positivity)
    linarith
  let h₀ := -2 * (2 - c)
  let h₁ := -2 * (2 - c / r)
  let h₂ := -2 * (2 + c / s)
  let M₁₁ := kr * h₀ + (kr ^ 2 / s ^ 2) * h₂ + 2 * ν₀ * kr ^ 2 * (1 + 1 / s) ^ 2
  let M₁₂ := (kr * r / s ^ 2) * h₂ + 2 * ν₀ * kr * (1 + 1 / s) * (1 + r / s)
  let M₂₂ := h₁ + (r ^ 2 / s ^ 2) * h₂ + 2 * ν₀ * (1 + r / s) ^ 2
  have hdet_neg : M₁₁ * M₂₂ - M₁₂ ^ 2 < 0 := by
    rw [threeBlock_det_eq kr r s c ν₀ M₁₁ M₁₂ M₂₂ hs_pos.ne' hr_pos.ne'
      (by linarith : 0 < s - kr - r).ne' hν₀_eq rfl rfl rfl]
    have hden_pos : 0 < r * s ^ 3 * (s - kr - r) :=
      mul_pos (mul_pos hr_pos (pow_pos hs_pos 3)) (by linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by positivity) hden_pos)) hPk_pos
  obtain ⟨α, β, hquad_neg⟩ := exists_neg_quad_of_det_neg hdet_neg
  let γ : ℝ := (kr * α + r * β) / s
  let y : EuclideanSpace ℝ (Fin m) := threeBlockVec α β γ
  have hy_inner : ⟪x', y⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, sum_three_block hm3 (-s₀ * α) (-s₁ * β) (s₂ * γ)
      (fun j ↦ ⟪x'.ofLp j, y.ofLp j⟫_ℝ)
      (fun j hj ↦ by
        simp only [RCLike.inner_apply, conj_trivial, y, threeBlockVec]
        rw [hx'_eq j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]; ring)
      (fun j hj ↦ by
        simp only [RCLike.inner_apply, conj_trivial, y, threeBlockVec]
        rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]; ring)
      (fun j hj ↦ by
        simp only [RCLike.inner_apply, conj_trivial, y, threeBlockVec]
        rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; ring)]
    dsimp [kr, k, γ]; rw [hs₁_eq, hs₂_eq]; field_simp [hs_pos.ne']; ring
  have hhess_pos := hhess y hy_inner
  have hhess_eq : (∑ i : Fin m, ∑ j : Fin m, obtuseLagrangeHess ν₀ x' l i j * y.ofLp i * y.ofLp j) =
      M₁₁ * α ^ 2 + 2 * M₁₂ * α * β + M₂₂ * β ^ 2 := by
    rw [obtuseLagrangeHess_quad_eq]
    have hdiag : (∑ j : Fin m, -2 * (Real.log ((x'.ofLp j) ^ 2) + 3 + l) * (y.ofLp j) ^ 2) =
        kr * h₀ * α ^ 2 + h₁ * β ^ 2 + h₂ * γ ^ 2 := by
      rw [sum_three_block hm3 (h₀ * α ^ 2) (h₁ * β ^ 2) (h₂ * γ ^ 2)
        (fun j ↦ -2 * (Real.log ((x'.ofLp j) ^ 2) + 3 + l) * (y.ofLp j) ^ 2)
        (fun j hj ↦ by
          dsimp [y, threeBlockVec, h₀]
          rw [hx'_eq j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h), neg_sq]
          linear_combination -2 * α ^ 2 * hlog0)
        (fun j hj ↦ by
          dsimp [y, threeBlockVec, h₁]
          rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h), neg_sq]
          linear_combination -2 * β ^ 2 * hlog1)
        (fun j hj ↦ by
          dsimp [y, threeBlockVec, h₂]
          rw [hx'_eq j, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          linear_combination -2 * γ ^ 2 * hlog2)]
      dsimp [kr, k]; ring
    have hysum : realCoordSum y = kr * α + β + γ := by
      rw [realCoordSum_eq, sum_three_block hm3 α β γ (fun j ↦ y.ofLp j)
        (fun j hj ↦ by simp [y, threeBlockVec, hj])
        (fun j hj ↦ by simp [y, threeBlockVec, hj])
        (fun j hj ↦ by simp [y, threeBlockVec, show ¬ j.1 < m - 2 by omega,
          show j.1 ≠ m - 2 by omega])]
    rw [hdiag, hysum]
    exact threeBlockVec_hessian_eq kr r s c ν₀ M₁₁ M₁₂ M₂₂ α β hs_pos.ne' hr_pos.ne' rfl rfl rfl
  linarith

/-- Corollary of Lemmas 2.4, 2.6, and 2.7 (`obtuse.tex:54-188`): for `m ≥ 2` and `ν₀ > 0`, any
unit-sphere local minimizer `x` of `obtuseObj ν₀` with no zero coordinate has two distinct
coordinate values and agrees up to permutation and negation with `(-s₀, ..., -s₀, s₂)` where
`0 < s₀`, `0 < s₂`, and `0 ≤ realCoordSum x'`. -/
theorem obtuse_localMin_no_zero_two_value_shape {m : ℕ} (hm : 2 ≤ m) {ν₀ : ℝ} (hν : 0 < ν₀)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card = 2 ∧
      ∃ (x' : EuclideanSpace ℝ (Fin m)) (s₀ s₂ : ℝ),
        IsUpToPermNeg x x' ∧ 0 ≤ realCoordSum x' ∧ 0 < s₀ ∧ 0 < s₂ ∧
        ∀ j : Fin m, x'.ofLp j = if j.1 = m - 1 then s₂ else -s₀ := by
  have hle3 := (obtuse_three_values hν.le hx hx_ne (Or.inl hmin)).1
  have hne3 : (Finset.univ.image fun j : Fin m ↦ x.ofLp j).card ≠ 3 := fun h3 ↦
    obtuse_no_three_values hν hx hx_ne hmin h3
  exact obtuse_localMin_no_zero_atMostTwo_shape hm hν hx hx_ne hmin (by omega)

end NoThreeValues

end Papers.arxiv_2606_14698

end

end
