module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Micu, Cornel Pintea, George C.
   Țurcaș, "High-level convexity for products of squared Euclidean distance functions",
   arXiv:2606.00316, https://arxiv.org/abs/2606.00316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00316.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Centre Product: Gradient, Hessian, Critical Set, and Hessian-Positive Region

This module formalizes Section 4 of `arXiv:2606.00316` for the two-centre product
`F_{p,q}(x) = ‖x - p‖² ‖x - q‖²`, in coordinates `c = (p + q)/2`, `u = (p - q)/2`, `y = x - c`:

* `Papers.arxiv_2606_00316.twoCentreProd_gradient` and
  `Papers.arxiv_2606_00316.twoCentreProd_hessianOperator`: explicit gradient and Hessian operator
  formulas for `F_{p,q}`.
* `Papers.arxiv_2606_00316.criticalSet_twoCentreProd`,
  `Papers.arxiv_2606_00316.twoCentreProd_left`,
  `Papers.arxiv_2606_00316.twoCentreProd_midpoint`, and
  `Papers.arxiv_2606_00316.twoCentreProd_right`: for `p ≠ q`, `C(F_{p,q}) = {p, c, q}` with
  critical values `0, ‖u‖⁴, 0`.
* `Papers.arxiv_2606_00316.mem_hessPosSet_twoCentreProd_iff` and
  `Papers.arxiv_2606_00316.det_hessianOperator_twoCentreProd`: for `n ≥ 2` and `p ≠ q`,
  `x ∈ Hess⁺(F_{p,q}) ↔ 0 < D(y)` and `det HF_{p,q}(x) = 4ⁿ (‖y‖² + ‖u‖²)^(n - 2) D(y)`.
* `Papers.arxiv_2606_00316.hessPosCompl_twoCentreProd_eq`,
  `Papers.arxiv_2606_00316.hessPosCompl_twoCentreProd_subset_closedBall`, and
  `Papers.arxiv_2606_00316.isCompact_hessPosCompl_twoCentreProd`: `K = {x | D(x - c) ≤ 0}` is
  compact and satisfies `K ⊆ closedBall c ‖u‖`.

## Source correspondence

* Section 4, Lemma:
  `hasGradientAt_twoCentreProd`, `twoCentreProd_gradient`, `twoCentreProd_hessianOperator`,
  `twoCentreProd_hessianOperator_apply`.
* Section 4, Proposition:
  `criticalSet_twoCentreProd`, `twoCentreProd_left`, `twoCentreProd_right`,
  `twoCentreProd_midpoint`.
* Section 4, Theorem:
  `mem_hessPosSet_twoCentreProd_iff`, `mem_hessPosSet_twoCentreProd_iff_lt`,
  `det_hessianOperator_twoCentreProd`.
* Section 4, Corollary:
  `hessPosCompl_twoCentreProd_eq`, `hessPosCompl_twoCentreProd_subset_closedBall`,
  `isCompact_hessPosCompl_twoCentreProd`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped EuclideanSpace Gradient InnerProductSpace

namespace Papers.arxiv_2606_00316

section TwoCentre

variable {n : ℕ}

/-- Explicit `HasGradientAt` formula for `twoCentreProd p q` at `x`. -/
theorem hasGradientAt_twoCentreProd (p q x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (twoCentreProd p q)
      ((4 * (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2)) • (x - midpointVec p q) -
        (8 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ) • halfDiffVec p q) x := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  have hfn : twoCentreProd p q =
      fun z ↦ (‖z - c‖ ^ 2 + ‖u‖ ^ 2) ^ 2 - 4 * ⟪z - c, u⟫_ℝ ^ 2 :=
    funext (twoCentreProd_normal_form p q)
  have hsub : HasFDerivAt (fun z ↦ z - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const c
  have hnsq : HasFDerivAt (fun z ↦ ‖z - c‖ ^ 2 + ‖u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    refine (hsub.norm_sq.add_const (‖u‖ ^ 2)).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
  have hterm1 : HasFDerivAt (fun z ↦ (‖z - c‖ ^ 2 + ‖u‖ ^ 2) ^ 2)
      ((4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • innerSL ℝ (x - c)) x := by
    have hpow := (hasDerivAt_pow 2 (‖x - c‖ ^ 2 + ‖u‖ ^ 2)).comp_hasFDerivAt x hnsq
    refine hpow.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
    ring
  have hin : HasFDerivAt (fun z ↦ ⟪z - c, u⟫_ℝ) (innerSL ℝ u) x := by
    have heq : (fun z ↦ ⟪z - c, u⟫_ℝ) = fun z ↦ innerSL ℝ u z - innerSL ℝ u c := by
      ext z
      simp [innerSL_apply_apply, real_inner_comm, inner_sub_left]
    rw [heq]
    exact (innerSL ℝ u).hasFDerivAt.sub_const (innerSL ℝ u c)
  have hterm2 : HasFDerivAt (fun z ↦ 4 * ⟪z - c, u⟫_ℝ ^ 2)
      ((8 * ⟪x - c, u⟫_ℝ) • innerSL ℝ u) x := by
    have hpow := ((hasDerivAt_pow 2 ⟪x - c, u⟫_ℝ).comp_hasFDerivAt x hin).const_mul 4
    refine hpow.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hfn]
  refine (hterm1.sub hterm2).congr_fderiv ?_
  ext v
  simp only [c, u, InnerProductSpace.toDual_apply_apply, sub_apply,
    smul_apply, innerSL_apply_apply, inner_sub_left,
    inner_smul_left, conj_trivial, smul_eq_mul]

/-- Explicit gradient formula for `twoCentreProd p q` (`lem:two-centre-hessian`). -/
theorem twoCentreProd_gradient (p q x : EuclideanSpace ℝ (Fin n)) :
    ∇ (twoCentreProd p q) x =
      (4 * (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2)) • (x - midpointVec p q) -
        (8 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ) • halfDiffVec p q :=
  (hasGradientAt_twoCentreProd p q x).gradient

/-- Explicit Hessian operator formula for `twoCentreProd p q` (`lem:two-centre-hessian`). -/
theorem twoCentreProd_hessianOperator (p q x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (twoCentreProd p q) x =
      (4 * (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        ((8 : ℝ) • innerSL ℝ (x - midpointVec p q)).smulRight
          (x - midpointVec p q) -
        ((8 : ℝ) • innerSL ℝ (halfDiffVec p q)).smulRight
          (halfDiffVec p q) := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  have hgrad_fun : ∇ (twoCentreProd p q) = fun z ↦
      (4 * (‖z - c‖ ^ 2 + ‖u‖ ^ 2)) • (z - c) - (8 * ⟪z - c, u⟫_ℝ) • u :=
    funext (twoCentreProd_gradient p q)
  have hsub : HasFDerivAt (fun z ↦ z - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const c
  have hnsq : HasFDerivAt (fun z ↦ 4 * (‖z - c‖ ^ 2 + ‖u‖ ^ 2))
      ((8 : ℝ) • innerSL ℝ (x - c)) x := by
    refine ((hsub.norm_sq.add_const (‖u‖ ^ 2)).const_mul 4).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
    ring
  have hterm1 : HasFDerivAt (fun z ↦ (4 * (‖z - c‖ ^ 2 + ‖u‖ ^ 2)) • (z - c))
      ((4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        ((8 : ℝ) • innerSL ℝ (x - c)).smulRight (x - c)) x :=
    hnsq.smul hsub
  have hin : HasFDerivAt (fun z ↦ 8 * ⟪z - c, u⟫_ℝ)
      ((8 : ℝ) • innerSL ℝ u) x := by
    have h0 : HasFDerivAt (fun z ↦ ⟪z - c, u⟫_ℝ) (innerSL ℝ u) x := by
      have heq : (fun z ↦ ⟪z - c, u⟫_ℝ) = fun z ↦ innerSL ℝ u z - innerSL ℝ u c := by
        ext z
        simp [innerSL_apply_apply, real_inner_comm, inner_sub_left]
      rw [heq]
      exact (innerSL ℝ u).hasFDerivAt.sub_const (innerSL ℝ u c)
    exact h0.const_mul 8
  have hterm2 : HasFDerivAt (fun z ↦ (8 * ⟪z - c, u⟫_ℝ) • u)
      (((8 : ℝ) • innerSL ℝ u).smulRight u) x :=
    hin.smul_const u
  rw [← TauCeti.fderiv_gradient, hgrad_fun]
  exact (hterm1.sub hterm2).fderiv

/-- Pointwise application of the Hessian operator of `twoCentreProd p q`. -/
theorem twoCentreProd_hessianOperator_apply (p q x v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (twoCentreProd p q) x v =
      (4 * (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2)) • v +
        (8 * ⟪x - midpointVec p q, v⟫_ℝ) • (x - midpointVec p q) -
        (8 * ⟪halfDiffVec p q, v⟫_ℝ) • halfDiffVec p q := by
  rw [twoCentreProd_hessianOperator]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]

/-- Value of `twoCentreProd p q` at the first centre `p`. -/
theorem twoCentreProd_left (p q : EuclideanSpace ℝ (Fin n)) : twoCentreProd p q p = 0 := by
  simp

/-- Value of `twoCentreProd p q` at the second centre `q`. -/
theorem twoCentreProd_right (p q : EuclideanSpace ℝ (Fin n)) : twoCentreProd p q q = 0 := by
  simp

/-- Value of `twoCentreProd p q` at the midpoint `c = (p + q)/2`. -/
theorem twoCentreProd_midpoint (p q : EuclideanSpace ℝ (Fin n)) :
    twoCentreProd p q (midpointVec p q) = ‖halfDiffVec p q‖ ^ 4 := by
  rw [twoCentreProd_normal_form]
  simp
  ring

/-- When `p ≠ q`, the critical set of `twoCentreProd p q` is exactly `{p, midpointVec p q, q}`. -/
theorem criticalSet_twoCentreProd {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    criticalSet (twoCentreProd p q) = {p, midpointVec p q, q} := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  have hu_ne : u ≠ 0 := halfDiffVec_ne_zero hpq
  have ha_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  ext x
  rw [mem_criticalSet_iff, twoCentreProd_gradient]
  change (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • (x - c) - (8 * ⟪x - c, u⟫_ℝ) • u = 0 ↔
    x ∈ ({p, c, q} : Set (EuclideanSpace ℝ (Fin n)))
  constructor
  · intro hgrad
    have heq : (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • (x - c) = (8 * ⟪x - c, u⟫_ℝ) • u :=
      sub_eq_zero.mp hgrad
    have hcoeff_pos : 0 < 4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2) := by positivity
    let t : ℝ := (8 * ⟪x - c, u⟫_ℝ) / (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2))
    have hy_eq : x - c = t • u := by
      have hdiv : (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2))⁻¹ •
          ((4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • (x - c)) =
          (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2))⁻¹ • ((8 * ⟪x - c, u⟫_ℝ) • u) :=
        congrArg _ heq
      rw [smul_smul, inv_mul_cancel₀ hcoeff_pos.ne', one_smul, smul_smul, inv_mul_eq_div] at hdiv
      exact hdiv
    have hsub_u : ((4 * (t ^ 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2)) * t - 8 * (t * ‖u‖ ^ 2)) • u = 0 := by
      have hleft : (4 * (‖x - c‖ ^ 2 + ‖u‖ ^ 2)) • (x - c) =
          (4 * (t ^ 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2) * t) • u := by
        rw [hy_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
      have hright : (8 * ⟪x - c, u⟫_ℝ) • u = (8 * (t * ‖u‖ ^ 2)) • u := by
        rw [hy_eq, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      rw [hleft, hright] at heq
      rw [sub_smul, heq, sub_self]
    have hscalar : 4 * (t ^ 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2) * t - 8 * (t * ‖u‖ ^ 2) = 0 :=
      (smul_eq_zero.mp hsub_u).resolve_right hu_ne
    have hfac : 4 * ‖u‖ ^ 2 * (t * (t ^ 2 - 1)) = 0 := by linarith
    have ht_zero : t * (t ^ 2 - 1) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (by positivity)
    rcases mul_eq_zero.mp ht_zero with ht0 | ht2
    · right; left
      rw [ht0, zero_smul, sub_eq_zero] at hy_eq
      exact hy_eq
    · have ht_cases : t = 1 ∨ t = -1 := by
        have : (t - 1) * (t + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linarith
        · right; linarith
      rcases ht_cases with ht1 | htm1
      · left
        rw [ht1, one_smul, sub_eq_iff_eq_add] at hy_eq
        rw [hy_eq, add_comm u c]
        exact midpointVec_add_halfDiffVec p q
      · right; right
        rw [htm1, neg_one_smul, sub_eq_iff_eq_add] at hy_eq
        rw [hy_eq, neg_add_eq_sub]
        exact midpointVec_sub_halfDiffVec p q
  · intro hmem
    rcases hmem with hxp | hxc | hxq
    · rw [hxp]
      have hpu : p - c = u := by
        rw [← midpointVec_add_halfDiffVec p q]
        dsimp [c, u]
        abel
      rw [hpu, real_inner_self_eq_norm_sq]
      rw [show (4 * (‖u‖ ^ 2 + ‖u‖ ^ 2)) • u - (8 * ‖u‖ ^ 2) • u =
          ((4 * (‖u‖ ^ 2 + ‖u‖ ^ 2)) - 8 * ‖u‖ ^ 2) • u by exact (sub_smul _ _ _).symm]
      simp [show 4 * (‖u‖ ^ 2 + ‖u‖ ^ 2) - 8 * ‖u‖ ^ 2 = 0 by ring]
    · rw [hxc]
      simp [c]
    · rw [hxq]
      have hqu : q - c = -u := by
        rw [← midpointVec_sub_halfDiffVec p q]
        dsimp [c, u]
        abel
      rw [hqu, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
      rw [show (4 * (‖u‖ ^ 2 + ‖u‖ ^ 2)) • (-u) - (8 * -‖u‖ ^ 2) • u =
          (-(4 * (‖u‖ ^ 2 + ‖u‖ ^ 2)) - 8 * -‖u‖ ^ 2) • u by
        rw [smul_neg, ← neg_smul, sub_smul]]
      rw [smul_eq_zero]
      left
      ring

private lemma exists_orthonormal_pair_of_two_le (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ e₀ e₁ : EuclideanSpace ℝ (Fin n), ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧
      u = ‖u‖ • e₀ ∧ ∃ s t : ℝ, y = s • e₀ + t • e₁ := by
  have ha_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e₀ : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ ha_pos.ne']
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hu_eq : u = ‖u‖ • e₀ := by simp [e₀, smul_smul, mul_inv_cancel₀ ha_pos.ne']
  let s : ℝ := ⟪y, e₀⟫_ℝ
  let y_perp : EuclideanSpace ℝ (Fin n) := y - s • e₀
  have hy_perp_orth : ⟪e₀, y_perp⟫_ℝ = 0 := by
    dsimp [y_perp, s]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one,
      real_inner_comm, sub_self]
  by_cases hyp : y_perp = 0
  · let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {e₀}
    have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton he₀_ne
    have hK_orth_add : Module.finrank ℝ K + Module.finrank ℝ Kᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := K.finrank_add_finrank_orthogonal
    have hK_orth_pos : 0 < Module.finrank ℝ Kᗮ := by
      rw [hK_dim, finrank_euclideanSpace_fin] at hK_orth_add
      omega
    have hK_orth_ne : Kᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hK_orth_pos
      exact lt_irrefl 0 hK_orth_pos
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth_ne
    let e₁ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hnw_pos.ne']
    have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
      have hw0 : ⟪e₀, w⟫_ℝ = 0 := (Submodule.mem_orthogonal K w).mp hw_mem e₀
        (Submodule.subset_span (Set.mem_singleton e₀))
      simp [e₁, inner_smul_right, hw0]
    have hy_eq : y = s • e₀ + (0 : ℝ) • e₁ := by
      have h0 : y - s • e₀ = 0 := hyp
      rw [sub_eq_zero.mp h0, zero_smul, add_zero]
    exact ⟨e₀, e₁, he₀_norm, he₁_norm, he₀₁, hu_eq, s, 0, hy_eq⟩
  · let t : ℝ := ‖y_perp‖
    have ht_pos : 0 < t := norm_pos_iff.mpr hyp
    let e₁ : EuclideanSpace ℝ (Fin n) := t⁻¹ • y_perp
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, t, inv_mul_cancel₀ ht_pos.ne']
    have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
      simp [e₁, inner_smul_right, hy_perp_orth]
    have hy_eq : y = s • e₀ + t • e₁ := by
      have ht_e1 : t • e₁ = y_perp := by simp [e₁, smul_smul, mul_inv_cancel₀ ht_pos.ne']
      rw [ht_e1]
      dsimp [y_perp]
      abel
    exact ⟨e₀, e₁, he₀_norm, he₁_norm, he₀₁, hu_eq, s, t, hy_eq⟩

/-- Hessian quadratic form identity in an adapted orthonormal pair `(e₀, e₁)`. -/
private lemma twoCentre_hess_quad_form {p q x : EuclideanSpace ℝ (Fin n)}
    {e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℝ = 0)
    (hu : halfDiffVec p q = ‖halfDiffVec p q‖ • e₀) {s t : ℝ}
    (hy : x - midpointVec p q = s • e₀ + t • e₁) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator (twoCentreProd p q) x v, v⟫_ℝ =
      4 * (s ^ 2 + t ^ 2 + ‖halfDiffVec p q‖ ^ 2) *
          ‖v - ⟪v, e₀⟫_ℝ • e₀ - ⟪v, e₁⟫_ℝ • e₁‖ ^ 2 +
        4 * ((3 * s ^ 2 + t ^ 2 - ‖halfDiffVec p q‖ ^ 2) * ⟪v, e₀⟫_ℝ ^ 2 +
          4 * s * t * ⟪v, e₀⟫_ℝ * ⟪v, e₁⟫_ℝ +
          (s ^ 2 + 3 * t ^ 2 + ‖halfDiffVec p q‖ ^ 2) * ⟪v, e₁⟫_ℝ ^ 2) := by
  set a := ‖halfDiffVec p q‖
  set c₀ := ⟪v, e₀⟫_ℝ
  set c₁ := ⟪v, e₁⟫_ℝ
  set w := v - c₀ • e₀ - c₁ • e₁
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀₁
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have hw₀ : ⟪w, e₀⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, conj_trivial, he₀_sq, he₁₀]
    ring
  have hw₁ : ⟪w, e₁⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_smul_left, conj_trivial, he₀₁, he₁_sq]
    ring
  have hv_norm : ‖v‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 + ‖w‖ ^ 2 := by
    have hv_eq : v = w + c₀ • e₀ + c₁ • e₁ := by simp only [w]; abel
    conv_lhs => rw [hv_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      hw₀, hw₁, show ⟪e₀, w⟫_ℝ = 0 by rw [real_inner_comm]; exact hw₀,
      show ⟪e₁, w⟫_ℝ = 0 by rw [real_inner_comm]; exact hw₁,
      he₀₁, he₁₀, he₀_sq, he₁_sq, real_inner_self_eq_norm_sq]
    ring
  have hy_norm : ‖x - midpointVec p q‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [hy, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      he₀₁]
    ring
  have he₀v : ⟪e₀, v⟫_ℝ = c₀ := real_inner_comm v e₀
  have he₁v : ⟪e₁, v⟫_ℝ = c₁ := real_inner_comm v e₁
  have hyv : ⟪x - midpointVec p q, v⟫_ℝ = s * c₀ + t * c₁ := by
    rw [hy, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, he₀v,
      he₁v]
  have huv : ⟪halfDiffVec p q, v⟫_ℝ = a * c₀ := by
    rw [hu, inner_smul_left, conj_trivial, he₀v]
  rw [twoCentreProd_hessianOperator_apply, inner_sub_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
    real_inner_self_eq_norm_sq, hv_norm, hy_norm, hyv, huv]
  ring

/-- **Hessian-positive region of the two-centre product** (`thm:two-centre-hess-region`): for
`n ≥ 2` and `p ≠ q`, `x ∈ Hess⁺(F_{p,q})` if and only if `D(x - c) > 0`. -/
theorem mem_hessPosSet_twoCentreProd_iff (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ hessPosSet (twoCentreProd p q) ↔
      0 < twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  let y := x - c
  let a := ‖u‖
  have hu_ne : u ≠ 0 := halfDiffVec_ne_zero hpq
  have ha_pos : 0 < a := norm_pos_iff.mpr hu_ne
  obtain ⟨e₀, e₁, he₀, he₁, he₀₁, hu_eq, s, t, hy_eq⟩ :=
    exists_orthonormal_pair_of_two_le hn hu_ne y
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀₁
  have hy_norm : ‖y‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [hy_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      he₀₁]
    ring
  have hyu : ⟪y, u⟫_ℝ = a * s := by
    rw [hy_eq, hu_eq]
    simp only [inner_add_left, inner_smul_left, inner_smul_right, conj_trivial, he₀_sq, he₁₀]
    ring
  have hD_eq : twoCentreDisc u y =
      (3 * s ^ 2 + t ^ 2 - a ^ 2) * (s ^ 2 + 3 * t ^ 2 + a ^ 2) - 4 * s ^ 2 * t ^ 2 := by
    rw [twoCentreDisc_def, show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring,
      show a ^ 4 = (a ^ 2) ^ 2 by ring, hy_norm, hyu]
    change 3 * (s ^ 2 + t ^ 2) ^ 2 + 4 * (a * s) ^ 2 - 2 * a ^ 2 * (s ^ 2 + t ^ 2) -
        (a ^ 2) ^ 2 =
      (3 * s ^ 2 + t ^ 2 - a ^ 2) * (s ^ 2 + 3 * t ^ 2 + a ^ 2) - 4 * s ^ 2 * t ^ 2
    ring
  rw [mem_hessPosSet_iff]
  have hself : IsSelfAdjoint (TauCeti.hessianOperator (twoCentreProd p q) x) :=
    (contDiff_twoCentreProd p q).contDiffAt.isSelfAdjoint_hessianOperator
  rw [and_iff_right hself]
  let A₁₁ : ℝ := s ^ 2 + 3 * t ^ 2 + a ^ 2
  have hA₁₁_pos : 0 < A₁₁ := by positivity
  constructor
  · intro hpos
    let v : EuclideanSpace ℝ (Fin n) := A₁₁ • e₀ - (2 * s * t) • e₁
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hinner0 : ⟪v, e₀⟫_ℝ = 0 := by rw [hv0, inner_zero_left]
      rw [show v = A₁₁ • e₀ - (2 * s * t) • e₁ from rfl, inner_sub_left, inner_smul_left,
        inner_smul_left, conj_trivial, conj_trivial, he₀_sq, he₁₀] at hinner0
      linarith
    have hpos_v : 0 < ⟪TauCeti.hessianOperator (twoCentreProd p q) x v, v⟫_ℝ := hpos v hv_ne
    have hquad := twoCentre_hess_quad_form he₀ he₁ he₀₁ hu_eq hy_eq v
    have hc₀ : ⟪v, e₀⟫_ℝ = A₁₁ := by
      rw [show v = A₁₁ • e₀ - (2 * s * t) • e₁ from rfl, inner_sub_left, inner_smul_left,
        inner_smul_left, conj_trivial, conj_trivial, he₀_sq, he₁₀]
      ring
    have hc₁ : ⟪v, e₁⟫_ℝ = -(2 * s * t) := by
      rw [show v = A₁₁ • e₀ - (2 * s * t) • e₁ from rfl, inner_sub_left, inner_smul_left,
        inner_smul_left, conj_trivial, conj_trivial, he₀₁, he₁_sq]
      ring
    have hw_zero : v - A₁₁ • e₀ - (-(2 * s * t)) • e₁ = 0 := by
      dsimp [v]
      module
    rw [hc₀, hc₁, hw_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hquad
    have hquad_val :
        4 * ((3 * s ^ 2 + t ^ 2 - ‖u‖ ^ 2) * A₁₁ ^ 2 + 4 * s * t * A₁₁ * -(2 * s * t) +
          (s ^ 2 + 3 * t ^ 2 + ‖u‖ ^ 2) * (-(2 * s * t)) ^ 2) =
        4 * A₁₁ * twoCentreDisc u y := by
      rw [hD_eq]
      dsimp [A₁₁, a]
      ring
    rw [show halfDiffVec p q = u from rfl, hquad_val] at hquad
    rw [hquad] at hpos_v
    nlinarith
  · intro hD_pos v hv
    have hquad := twoCentre_hess_quad_form he₀ he₁ he₀₁ hu_eq hy_eq v
    set c₀ : ℝ := ⟪v, e₀⟫_ℝ
    set c₁ : ℝ := ⟪v, e₁⟫_ℝ
    set w : EuclideanSpace ℝ (Fin n) := v - c₀ • e₀ - c₁ • e₁
    have hsq_id : A₁₁ * ((3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
        (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2) =
        (A₁₁ * c₁ + 2 * s * t * c₀) ^ 2 + twoCentreDisc u y * c₀ ^ 2 := by
      rw [hD_eq]
      dsimp [A₁₁]
      ring
    have hQ_nn : 0 ≤ (3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
        (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2 := by
      have hprod_nn : 0 ≤ A₁₁ * ((3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
          (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2) := by
        rw [hsq_id]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hD_pos.le (sq_nonneg c₀))
      exact nonneg_of_mul_nonneg_right hprod_nn hA₁₁_pos
    have hw_nn : 0 ≤ 4 * (s ^ 2 + t ^ 2 + a ^ 2) * ‖w‖ ^ 2 := by positivity
    change ⟪TauCeti.hessianOperator (twoCentreProd p q) x v, v⟫_ℝ =
      4 * (s ^ 2 + t ^ 2 + a ^ 2) * ‖w‖ ^ 2 +
        4 * ((3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
          (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2) at hquad
    rw [hquad]
    by_cases hw0 : w = 0
    · have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
        by_contra hc_both
        push Not at hc_both
        apply hv
        have hv_eq : v = w + c₀ • e₀ + c₁ • e₁ := by simp only [w]; abel
        rw [hv_eq, hw0, hc_both.1, hc_both.2, zero_smul, zero_smul, add_zero, add_zero]
      rcases hc_ne with hc₀ | hc₁
      · have hprod_pos : 0 < A₁₁ * ((3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
            (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2) := by
          rw [hsq_id]
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD_pos (sq_pos_of_ne_zero hc₀))
        have hQ_pos : 0 < (3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
            (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2 :=
          pos_of_mul_pos_right hprod_pos hA₁₁_pos.le
        linarith
      · by_cases hc₀ : c₀ = 0
        · have hQ_val : (3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
              (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2 = A₁₁ * c₁ ^ 2 := by
            rw [hc₀]
            dsimp [A₁₁]
            ring
          have hQ_pos : 0 < A₁₁ * c₁ ^ 2 := mul_pos hA₁₁_pos (sq_pos_of_ne_zero hc₁)
          rw [hQ_val]
          linarith
        · have hprod_pos : 0 < A₁₁ * ((3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
              (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2) := by
            rw [hsq_id]
            exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD_pos (sq_pos_of_ne_zero hc₀))
          have hQ_pos : 0 < (3 * s ^ 2 + t ^ 2 - a ^ 2) * c₀ ^ 2 + 4 * s * t * c₀ * c₁ +
              (s ^ 2 + 3 * t ^ 2 + a ^ 2) * c₁ ^ 2 :=
            pos_of_mul_pos_right hprod_pos hA₁₁_pos.le
          linarith
    · have hw_pos : 0 < 4 * (s ^ 2 + t ^ 2 + a ^ 2) * ‖w‖ ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hw0))
      linarith

/-- Inequality form of `mem_hessPosSet_twoCentreProd_iff` matching the paper display. -/
theorem mem_hessPosSet_twoCentreProd_iff_lt (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ hessPosSet (twoCentreProd p q) ↔
      ‖halfDiffVec p q‖ ^ 4 <
        3 * ‖x - midpointVec p q‖ ^ 4 + 4 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ ^ 2 -
          2 * ‖halfDiffVec p q‖ ^ 2 * ‖x - midpointVec p q‖ ^ 2 := by
  rw [mem_hessPosSet_twoCentreProd_iff hn hpq x, twoCentreDisc_def]
  constructor <;> intro h <;> linarith

/-- Explicit determinant identity `det HF_{p,q}(x) = 4ⁿ (‖y‖² + a²)^(n - 2) D(y)`
(`thm:two-centre-hess-region`). -/
theorem det_hessianOperator_twoCentreProd (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.hessianOperator (twoCentreProd p q) x).det =
      4 ^ n * (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2) ^ (n - 2) *
        twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  let y := x - c
  let a := ‖u‖
  have hu_ne : u ≠ 0 := halfDiffVec_ne_zero hpq
  obtain ⟨e₀, e₁, he₀, he₁, he₀₁, hu_eq, s, t, hy_eq⟩ :=
    exists_orthonormal_pair_of_two_le hn hu_ne y
  let ι := Fin 2 ⊕ Fin (n - 2)
  let v₀ : ι → EuclideanSpace ℝ (Fin n) := Sum.elim ![e₀, e₁] 0
  let s₀ : Set ι := Set.range Sum.inl
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀₁
  have hv₀_orth : Orthonormal ℝ (s₀.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a₁, i, rfl⟩ ⟨a₂, j, rfl⟩
    have h01 : (Sum.inl (0 : Fin 2) : ι) ≠ Sum.inl 1 := fun h ↦
      absurd (congrArg Fin.val (Sum.inl.inj h)) (by norm_num)
    have h10 : (Sum.inl (1 : Fin 2) : ι) ≠ Sum.inl 0 := h01.symm
    fin_cases i <;> fin_cases j <;>
      simp [s₀, v₀, he₀, he₁, he₀₁, he₁₀, h01, h10]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card ι := by
    rw [finrank_euclideanSpace_fin]
    simp [ι]
    omega
  obtain ⟨b, hb⟩ := hv₀_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀ : b (Sum.inl 0) = e₀ := hb (Sum.inl 0) ⟨0, rfl⟩
  have hb₁ : b (Sum.inl 1) = e₁ := hb (Sum.inl 1) ⟨1, rfl⟩
  have hb_orth₀ : ∀ k : Fin (n - 2), ⟪e₀, b (Sum.inr k)⟫_ℝ = 0 := fun k ↦ by
    rw [← hb₀]
    exact b.orthonormal.inner_eq_zero (by simp)
  have hb_orth₁ : ∀ k : Fin (n - 2), ⟪e₁, b (Sum.inr k)⟫_ℝ = 0 := fun k ↦ by
    rw [← hb₁]
    exact b.orthonormal.inner_eq_zero (by simp)
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have hy_norm : ‖y‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [hy_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      he₀₁]
    ring
  have hyu : ⟪y, u⟫_ℝ = a * s := by
    rw [hy_eq, hu_eq]
    simp only [inner_add_left, inner_smul_left, inner_smul_right, conj_trivial, he₀_sq, he₁₀]
    ring
  have hentry : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (twoCentreProd p q)) x z₂ z₁ =
        4 * (‖y‖ ^ 2 + a ^ 2) * ⟪z₂, z₁⟫_ℝ + 8 * ⟪y, z₂⟫_ℝ * ⟪y, z₁⟫_ℝ -
          8 * ⟪u, z₂⟫_ℝ * ⟪u, z₁⟫_ℝ := fun z₁ z₂ ↦ by
    rw [← TauCeti.inner_hessianOperator_left, twoCentreProd_hessianOperator_apply,
      inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, conj_trivial]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 4 * (3 * s ^ 2 + t ^ 2 - a ^ 2) else 8 * s * t)
    else (if j = 0 then 8 * s * t else 4 * (s ^ 2 + 3 * t ^ 2 + a ^ 2))
  let D : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ :=
    (4 * (‖y‖ ^ 2 + a ^ 2)) • (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ)
  have hM_eq :
      (Matrix.of fun i j : ι ↦ fderiv ℝ (fderiv ℝ (twoCentreProd p q)) x (b j) (b i)) =
        Matrix.fromBlocks A 0 0 D := by
    ext (i | i) (j | j)
    · rw [Matrix.of_apply, hentry, Matrix.fromBlocks_apply₁₁]
      have hy0 : ⟪y, e₀⟫_ℝ = s := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          he₀_sq, he₁₀]
        ring
      have hy1 : ⟪y, e₁⟫_ℝ = t := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          he₀₁, he₁_sq]
        ring
      have hu0 : ⟪u, e₀⟫_ℝ = a := by
        rw [hu_eq, inner_smul_left, conj_trivial, he₀_sq, mul_one]
      have hu1 : ⟪u, e₁⟫_ℝ = 0 := by
        rw [hu_eq, inner_smul_left, conj_trivial, he₀₁, mul_zero]
      fin_cases i <;> fin_cases j <;>
        simp [A, hb₀, hb₁, hy0, hy1, hu0, hu1, hy_norm, he₀, he₁, he₀₁, he₁₀] <;> ring
    · rw [Matrix.of_apply, hentry, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hy_inr : ⟪y, b (Sum.inr j)⟫_ℝ = 0 := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hb_orth₀ j, hb_orth₁ j]
        ring
      have hu_inr : ⟪u, b (Sum.inr j)⟫_ℝ = 0 := by
        rw [hu_eq, inner_smul_left, conj_trivial, hb_orth₀ j, mul_zero]
      have hb_ij : ⟪b (Sum.inr j), b (Sum.inl i)⟫_ℝ = 0 :=
        b.orthonormal.inner_eq_zero (by simp)
      rw [hy_inr, hu_inr, hb_ij]
      ring
    · rw [Matrix.of_apply, hentry, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hy_inr : ⟪y, b (Sum.inr i)⟫_ℝ = 0 := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hb_orth₀ i, hb_orth₁ i]
        ring
      have hu_inr : ⟪u, b (Sum.inr i)⟫_ℝ = 0 := by
        rw [hu_eq, inner_smul_left, conj_trivial, hb_orth₀ i, mul_zero]
      have hb_ji : ⟪b (Sum.inl j), b (Sum.inr i)⟫_ℝ = 0 :=
        b.orthonormal.inner_eq_zero (by simp)
      rw [hy_inr, hu_inr, hb_ji]
      ring
    · rw [Matrix.of_apply, hentry, Matrix.fromBlocks_apply₂₂]
      have hy_i : ⟪y, b (Sum.inr i)⟫_ℝ = 0 := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hb_orth₀ i, hb_orth₁ i]
        ring
      have hy_j : ⟪y, b (Sum.inr j)⟫_ℝ = 0 := by
        rw [hy_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hb_orth₀ j, hb_orth₁ j]
        ring
      have hu_i : ⟪u, b (Sum.inr i)⟫_ℝ = 0 := by
        rw [hu_eq, inner_smul_left, conj_trivial, hb_orth₀ i, mul_zero]
      have hu_j : ⟪u, b (Sum.inr j)⟫_ℝ = 0 := by
        rw [hu_eq, inner_smul_left, conj_trivial, hb_orth₀ j, mul_zero]
      rw [hy_i, hy_j, hu_i, hu_j]
      by_cases hij : j = i
      · subst hij
        have hb_diag : ⟪b (Sum.inr j), b (Sum.inr j)⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 (Sum.inr j), one_pow]
        rw [hb_diag]
        simp [D]
      · have hb_off : ⟪b (Sum.inr j), b (Sum.inr i)⟫_ℝ = 0 :=
          b.orthonormal.inner_eq_zero (fun h ↦ hij (Sum.inr.inj h))
        rw [hb_off]
        simp [D, Ne.symm hij]
  rw [b.det_hessianOperator, hM_eq, Matrix.det_fromBlocks_zero₂₁]
  have hdetA : A.det = 16 * twoCentreDisc u y := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.of_apply, ↓reduceIte, one_ne_zero, twoCentreDisc_def,
      show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, hy_norm, hyu]
    change (4 * (3 * s ^ 2 + t ^ 2 - a ^ 2)) * (4 * (s ^ 2 + 3 * t ^ 2 + a ^ 2)) -
        (8 * s * t) * (8 * s * t) =
      16 * (3 * (s ^ 2 + t ^ 2) ^ 2 + 4 * (a * s) ^ 2 - 2 * a ^ 2 * (s ^ 2 + t ^ 2) - a ^ 4)
    ring
  have hdetD : D.det = (4 * (‖y‖ ^ 2 + a ^ 2)) ^ (n - 2) := by
    simp [D]
  rw [hdetA, hdetD, mul_pow, show (16 : ℝ) = 4 ^ 2 by norm_num]
  have hpow : (4 : ℝ) ^ 2 * (4 : ℝ) ^ (n - 2) = 4 ^ n := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  calc (4 : ℝ) ^ 2 * twoCentreDisc u y * ((4 : ℝ) ^ (n - 2) * (‖y‖ ^ 2 + a ^ 2) ^ (n - 2))
      = ((4 : ℝ) ^ 2 * (4 : ℝ) ^ (n - 2)) * (‖y‖ ^ 2 + a ^ 2) ^ (n - 2) * twoCentreDisc u y := by
        ring
    _ = 4 ^ n * (‖y‖ ^ 2 + a ^ 2) ^ (n - 2) * twoCentreDisc u y := by rw [hpow]

/-- Explicit characterization of the Hessian-positive complement `K = {x | D(x - c) ≤ 0}`
(`cor:two-centre-complement-bound`). -/
theorem hessPosCompl_twoCentreProd_eq (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    hessPosCompl (twoCentreProd p q) =
      {x | twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) ≤ 0} := by
  ext x
  rw [mem_hessPosCompl_iff, mem_hessPosSet_twoCentreProd_iff hn hpq x]
  exact not_lt

/-- Containment `K ⊆ closedBall c ‖u‖` (`cor:two-centre-complement-bound`). -/
theorem hessPosCompl_twoCentreProd_subset_closedBall (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    hessPosCompl (twoCentreProd p q) ⊆ Metric.closedBall (midpointVec p q) ‖halfDiffVec p q‖ := by
  intro x hx
  rw [hessPosCompl_twoCentreProd_eq hn hpq] at hx
  have hD : twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) ≤ 0 := hx
  rw [twoCentreDisc_def] at hD
  set r := ‖x - midpointVec p q‖
  set a := ‖halfDiffVec p q‖
  have ha_pos : 0 < a := norm_pos_iff.mpr (halfDiffVec_ne_zero hpq)
  have hr_sq : r ^ 2 ≤ a ^ 2 := by
    have h1 : 3 * r ^ 4 - 2 * a ^ 2 * r ^ 2 - a ^ 4 ≤ 0 := by
      have hsq : 0 ≤ 4 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ ^ 2 := by positivity
      linarith
    have hfac : (3 * r ^ 2 + a ^ 2) * (r ^ 2 - a ^ 2) ≤ 0 := by linarith
    have hpos_f : 0 < 3 * r ^ 2 + a ^ 2 := by positivity
    nlinarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (x - midpointVec p q)]

/-- Compactness of the Hessian-positive complement of `twoCentreProd p q`
(`cor:two-centre-complement-bound`). -/
theorem isCompact_hessPosCompl_twoCentreProd (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    IsCompact (hessPosCompl (twoCentreProd p q)) :=
  isCompact_hessPosCompl_of_isBounded (contDiff_twoCentreProd p q)
    (Metric.isBounded_closedBall.subset (hessPosCompl_twoCentreProd_subset_closedBall hn hpq))

end TwoCentre

end Papers.arxiv_2606_00316

end
