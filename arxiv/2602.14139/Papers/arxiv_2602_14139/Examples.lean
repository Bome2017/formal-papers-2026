/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Subgradient Gliding Method for Nonsmooth Convex Optimization", arXiv:2602.14139,
   https://arxiv.org/abs/2602.14139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14139.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Differentiability

/-!
# Illustrative Boundary-Subdifferential and Non-Lipschitz Examples (Examples 1–3)

Formalizes Examples 1–3 (`\label{e1}`, lines 293–312) of
Zhu–Zhang–Xia (*Subgradient Gliding Method for Nonsmooth Convex Optimization*,
`arXiv:2602.14139`), together with the Example 1 gradient formula (lines 342–348), Example 3
strong convexity (lines 432–447), and Example 2 non-Lipschitz sublevel-set and gradient-norm
properties (lines 1200–1211, 1500–1504) of `Subgradient_Gliding.tex`.
All results are proved under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open BigOperators Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2602_14139

/-! ### 0. Shared interior-gradient and subdifferential helpers -/

section SubdiffGradientHelpers

private lemma tendsto_slope_of_hasGradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {grad x v : H} (hg : HasGradientAt f grad x) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) (𝓝 ⟪grad, v⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪grad, v⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (by simpa using hg.hasFDerivAt :
        HasFDerivAt f (InnerProductSpace.toDual ℝ H grad) (x + (0 : ℝ) • v)).comp_hasDerivAt
        0 hline
  simpa [slope, sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
    hcomp.tendsto_slope_zero_right

private lemma mem_subdiffOn_of_convexOn_of_hasGradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Set H} {f : H → ℝ} (hf : ConvexOn ℝ X f) {x grad : H} (hx : x ∈ X)
    (hg : HasGradientAt f grad x) : grad ∈ Optimization.subdiffOn X f x := by
  refine (Optimization.mem_subdiffOn_iff hx).mpr fun y hy ↦ ?_
  have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f (x + t • (y - x)) - f x) / t ≤ f y - f x := fun t ht ↦ by
    have hc := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
    simp only [smul_eq_mul] at hc; rw [div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto (tendsto_slope_of_hasGradientAt (v := y - x) hg)
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbd)]

private lemma subdiffOn_eq_singleton_of_convexOn_of_mem_interior_of_hasGradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Set H} {f : H → ℝ} (hf : ConvexOn ℝ X f) {x grad : H} (hx : x ∈ interior X)
    (hg : HasGradientAt f grad x) : Optimization.subdiffOn X f x = {grad} := by
  ext g; simp only [Set.mem_singleton_iff]
  refine ⟨fun hg' ↦ ?_, fun h ↦ h ▸ mem_subdiffOn_of_convexOn_of_hasGradientAt hf
    (interior_subset hx) hg⟩
  have hle : ∀ v : H, ⟪g, v⟫_ℝ ≤ ⟪grad, v⟫_ℝ := fun v ↦ by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ X := nhdsWithin_le_nhds <|
      ((by fun_prop : Continuous fun t : ℝ ↦ x + t • v).continuousAt).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (by simpa using hx))
    refine ge_of_tendsto (tendsto_slope_of_hasGradientAt (v := v) hg) ?_
    filter_upwards [hmem, self_mem_nhdsWithin] with t htx (ht0 : 0 < t)
    have hsub := (Optimization.mem_subdiffOn_iff (interior_subset hx)).mp hg' (x + t • v) htx
    rw [add_sub_cancel_left, real_inner_smul_right] at hsub; rw [le_div_iff₀ ht0]; linarith
  have h1 := hle (g - grad); have h2 := hle (-(g - grad))
  rw [inner_neg_right, inner_neg_right] at h2
  have hz : ⟪g - grad, g - grad⟫_ℝ = 0 := by rw [inner_sub_left]; linarith
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz

private lemma add_sub_single_mem_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε : 0 < ε) (i : Fin n) :
    x + (ε / 2) • PiLp.single 2 i 1 ∈ Metric.ball x ε ∧
      x - (ε / 2) • PiLp.single 2 i 1 ∈ Metric.ball x ε := by
  have hhalf : ε / 2 < ε := half_lt_self hε
  refine ⟨?_, ?_⟩ <;> simpa [Metric.mem_ball, dist_eq_norm, norm_smul, PiLp.norm_single,
    Real.norm_of_nonneg (half_pos hε).le]

private lemma hasFDerivAt_coord (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt

end SubdiffGradientHelpers

/-! ### 1. Example 1: Negative square-root objective on an ellipsoid -/

section Example1

/-- Ellipsoidal feasible set `{x | k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 ≤ r}` for Example 1. -/
def example1Set (r k₁ k₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 ≤ r}
theorem example1Set_def (r k₁ k₂ : ℝ) :
    example1Set r k₁ k₂ = {x | k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 ≤ r} := by rfl
@[simp, grind =] theorem mem_example1Set_iff {r k₁ k₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example1Set r k₁ k₂ ↔ k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 ≤ r := by exact Iff.rfl

/-- Objective function `x ↦ -√(r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2)` for Example 1. -/
def example1Fun (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2)
theorem example1Fun_def (r k₁ k₂ : ℝ) :
    example1Fun r k₁ k₂ = fun x ↦ -Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2) := by rfl
@[simp, grind =] theorem example1Fun_apply (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1Fun r k₁ k₂ x = -Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2) := by rfl

/-- Interior gradient `(k₁ x₀ / √(r - k₁ x₀² - k₂ x₁²), k₂ x₁ / √(r - k₁ x₀² - k₂ x₁²))`. -/
def example1Grad (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![k₁ * x 0 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2),
      k₂ * x 1 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2)]
theorem example1Grad_def (r k₁ k₂ : ℝ) : example1Grad r k₁ k₂ = fun x ↦ WithLp.toLp 2
    ![k₁ * x 0 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2),
      k₂ * x 1 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2)] := by rfl
@[simp, grind =] theorem example1Grad_apply (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1Grad r k₁ k₂ x = WithLp.toLp 2
      ![k₁ * x 0 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2),
        k₂ * x 1 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2)] := by rfl
theorem example1Grad_apply_zero (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1Grad r k₁ k₂ x 0 = k₁ * x 0 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2) := by rfl
theorem example1Grad_apply_one (r k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1Grad r k₁ k₂ x 1 = k₂ * x 1 / Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2) := by rfl

theorem zero_mem_example1Set {r k₁ k₂ : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ example1Set r k₁ k₂ := by simpa [mem_example1Set_iff] using hr

private lemma quad_convex_ineq {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (x y : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    k₁ * (a • x + b • y) 0 ^ 2 + k₂ * (a • x + b • y) 1 ^ 2 ≤
      a * (k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2) + b * (k₁ * y 0 ^ 2 + k₂ * y 1 ^ 2) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), hab]
  have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1), hab]
  nlinarith

theorem example1Set_convex {r k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    Convex ℝ (example1Set r k₁ k₂) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_example1Set_iff] at hx hy ⊢
  nlinarith [quad_convex_ineq hk₁ hk₂ x y ha hb hab, show a * r + b * r = r by
    rw [← add_mul, hab, one_mul]]

theorem example1Set_isClosed (r k₁ k₂ : ℝ) : IsClosed (example1Set r k₁ k₂) :=
  isClosed_le ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))) continuous_const

theorem example1Set_subset_closedBall {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    example1Set r k₁ k₂ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (max (Real.sqrt (r / k₁)) (Real.sqrt (r / k₂))) := by
  intro x hx; rw [mem_example1Set_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hm : min k₁ k₂ * ‖x‖ ^ 2 ≤ r := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left k₁ k₂) (sq_nonneg (x 0)),
      mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) (sq_nonneg (x 1))]
  refine (Real.le_sqrt_of_sq_le ((le_div_iff₀' (lt_min hk₁ hk₂)).mpr hm)).trans ?_
  exact (le_total k₁ k₂).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

theorem example1Set_subset_closedBall_of_le {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂) :
    example1Set r k₁ k₂ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (r / k₁)) := by
  intro x hx; rw [mem_example1Set_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hm : k₁ * ‖x‖ ^ 2 ≤ r := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 1)]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hk₁).mpr hm)

theorem example1Set_isCompact {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsCompact (example1Set r k₁ k₂) :=
  (isCompact_closedBall _ _).of_isClosed_subset (example1Set_isClosed r k₁ k₂)
    (example1Set_subset_closedBall hk₁ hk₂)

theorem mem_interior_example1Set_iff {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (example1Set r k₁ k₂) ↔ k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 < r := by
  constructor
  · intro hx; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    refine (lt_or_eq_of_le (mem_example1Set_iff.mp (interior_subset hx))).resolve_right fun heq ↦ ?_
    obtain ⟨hb1, hb2⟩ := add_sub_single_mem_ball x hε 0
    have h1 := mem_example1Set_iff.mp (hball hb1); have h2 := mem_example1Set_iff.mp (hball hb2)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one, Fin.isValue, Fin.reduceEq, mul_zero, add_zero, sub_zero] at h1 h2
    nlinarith [sq_pos_of_pos (half_pos hε)]
  · intro hx
    exact (isOpen_lt ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2)))
      continuous_const).subset_interior_iff.mpr
      (fun _ hz ↦ mem_example1Set_iff.mpr (le_of_lt hz)) hx

theorem zero_mem_interior_example1Set {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (example1Set r k₁ k₂) := by
  rw [mem_interior_example1Set_iff hk₁]; simpa using hr

theorem example1Fun_convexOn {r k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    ConvexOn ℝ (example1Set r k₁ k₂) (example1Fun r k₁ k₂) := by
  refine ⟨example1Set_convex hk₁ hk₂, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [mem_example1Set_iff] at hx hy; simp only [example1Fun_apply, smul_eq_mul]
  set A := r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2; set B := r - k₁ * y 0 ^ 2 - k₂ * y 1 ^ 2
  have hC : a * A + b * B ≤ r - k₁ * (a • x + b • y) 0 ^ 2 - k₂ * (a • x + b • y) 1 ^ 2 := by
    have h1 : a * A + b * B = r - (a * (k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2) +
        b * (k₁ * y 0 ^ 2 + k₂ * y 1 ^ 2)) := by dsimp [A, B]; linear_combination r * hab
    linarith [quad_convex_ineq hk₁ hk₂ x y ha hb hab]
  have hdiff : a * (a + b) * (Real.sqrt A) ^ 2 + b * (a + b) * (Real.sqrt B) ^ 2 -
      (a * Real.sqrt A + b * Real.sqrt B) ^ 2 = a * b * (Real.sqrt A - Real.sqrt B) ^ 2 := by ring
  rw [hab, mul_one, mul_one, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at hdiff
  have hsq : (a * Real.sqrt A + b * Real.sqrt B) ^ 2 ≤ a * A + b * B := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt A - Real.sqrt B))]
  linarith [Real.le_sqrt_of_sq_le (hsq.trans hC)]

theorem example1Fun_isMinOn {r k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    IsMinOn (example1Fun r k₁ k₂) (example1Set r k₁ k₂) 0 := fun x _ ↦ by
  simp only [Set.mem_ofPred_eq, example1Fun_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, neg_le_neg_iff]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])

theorem example1_hasGradientAt {r k₁ k₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 < r) :
    HasGradientAt (example1Fun r k₁ k₂) (example1Grad r k₁ k₂ x) x := by
  set p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  set p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ r - k₁ * z 0 ^ 2 - k₂ * z 1 ^ 2)
      (-(k₁ • ((2 * x 0) • p₀)) - k₂ • ((2 * x 1) • p₁)) x := by
    simpa [pow_one, mul_assoc, smul_smul] using
      ((((hasFDerivAt_coord 2 x 0).pow 2).const_mul k₁).const_sub r).fun_sub
        (((hasFDerivAt_coord 2 x 1).pow 2).const_mul k₂)
  have hs_pos : 0 < r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2 := by linarith
  have hneg : HasFDerivAt (example1Fun r k₁ k₂) (-((1 / (2 * Real.sqrt
      (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2))) • (-(k₁ • ((2 * x 0) • p₀)) -
        k₂ • ((2 * x 1) • p₁)))) x := by
    simpa only [Function.comp_def, example1Fun_def] using
      ((Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt x hq).fun_neg
  rw [hasGradientAt_iff_hasFDerivAt]; refine hneg.congr_fderiv ?_; ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    example1Grad_apply_zero, example1Grad_apply_one, RCLike.inner_apply, conj_trivial,
    neg_apply, smul_apply, sub_apply, PiLp.proj_apply, smul_eq_mul, p₀, p₁]
  field_simp [(Real.sqrt_pos.mpr hs_pos).ne']; ring

theorem example1_hasGradientAt_interior {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (example1Set r k₁ k₂)) :
    HasGradientAt (example1Fun r k₁ k₂) (example1Grad r k₁ k₂ x) x :=
  example1_hasGradientAt ((mem_interior_example1Set_iff hk₁).mp hx)

theorem example1_subdiffOn_eq_singleton {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (example1Set r k₁ k₂)) :
    Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x =
      {example1Grad r k₁ k₂ x} :=
  subdiffOn_eq_singleton_of_convexOn_of_mem_interior_of_hasGradientAt
    (example1Fun_convexOn hk₁.le hk₂) hx (example1_hasGradientAt_interior hk₁ hx)

theorem example1_subdiffOn_boundary_empty {r k₁ k₂ : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 = r) :
    Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g hg ↦ ?_
  set t := min (1 / 2) (r / (2 * (⟪g, x⟫_ℝ ^ 2 + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy_mem : (1 - t) • x ∈ example1Set r k₁ k₂ := by
    rw [mem_example1Set_iff]; simp only [PiLp.smul_apply, smul_eq_mul]
    have hq : k₁ * ((1 - t) * x 0) ^ 2 + k₂ * ((1 - t) * x 1) ^ 2 = (1 - t) ^ 2 * r := by
      linear_combination (1 - t) ^ 2 * hx
    nlinarith [show (1 - t) ^ 2 ≤ 1 by nlinarith]
  have hsub := (Optimization.mem_subdiffOn_iff (mem_example1Set_iff.mpr hx.le)).mp hg _ hy_mem
  have hfx : example1Fun r k₁ k₂ x = 0 := by
    rw [example1Fun_apply, show r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2 = 0 by linarith]; simp
  have hfy : example1Fun r k₁ k₂ ((1 - t) • x) = -Real.sqrt (r * t * (2 - t)) := by
    rw [example1Fun_apply]; congr 2; simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 - t) ^ 2 * hx
  rw [hfx, zero_add, show (1 - t) • x - x = (-t) • x by module, real_inner_smul_right, hfy]
    at hsub
  have hsq : r * t * (2 - t) ≤ (t * ⟪g, x⟫_ℝ) ^ 2 :=
    (Real.sq_sqrt (mul_nonneg (mul_nonneg hr.le ht_pos.le) (by linarith))).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (r * t * (2 - t))]) (by linarith))
  have hdiv : r * (2 - t) ≤ t * ⟪g, x⟫_ℝ ^ 2 := by nlinarith [ht_pos]
  have ht_le : t * (2 * (⟪g, x⟫_ℝ ^ 2 + 1)) ≤ r :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [ht_lt1, ht_pos]

theorem example1_hilbertSubdiff_boundary_empty {r k₁ k₂ : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2 = r) :
    Optimization.hilbertSubdiff (example1Fun r k₁ k₂) x = ∅ :=
  Set.eq_empty_of_subset_empty
    ((Optimization.hilbertSubdiff_subset_subdiffOn (mem_example1Set_iff.mpr hx.le)).trans_eq
      (example1_subdiffOn_boundary_empty hr hx))

end Example1

/-! ### 2. Example 2: Renegar-inspired non-Lipschitz perspective objective -/

section Example2

/-- Rectangular domain `[0, 1] × [-1, 1]` for Example 2. -/
def example2Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc (-1) 1}
theorem example2Set_def :
    example2Set = {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc (-1) 1} := by rfl
@[simp, grind =] theorem mem_example2Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example2Set ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc (-1) 1 := by exact Iff.rfl

/-- Extended-real objective (`0` at `0`, `(x₀² + x₁²) / x₀` for `x₀ > 0`, `⊤` else). -/
def example2FunEReal (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if x = 0 then 0 else if 0 < x 0 then (((x 0 ^ 2 + x 1 ^ 2) / x 0 : ℝ) : EReal) else ⊤
theorem example2FunEReal_def : example2FunEReal = fun x ↦
    if x = 0 then 0 else if 0 < x 0 then (((x 0 ^ 2 + x 1 ^ 2) / x 0 : ℝ) : EReal) else ⊤ := by rfl
theorem example2FunEReal_apply (x : EuclideanSpace ℝ (Fin 2)) : example2FunEReal x =
    if x = 0 then 0 else if 0 < x 0 then (((x 0 ^ 2 + x 1 ^ 2) / x 0 : ℝ) : EReal) else ⊤ := by rfl
@[simp, grind =] theorem example2FunEReal_zero : example2FunEReal 0 = 0 := by
  simp [example2FunEReal_apply]
@[simp, grind =] theorem example2FunEReal_of_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    example2FunEReal x = (((x 0 ^ 2 + x 1 ^ 2) / x 0 : ℝ) : EReal) := by
  rw [example2FunEReal_apply, ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hx,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]
@[simp, grind =] theorem example2FunEReal_of_not_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x ≠ 0) (hx1 : ¬ 0 < x 0) : example2FunEReal x = ⊤ := by
  rw [example2FunEReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx1]

/-- Real-valued objective `example2Fun x = (example2FunEReal x).toReal` for Example 2. -/
def example2Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else if 0 < x 0 then (x 0 ^ 2 + x 1 ^ 2) / x 0 else 0
theorem example2Fun_def : example2Fun = fun x ↦
    if x = 0 then 0 else if 0 < x 0 then (x 0 ^ 2 + x 1 ^ 2) / x 0 else 0 := by rfl
theorem example2Fun_apply (x : EuclideanSpace ℝ (Fin 2)) : example2Fun x =
    if x = 0 then 0 else if 0 < x 0 then (x 0 ^ 2 + x 1 ^ 2) / x 0 else 0 := by rfl
@[simp, grind =] theorem example2Fun_zero : example2Fun 0 = 0 := by simp [example2Fun_apply]
@[simp, grind =] theorem example2Fun_of_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    example2Fun x = (x 0 ^ 2 + x 1 ^ 2) / x 0 := by
  rw [example2Fun_apply, ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hx,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]
@[simp, grind =] theorem example2Fun_of_not_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x ≠ 0) (hx1 : ¬ 0 < x 0) : example2Fun x = 0 := by
  rw [example2Fun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
theorem example2Fun_eq_toReal (x : EuclideanSpace ℝ (Fin 2)) :
    example2Fun x = (example2FunEReal x).toReal := by
  by_cases h0 : x = 0; · subst h0; simp
  · by_cases hp : 0 < x 0 <;> simp [h0, hp]
theorem example2Fun_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ example2Fun x := by
  by_cases h0 : x = 0; · subst h0; simp
  · by_cases hp : 0 < x 0; · rw [example2Fun_of_pos hp]; positivity
    · rw [example2Fun_of_not_pos h0 hp]

/-- Gradient vector `![1 - (x 1 / x 0) ^ 2, 2 * x 1 / x 0]` of `example2Fun` for `0 < x 0`. -/
def example2Grad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - (x 1 / x 0) ^ 2, 2 * x 1 / x 0]
theorem example2Grad_def :
    example2Grad = fun x ↦ WithLp.toLp 2 ![1 - (x 1 / x 0) ^ 2, 2 * x 1 / x 0] := by rfl
@[simp, grind =] theorem example2Grad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Grad x = WithLp.toLp 2 ![1 - (x 1 / x 0) ^ 2, 2 * x 1 / x 0] := by rfl
theorem example2Grad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example2Grad x 0 = 1 - (x 1 / x 0) ^ 2 := by rfl
theorem example2Grad_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example2Grad x 1 = 2 * x 1 / x 0 := by rfl

/-- Exact Euclidean norm `‖example2Grad x‖ = 1 + (x 1 / x 0) ^ 2` when `x 0 ≠ 0`. -/
theorem example2Grad_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    ‖example2Grad x‖ = 1 + (x 1 / x 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [example2Grad_apply_zero, example2Grad_apply_one, Real.norm_eq_abs, sq_abs]
  rw [show (1 - (x 1 / x 0) ^ 2) ^ 2 + (2 * x 1 / x 0) ^ 2 = (1 + (x 1 / x 0) ^ 2) ^ 2 by
    field_simp [hx]; ring, Real.sqrt_sq (by positivity)]

theorem zero_mem_example2Set : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example2Set := by
  simp [mem_example2Set_iff]

theorem example2Set_convex : Convex ℝ example2Set := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_example2Set_iff] at hx hy ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

theorem example2Set_isClosed : IsClosed example2Set := by
  rw [show example2Set = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 ⁻¹' Set.Icc 0 1) ∩
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 ⁻¹' Set.Icc (-1) 1) by ext; rfl]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

theorem example2Set_subset_closedBall :
    example2Set ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) := by
  intro x hx; rw [mem_example2Set_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
  nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

theorem example2Set_isCompact : IsCompact example2Set :=
  (isCompact_closedBall _ _).of_isClosed_subset example2Set_isClosed example2Set_subset_closedBall

theorem mem_interior_example2Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior example2Set ↔ x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo (-1) 1 := by
  constructor
  · intro hx; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨ha0, hs0⟩ := add_sub_single_mem_ball x hε 0
    obtain ⟨ha1, hs1⟩ := add_sub_single_mem_ball x hε 1
    have h0a := (hball ha0).1.2; have h0s := (hball hs0).1.1
    have h1a := (hball ha1).2.2; have h1s := (hball hs1).2.1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one, Fin.isValue] at h0a h0s h1a h1s
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hx
    have hopen : IsOpen
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Ioo 0 1 ∧ z 1 ∈ Set.Ioo (-1) 1} := by
      rw [show {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Ioo 0 1 ∧ z 1 ∈ Set.Ioo (-1) 1} =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 ⁻¹' Set.Ioo 0 1) ∩
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 ⁻¹' Set.Ioo (-1) 1) by ext; rfl]
      exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
    exact hopen.subset_interior_iff.mpr
      (fun _ hz ↦ mem_example2Set_iff.mpr ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) hx

private lemma example2FunEReal_epi_coords {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hx : example2FunEReal x ≤ (s : EReal)) :
    (x = 0 ∨ 0 < x 0) ∧ 0 ≤ x 0 ∧ 0 ≤ s ∧ x 0 ^ 2 + x 1 ^ 2 ≤ x 0 * s := by
  have hfin : x = 0 ∨ 0 < x 0 := by
    by_contra h; push Not at h
    rw [example2FunEReal_of_not_pos h.1 (not_lt.mpr h.2), top_le_iff] at hx
    exact EReal.coe_ne_top s hx
  rcases hfin with rfl | hpos
  · rw [example2FunEReal_zero, EReal.coe_nonneg] at hx; exact ⟨Or.inl rfl, le_rfl, hx, by simp⟩
  · rw [example2FunEReal_of_pos hpos, EReal.coe_le_coe_iff, div_le_iff₀ hpos] at hx
    exact ⟨Or.inr hpos, hpos.le,
      nonneg_of_mul_nonneg_right (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]) hpos, by linarith⟩

private lemma example2_epi_zero_left {a b s t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 ≤ s) (hy0 : 0 < y 0)
    (hy_ineq : y 0 ^ 2 + y 1 ^ 2 ≤ y 0 * t) :
    example2FunEReal (b • y) ≤ ((a * s + b * t : ℝ) : EReal) := by
  have hz_pos : 0 < (b • y) 0 := by simp only [PiLp.smul_apply, smul_eq_mul]; positivity
  rw [example2FunEReal_of_pos hz_pos, EReal.coe_le_coe_iff, div_le_iff₀ hz_pos]
  simp only [PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hb.le ha) hy0.le) hs,
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hy_ineq)]

/-- `example2FunEReal` has a convex real epigraph on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem example2FunEReal_convex_epigraph :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | example2FunEReal p.1 ≤ p.2} := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hxdom, hx0_nn, hs_nn, hx_ineq⟩ := example2FunEReal_epi_coords hx
  obtain ⟨hydom, hy0_nn, ht_nn, hy_ineq⟩ := example2FunEReal_epi_coords hy
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [show b = 1 by linarith]; simpa using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [show a = 1 by linarith]; simpa using hx
  rcases eq_or_lt_of_le hx0_nn with hx0_z | hx0_pos <;>
    rcases eq_or_lt_of_le hy0_nn with hy0_z | hy0_pos
  · obtain rfl := hxdom.resolve_right (by linarith); obtain rfl := hydom.resolve_right (by linarith)
    rw [smul_zero, smul_zero, add_zero, example2FunEReal_zero]
    exact_mod_cast add_nonneg (mul_nonneg ha hs_nn) (mul_nonneg hb ht_nn)
  · obtain rfl := hxdom.resolve_right (by linarith); rw [smul_zero, zero_add]
    exact example2_epi_zero_left ha hb_pos hs_nn hy0_pos hy_ineq
  · obtain rfl := hydom.resolve_right (by linarith); rw [smul_zero, add_zero, add_comm (a * s)]
    exact example2_epi_zero_left hb ha_pos ht_nn hx0_pos hx_ineq
  · have hz_pos : 0 < (a • x + b • y) 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
    rw [example2FunEReal_of_pos hz_pos, EReal.coe_le_coe_iff, div_le_iff₀ hz_pos]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * y 0 * (x 0 ^ 2 + x 1 ^ 2) + b * x 0 * (y 0 ^ 2 + y 1 ^ 2) ≤
        (a * s + b * t) * (x 0 * y 0) := by
      nlinarith [mul_le_mul_of_nonneg_left hx_ineq (mul_nonneg ha hy0_pos.le),
        mul_le_mul_of_nonneg_left hy_ineq (mul_nonneg hb hx0_pos.le)]
    have h4 : (a * x 0 + b * y 0) * (a * y 0 * (x 0 ^ 2 + x 1 ^ 2) +
        b * x 0 * (y 0 ^ 2 + y 1 ^ 2)) -
        ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) * (x 0 * y 0) =
        a * b * (x 0 * y 1 - y 0 * x 1) ^ 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a * x 0 + b * y 0)
    have h6 : 0 ≤ a * b * (x 0 * y 1 - y 0 * x 1) ^ 2 := by positivity
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hx0_pos hy0_pos)

/-- `example2Fun` is convex on `{x ∈ example2Set | x = 0 ∨ 0 < x 0}`. -/
theorem example2Fun_convexOn :
    ConvexOn ℝ {x ∈ example2Set | x = 0 ∨ 0 < x 0} example2Fun := by
  have hconv : Convex ℝ {x ∈ example2Set | x = 0 ∨ 0 < x 0} := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨example2Set_convex hx.1 hy.1 ha hb hab, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · simpa [show b = 1 by linarith] using hy.2
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simpa [show a = 1 by linarith] using hx.2
    rcases hx.2 with rfl | hx0 <;> rcases hy.2 with rfl | hy0
    · left; simp
    · right; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; positivity
    · right; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; positivity
    · right; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : ∀ z ∈ {x ∈ example2Set | x = 0 ∨ 0 < x 0},
      (z, example2Fun z) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | example2FunEReal p.1 ≤ p.2} :=
    fun z hz ↦ by rcases hz.2 with rfl | hz0 <;> simp [*]
  have hcomb := example2FunEReal_convex_epigraph (hmem x hx) (hmem y hy) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hcomb
  rcases (hconv hx hy ha hb hab).2 with h0 | hpos
  · rw [h0, example2Fun_zero]
    exact add_nonneg (mul_nonneg ha (example2Fun_nonneg x)) (mul_nonneg hb (example2Fun_nonneg y))
  · rw [example2Fun_of_pos hpos]; rwa [example2FunEReal_of_pos hpos, EReal.coe_le_coe_iff] at hcomb

theorem example2Fun_convexOn_interior : ConvexOn ℝ (interior example2Set) example2Fun :=
  example2Fun_convexOn.subset
    (fun _ hx ↦ ⟨interior_subset hx, Or.inr ((mem_interior_example2Set_iff.mp hx).1.1)⟩)
    example2Set_convex.interior

theorem example2Fun_isMinOn : IsMinOn example2Fun example2Set 0 := fun x _ ↦ by
  rw [example2Fun_zero]; exact example2Fun_nonneg x

theorem example2_erealSubdifferential_boundary_empty {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = 0) (hx1 : x 1 ≠ 0) :
    Optimization.erealSubdifferential example2FunEReal x = ∅ := by
  have hx_ne : x ≠ 0 := fun h ↦ hx1 (by rw [h]; simp)
  rw [Optimization.erealSubdifferential_def]
  exact TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ _)
    (example2FunEReal_of_not_pos hx_ne (by linarith))

/-- No real-valued convex function on `example2Set` agrees with `example2Fun` on
`interior example2Set`. -/
theorem example2_not_exists_convexOn_extension :
    ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ example2Set F ∧ Set.EqOn F example2Fun (interior example2Set) := by
  rintro ⟨F, hFconv, hFeq⟩
  set x := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ); set z := WithLp.toLp 2 (![1 / 2, 0] : Fin 2 → ℝ)
  have hx_mem : x ∈ example2Set := by simp [x, mem_example2Set_iff]
  have hz_mem : z ∈ example2Set := by simp [z, mem_example2Set_iff]; norm_num
  have hz_int : z ∈ interior example2Set := by rw [mem_interior_example2Set_iff]; simp [z]; norm_num
  set M := max (F x) (F z) + 1
  have hM_pos : 0 < M := by
    have := (hFeq hz_int).symm ▸ example2Fun_nonneg z; linarith [le_max_right (F x) (F z)]
  set t := min (1 / 2) (1 / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  set p := (1 - t) • x + t • z
  have hp0 : p 0 = t / 2 := by simp [p, x, z]; ring
  have hp1 : p 1 = 1 - t := by simp [p, x, z]
  have hp_int : p ∈ interior example2Set := by
    rw [mem_interior_example2Set_iff, hp0, hp1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_le : F p ≤ M - 1 := by
    have hc := hFconv.2 hx_mem hz_mem (by linarith) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc
    nlinarith [le_max_left (F x) (F z), le_max_right (F x) (F z)]
  have htM : t * (2 * M) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hFp := hFeq hp_int
  rw [example2Fun_of_pos (by linarith [hp0]), hp0, hp1, eq_div_iff (by linarith)] at hFp
  nlinarith [ht_pos]

theorem example2_boundary_no_subgrad_of_convexOn_extension {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ConvexOn ℝ example2Set F) (hFeq : Set.EqOn F example2Fun (interior example2Set))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.subdiffOn example2Set F x = ∅ :=
  False.elim (example2_not_exists_convexOn_extension ⟨F, hF, hFeq⟩)

theorem example2_hasGradientAt {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    HasGradientAt example2Fun (example2Grad x) x := by
  set p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  set p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ := hasFDerivAt_coord 2 x 0; have hp₁ := hasFDerivAt_coord 2 x 1
  have hnum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2)
      ((2 * x 0) • p₀ + (2 * x 1) • p₁) x := by
    simpa [pow_one, smul_smul] using (hp₀.pow 2).fun_add (hp₁.pow 2)
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0)⁻¹) (-(x 0 ^ 2)⁻¹ • p₀) x := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hp₀
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 ^ 2 + z 1 ^ 2) / z 0)
      ((x 0 ^ 2 + x 1 ^ 2) • (-(x 0 ^ 2)⁻¹ • p₀) +
        (x 0)⁻¹ • ((2 * x 0) • p₀ + (2 * x 1) • p₁)) x := by
    simpa only [div_eq_mul_inv, smul_eq_mul] using hnum.fun_mul hinv
  have heq : example2Fun =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 ^ 2 + z 1 ^ 2) / z 0 :=
    Filter.Eventually.mono ((isOpen_lt continuous_const p₀.continuous).mem_nhds hx)
      fun _ hz ↦ example2Fun_of_pos hz
  rw [hasGradientAt_iff_hasFDerivAt]; refine (hmul.congr_of_eventuallyEq heq).congr_fderiv ?_; ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    example2Grad_apply_zero, example2Grad_apply_one, RCLike.inner_apply, conj_trivial,
    add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, p₀, p₁]
  field_simp [hx.ne']; ring

theorem example2Grad_mem_erealSubdifferential {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    example2Grad x ∈ Optimization.erealSubdifferential example2FunEReal x := by
  rw [Optimization.mem_erealSubdifferential_iff, example2FunEReal_of_pos hx]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; rw [example2FunEReal_zero, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, example2Grad_apply_zero,
      example2Grad_apply_one, PiLp.neg_apply, zero_sub, RCLike.inner_apply, conj_trivial]
    field_simp [hx.ne']; ring_nf; exact le_rfl
  · by_cases hypos : 0 < y 0
    · rw [example2FunEReal_of_pos hypos, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, example2Grad_apply_zero,
        example2Grad_apply_one, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      have hdiff : (y 0 ^ 2 + y 1 ^ 2) / y 0 - ((x 0 ^ 2 + x 1 ^ 2) / x 0 +
          ((1 - (x 1 / x 0) ^ 2) * (y 0 - x 0) + (2 * x 1 / x 0) * (y 1 - x 1))) =
          (x 0 * y 1 - y 0 * x 1) ^ 2 / (y 0 * x 0 ^ 2) := by field_simp [hx.ne', hypos.ne']; ring
      linarith [show 0 ≤ (x 0 * y 1 - y 0 * x 1) ^ 2 / (y 0 * x 0 ^ 2) by positivity]
    · rw [example2FunEReal_of_not_pos hy0 hypos]; exact le_top

theorem example2_erealSubdifferential_eq_singleton {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    Optimization.erealSubdifferential example2FunEReal x = {example2Grad x} := by
  ext g; simp only [Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ example2Grad_mem_erealSubdifferential hx⟩
  rw [Optimization.erealSubdifferential_def] at hg
  have hdom : ∀ᶠ z in 𝓝 x, example2FunEReal z ≠ ⊤ := by
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hx] with
      z hz
    rw [example2FunEReal_of_pos hz]; exact EReal.coe_ne_top _
  have hgrad := example2_hasGradientAt hx
  have htoReal : (fun z ↦ (example2FunEReal z).toReal) = example2Fun :=
    funext fun z ↦ (example2Fun_eq_toReal z).symm
  have hg_grad := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hg hdom
    (by rw [htoReal]; exact hgrad.differentiableAt)
  rw [htoReal] at hg_grad; exact hg_grad.unique hgrad

theorem example2_erealSubdifferential_onSet_eq_singleton {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior example2Set) :
    Optimization.erealSubdifferential
      (fun z ↦ @ite EReal (z ∈ example2Set) (Classical.propDecidable _)
        (example2FunEReal z) ⊤) x = {example2Grad x} := by
  classical
  set F := fun z ↦ if z ∈ example2Set then example2FunEReal z else ⊤
  have hx0 : 0 < x 0 := (mem_interior_example2Set_iff.mp hx).1.1
  have hFz : ∀ z ∈ interior example2Set, F z = example2FunEReal z := fun z hz ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (interior_subset hz) h
  ext g; simp only [Set.mem_singleton_iff]; constructor
  · intro hg; rw [Optimization.erealSubdifferential_def] at hg
    have hdom : ∀ᶠ z in 𝓝 x, F z ≠ ⊤ := Filter.Eventually.mono (isOpen_interior.mem_nhds hx)
      fun z hz ↦ by
        rw [hFz z hz, example2FunEReal_of_pos (mem_interior_example2Set_iff.mp hz).1.1]
        exact EReal.coe_ne_top _
    have htoReal : (fun z ↦ (F z).toReal) =ᶠ[𝓝 x] example2Fun := Filter.Eventually.mono
      (isOpen_interior.mem_nhds hx) fun z hz ↦ by dsimp only; rw [hFz z hz, example2Fun_eq_toReal]
    have hgrad := (example2_hasGradientAt hx0).congr_of_eventuallyEq htoReal
    exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hg hdom
      hgrad.differentiableAt).unique hgrad
  · rintro rfl
    have hmem := (Optimization.mem_erealSubdifferential_iff).mp
      (example2Grad_mem_erealSubdifferential hx0)
    rw [Optimization.mem_erealSubdifferential_iff, hFz x hx]; refine ⟨hmem.1, hmem.2.1, fun y ↦ ?_⟩
    by_cases hy : y ∈ example2Set
    · rw [show F y = example2FunEReal y from ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      exact hmem.2.2 y
    · rw [show F y = ⊤ from ite_eq_right_iff.mpr fun h ↦ absurd h hy]; exact le_top

theorem example2_subdiffOn_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ example2Set) (hx0 : 0 < x 0) :
    example2Grad x ∈ Optimization.subdiffOn {z ∈ example2Set | z = 0 ∨ 0 < z 0} example2Fun x :=
  mem_subdiffOn_of_convexOn_of_hasGradientAt example2Fun_convexOn ⟨hx, Or.inr hx0⟩
    (example2_hasGradientAt hx0)

theorem example2_subdiffOn_interior {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior example2Set) :
    example2Grad x ∈ Optimization.subdiffOn {z ∈ example2Set | z = 0 ∨ 0 < z 0} example2Fun x :=
  example2_subdiffOn_mem (interior_subset hx) (mem_interior_example2Set_iff.mp hx).1.1

theorem example2_subdiffOn_eq_singleton {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior example2Set) :
    Optimization.subdiffOn {z ∈ example2Set | z = 0 ∨ 0 < z 0} example2Fun x =
      {example2Grad x} := by
  have hsub : interior example2Set ⊆ {z ∈ example2Set | z = 0 ∨ 0 < z 0} := fun z hz ↦
    ⟨interior_subset hz, Or.inr (mem_interior_example2Set_iff.mp hz).1.1⟩
  exact subdiffOn_eq_singleton_of_convexOn_of_mem_interior_of_hasGradientAt
    example2Fun_convexOn (isOpen_interior.subset_interior_iff.mpr hsub hx)
    (example2_hasGradientAt (mem_interior_example2Set_iff.mp hx).1.1)

theorem example2_subdiffOn_interior_eq_singleton {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior example2Set) :
    Optimization.subdiffOn (interior example2Set) example2Fun x = {example2Grad x} :=
  subdiffOn_eq_singleton_of_convexOn_of_mem_interior_of_hasGradientAt
    example2Fun_convexOn_interior (by rwa [interior_interior])
    (example2_hasGradientAt (mem_interior_example2Set_iff.mp hx).1.1)

private lemma example2_not_lipschitzOn_witness {C : ℝ} (hC : 0 < C)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ interior example2Set → example2Fun p ≤ C → p ∈ S) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L example2Fun S := by
  rintro ⟨L, hLip⟩
  set t := min (min (1 / 2) (C / 4)) (C / (4 * ((L : ℝ) + 1)))
  have ht_pos : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have ht_half : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_C4 : t ≤ C / 4 := (min_le_left _ _).trans (min_le_right _ _)
  set x0 := 2 * t ^ 2 / C
  have hx0_pos : 0 < x0 := by positivity
  have hx0_le : x0 ≤ t / 2 := by rw [div_le_div_iff₀ hC (by norm_num)]; nlinarith
  set p := WithLp.toLp 2 (![x0, t] : Fin 2 → ℝ); set q := WithLp.toLp 2 (![x0, 0] : Fin 2 → ℝ)
  have hp_int : p ∈ interior example2Set := by
    rw [mem_interior_example2Set_iff, show p 0 = x0 by simp [p], show p 1 = t by simp [p]]
    exact ⟨⟨hx0_pos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hq_int : q ∈ interior example2Set := by
    rw [mem_interior_example2Set_iff, show q 0 = x0 by simp [q], show q 1 = 0 by simp [q]]
    exact ⟨⟨hx0_pos, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hfp : example2Fun p = x0 + C / 2 := by
    rw [example2Fun_of_pos (by simpa [p] using hx0_pos)]; simp [p, x0]
    field_simp [hC.ne', ht_pos.ne']
  have hfq : example2Fun q = x0 := by
    rw [example2Fun_of_pos (by simpa [q] using hx0_pos)]; simp [q]; field_simp [hx0_pos.ne']
  have hdist_pq : dist p q = t := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p, q, dist_zero_right, Real.norm_eq_abs, Real.sqrt_sq ht_pos.le]
  have hx0_C8 : x0 ≤ C / 8 := by nlinarith
  have hbd := hLip.dist_le_mul p (hS p hp_int (by linarith)) q (hS q hq_int (by linarith))
  rw [hfp, hfq, Real.dist_eq, show x0 + C / 2 - x0 = C / 2 by ring, abs_of_pos (by positivity),
    hdist_pq] at hbd
  have htL : t * (4 * ((L : ℝ) + 1)) ≤ C := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [L.coe_nonneg, ht_pos]

theorem example2_not_lipschitzOn_sublevel {C : ℝ} (hC : 0 < C) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L example2Fun
      {x ∈ example2Set | (x = 0 ∨ 0 < x 0) ∧ example2Fun x ≤ C} :=
  example2_not_lipschitzOn_witness hC fun _ hp hle ↦
    ⟨interior_subset hp, Or.inr (mem_interior_example2Set_iff.mp hp).1.1, hle⟩

theorem example2_not_lipschitzOn_sublevel_interior {C : ℝ} (hC : 0 < C) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L example2Fun {x ∈ interior example2Set | example2Fun x ≤ C} :=
  example2_not_lipschitzOn_witness hC fun _ hp hle ↦ ⟨hp, hle⟩

end Example2

/-! ### 3. Example 3: Negative entropy on a hypercube -/

section Example3

/-- Hypercube feasible set `{x | ∀ i, x i ∈ Set.Icc 0 B}` for Example 3. -/
def example3Set (n : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 B}
theorem example3Set_def (n : ℕ) (B : ℝ) :
    example3Set n B = {x | ∀ i, x i ∈ Set.Icc 0 B} := by rfl
@[simp, grind =] theorem mem_example3Set_iff {n : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ example3Set n B ↔ ∀ i, x i ∈ Set.Icc 0 B := by exact Iff.rfl

/-- Negative entropy objective `x ↦ ∑ i : Fin n, x i * Real.log (x i)` for Example 3. -/
def example3Fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * Real.log (x i)
theorem example3Fun_def (n : ℕ) :
    example3Fun n = fun x ↦ ∑ i : Fin n, x i * Real.log (x i) := by rfl
@[simp, grind =] theorem example3Fun_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    example3Fun n x = ∑ i : Fin n, x i * Real.log (x i) := by rfl

/-- Interior gradient `i ↦ 1 + Real.log (x i)` of `example3Fun`. -/
def example3Grad (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ 1 + Real.log (x i)
theorem example3Grad_def (n : ℕ) :
    example3Grad n = fun x ↦ WithLp.toLp 2 fun i ↦ 1 + Real.log (x i) := by rfl
@[simp, grind =] theorem example3Grad_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    example3Grad n x = WithLp.toLp 2 fun i ↦ 1 + Real.log (x i) := by rfl
theorem example3Grad_coord (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    example3Grad n x i = 1 + Real.log (x i) := by rfl

theorem example3Set_convex (n : ℕ) (B : ℝ) : Convex ℝ (example3Set n B) :=
  fun x hx y hy a b ha hb hab ↦ mem_example3Set_iff.mpr fun i ↦ by
    rw [mem_example3Set_iff] at hx hy; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx i).1, (hy i).1],
      by nlinarith [(hx i).2, (hy i).2, show a * B + b * B = B by rw [← add_mul, hab, one_mul]]⟩

theorem example3Set_isClosed (n : ℕ) (B : ℝ) : IsClosed (example3Set n B) := by
  rw [show example3Set n B = ⋂ i : Fin n, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i ⁻¹'
    Set.Icc 0 B by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem example3Set_subset_closedBall {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    example3Set n B ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n * B) := by
  intro x hx; rw [mem_example3Set_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum fun i _ ↦ show x i ^ 2 ≤ B ^ 2 by
    nlinarith [(hx i).1, (hx i).2]).trans_eq (by simp)

theorem example3Set_isCompact (n : ℕ) (B : ℝ) : IsCompact (example3Set n B) :=
  (isCompact_closedBall _ _).of_isClosed_subset (example3Set_isClosed n B) <|
    Set.Subset.trans (fun _ hx ↦ mem_example3Set_iff.mpr fun i ↦ ⟨(mem_example3Set_iff.mp hx i).1,
      (mem_example3Set_iff.mp hx i).2.trans (le_max_left B 0)⟩)
      (example3Set_subset_closedBall (le_max_right B 0))

theorem mem_interior_example3Set_iff {n : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (example3Set n B) ↔ ∀ i, x i ∈ Set.Ioo 0 B := by
  constructor
  · intro hx i; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨ha, hs⟩ := add_sub_single_mem_ball x hε i
    have h1 := (mem_example3Set_iff.mp (hball ha) i).2
    have h2 := (mem_example3Set_iff.mp (hball hs) i).1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same,
      mul_one] at h1 h2; exact ⟨by linarith, by linarith⟩
  · intro hx
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Set.Ioo 0 B} := by
      rw [show {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Set.Ioo 0 B} =
        ⋂ i : Fin n, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i ⁻¹' Set.Ioo 0 B by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    exact hopen.subset_interior_iff.mpr
      (fun _ hz ↦ mem_example3Set_iff.mpr fun i ↦ Ioo_subset_Icc_self (hz i)) hx

private lemma mul_log_sub_sq_convexOn {B μ : ℝ} (hB : 0 < B) (hμ : μ ≤ 1 / B) :
    ConvexOn ℝ (Set.Icc 0 B) (fun t : ℝ ↦ t * Real.log t - μ / 2 * t ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 B)
    (Real.continuous_mul_log.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (f' := fun t ↦ Real.log t + 1 - μ * t) (f'' := fun t ↦ t⁻¹ - μ) ?_ ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    have hd2 : HasDerivAt (fun u : ℝ ↦ μ / 2 * u ^ 2) (μ * t) t := by
      simpa [pow_one, show μ / 2 * (2 * t) = μ * t by ring] using
        (hasDerivAt_pow 2 t).const_mul (μ / 2)
    exact ((Real.hasDerivAt_mul_log ht.1.ne').fun_sub hd2).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    simpa only [mul_one] using (((Real.hasDerivAt_log ht.1.ne').add_const 1).fun_sub
      ((hasDerivAt_id' t).const_mul μ)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    linarith [show 1 / B ≤ t⁻¹ by rw [one_div]; exact (inv_le_inv₀ hB ht.1).mpr ht.2.le]

theorem example3Fun_strongConvexOn {n : ℕ} {B μ : ℝ} (hB : 0 < B) (hμ : μ ≤ 1 / B) :
    StrongConvexOn (example3Set n B) μ (example3Fun n) := by
  rw [strongConvexOn_iff_convex]
  have h1d := mul_log_sub_sq_convexOn hB hμ
  have hsum : ConvexOn ℝ (example3Set n B) (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (x i * Real.log (x i) - μ / 2 * x i ^ 2)) := by
    refine ⟨example3Set_convex n B, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [mem_example3Set_iff] at hx hy
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        h1d.2 (hx i) (hy i) ha hb hab
  convert hsum using 1; ext x
  rw [example3Fun_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem example3Fun_convexOn {n : ℕ} {B : ℝ} (hB : 0 < B) :
    ConvexOn ℝ (example3Set n B) (example3Fun n) :=
  strongConvexOn_zero.mp (example3Fun_strongConvexOn hB (by positivity))

theorem example3_hasGradientAt_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i ≠ 0) : HasGradientAt (example3Fun n) (example3Grad n x) x := by
  have hsum : HasFDerivAt (example3Fun n)
      (∑ i : Fin n, (Real.log (x i) + 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) x := by
    simpa only [example3Fun_def] using HasFDerivAt.fun_sum fun i _ ↦ by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_mul_log (hx i)).comp_hasFDerivAt x (hasFDerivAt_coord n x i)
  rw [hasGradientAt_iff_hasFDerivAt]; convert hsum using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, example3Grad_coord,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply, RCLike.inner_apply,
    conj_trivial, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem example3_hasGradientAt_interior {n : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior (example3Set n B)) :
    HasGradientAt (example3Fun n) (example3Grad n x) x :=
  example3_hasGradientAt_of_ne_zero fun i ↦ (mem_interior_example3Set_iff.mp hx i).1.ne'

theorem example3_subdiffOn_eq_singleton {n : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior (example3Set n B)) :
    Optimization.subdiffOn (example3Set n B) (example3Fun n) x = {example3Grad n x} :=
  subdiffOn_eq_singleton_of_convexOn_of_mem_interior_of_hasGradientAt
    (example3Fun_convexOn hB) hx (example3_hasGradientAt_interior hx)

theorem example3_subdiffOn_boundary_empty {n : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ example3Set n B) (hx0 : ∃ i, x i = 0) :
    Optimization.subdiffOn (example3Set n B) (example3Fun n) x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g hg ↦ ?_
  obtain ⟨i, hxi⟩ := hx0; set t := min B (Real.exp (g i - 1))
  have ht_pos : 0 < t := lt_min hB (Real.exp_pos _)
  set y : EuclideanSpace ℝ (Fin n) := x + t • PiLp.single 2 i 1
  have hy_mem : y ∈ example3Set n B := mem_example3Set_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [y, hxi] using (⟨ht_pos.le, min_le_left _ _⟩ : t ∈ Set.Icc 0 B)
    · simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_eq_of_ne (p := 2) hj, mul_zero, add_zero]; exact mem_example3Set_iff.mp hx j
  have hsub := (Optimization.mem_subdiffOn_iff hx).mp hg y hy_mem
  have hinner : ⟪g, y - x⟫_ℝ = t * g i := by
    rw [show y - x = t • PiLp.single 2 i 1 by dsimp [y]; module, real_inner_smul_right]
    simp [PiLp.inner_apply]
  have hfun_diff : example3Fun n y = example3Fun n x + t * Real.log t := by
    simp only [example3Fun_apply]
    have hrest : ∑ j ∈ Finset.univ.erase i, y j * Real.log (y j) =
        ∑ j ∈ Finset.univ.erase i, x j * Real.log (x j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [y, (Finset.mem_erase.mp hj).1]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ y j * Real.log (y j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ x j * Real.log (x j)) (Finset.mem_univ i),
      hrest]
    simp [y, hxi]; ring
  rw [hinner, hfun_diff] at hsub
  have hgi_le : g i ≤ Real.log t := by nlinarith [ht_pos]
  linarith [(Real.log_le_log ht_pos (min_le_right _ _)).trans_eq (Real.log_exp _)]

theorem example3_hilbertSubdiff_boundary_empty {n : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ example3Set n B) (hx0 : ∃ i, x i = 0) :
    Optimization.hilbertSubdiff (example3Fun n) x = ∅ :=
  Set.eq_empty_of_subset_empty ((Optimization.hilbertSubdiff_subset_subdiffOn hx).trans_eq
    (example3_subdiffOn_boundary_empty hB hx hx0))

end Example3

end Papers.arxiv_2602_14139
