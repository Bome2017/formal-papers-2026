/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.SmoothAlgorithms

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Concrete 2D Nonlinear Multi-Constraint Non-Vacuity Verification (`arXiv:2602.04122v1`)

This module constructs a concrete 2-dimensional nonlinear multi-constraint smooth convex MINLP on
`JointSpace 2 2` (two continuous variables, two integer variables, quadratic objective, and two
coupled nonlinear convex inequality constraints) verifying that all standing, smooth, Slater `(A1)`,
finiteness, nonempty feasible/infeasible branch, and active/inactive constraint hypotheses of the
main theorems in `Papers.arxiv_2602_04122` hold simultaneously on a non-degenerate domain object.

## Main declarations

- `Papers.arxiv_2602_04122.nvVec2`: canonical vector embedding into `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2602_04122.nvX`, `Papers.arxiv_2602_04122.nvY`: compact 2D box domains
  `[0, 2]^2` and `[0, 1]^2`.
- `Papers.arxiv_2602_04122.nvf`, `Papers.arxiv_2602_04122.nvg`: quadratic objective
  `x₀^2 + x₁^2 - y₀ - 2 y₁` and coupled constraints `g₀(x, y) = x₀^2 + x₁^2 + y₀ + y₁ - 5/2`,
  `g₁(x, y) = (x₀ - 1)^2 + x₁^2 + 3 y₀ - 1`.
- `Papers.arxiv_2602_04122.nonvacuous_nonlinear_minlp_2d`: joint verification of
  `IsSmoothMINLPStanding`, `HasMINLPSlater`, `(intSubset nvY).Finite`, `(intSubset nvY).Nonempty`,
  `(feasibleYSet nvg nvX nvY).Nonempty`, `(infeasibleYSet nvg nvX nvY).Nonempty`, exact global
  optimality with mixed active/inactive constraints, and nontrivial instantiation of `thm_3_2`,
  `thm_3_3_finite_termination`, `smoothNewMaster_equiv_minlp`, `classicOAMaster_equiv_minlp`,
  `thm_alg2_finite_termination`, and `thm_alg3_finite_termination`.

## Source correspondence

Exercises the main theorems of Sections 3.3–3.4 of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`) on a
non-degenerate 2D nonlinear multi-constraint convex MINLP, using the finite `Y ∩ ℤ^p`
hypotheses documented in `README.md#formalization-notes`.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

/-! ### 1. Problem Data and Box Geometry on `JointSpace 2 2` -/

/-- Canonical embedding `(s, t) ↦ (s, t)` into `EuclideanSpace ℝ (Fin 2)`. -/
def nvVec2 (s t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, t]

lemma nvVec2_def (s t : ℝ) : nvVec2 s t = WithLp.toLp 2 ![s, t] := by rfl

@[simp]
lemma nvVec2_zero (s t : ℝ) : nvVec2 s t 0 = s := by rfl

@[simp]
lemma nvVec2_one (s t : ℝ) : nvVec2 s t 1 = t := by rfl

/-- Compact continuous box `nvX = [0, 2] × [0, 2] ⊆ ℝ²`. -/
def nvX : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2}

lemma nvX_def : nvX = {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2} := by rfl

@[simp]
lemma mem_nvX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nvX ↔ (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 2) := by exact Iff.rfl

/-- Compact integer-ambient box `nvY = [0, 1] × [0, 1] ⊆ ℝ²`. -/
def nvY : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1}

lemma nvY_def : nvY = {y : EuclideanSpace ℝ (Fin 2) |
    y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_nvY_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ nvY ↔ (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 1) := by exact Iff.rfl

/-- Nonlinear quadratic objective `f(x, y) = x₀² + x₁² - y₀ - 2 y₁`. -/
noncomputable def nvf (z : JointSpace 2 2) : ℝ :=
  (z.fst 0) ^ 2 + (z.fst 1) ^ 2 - z.snd 0 - 2 * z.snd 1

@[simp]
lemma nvf_apply (z : JointSpace 2 2) :
    nvf z = (z.fst 0) ^ 2 + (z.fst 1) ^ 2 - z.snd 0 - 2 * z.snd 1 := by rfl

/-- Coupled nonlinear convex constraint family `g₀, g₁` on `JointSpace 2 2`. -/
noncomputable def nvg (i : Fin 2) (z : JointSpace 2 2) : ℝ :=
  match i with
  | 0 => (z.fst 0) ^ 2 + (z.fst 1) ^ 2 + z.snd 0 + z.snd 1 - 5 / 2
  | 1 => (z.fst 0 - 1) ^ 2 + (z.fst 1) ^ 2 + 3 * z.snd 0 - 1

@[simp]
lemma nvg_zero (z : JointSpace 2 2) :
    nvg 0 z = (z.fst 0) ^ 2 + (z.fst 1) ^ 2 + z.snd 0 + z.snd 1 - 5 / 2 := by rfl

@[simp]
lemma nvg_one (z : JointSpace 2 2) :
    nvg 1 z = (z.fst 0 - 1) ^ 2 + (z.fst 1) ^ 2 + 3 * z.snd 0 - 1 := by rfl

/-! ### 2. Polyhedrality, Smoothness, Convexity, and Feasibility Structure -/

private noncomputable def aff2d (c₀ c₁ d : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ where
  toFun x := c₀ * x 0 + c₁ * x 1 + d
  linear :=
    ⟨⟨fun x ↦ c₀ * x 0 + c₁ * x 1, fun _ _ ↦ by simp only [PiLp.add_apply]; ring⟩,
      fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
  map_vadd' _ _ := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  cont := ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).add continuous_const

private lemma aff2d_apply (c₀ c₁ d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    aff2d c₀ c₁ d x = c₀ * x 0 + c₁ * x 1 + d := rfl

private lemma box2_poly_bd (a₀ b₀ a₁ b₁ : ℝ) :
    IsConvexPolyhedron
      ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}) ∧
    Bornology.IsBounded
      ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}) := by
  let φ : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![aff2d (-1) 0 a₀, aff2d 1 0 (-b₀), aff2d 0 (-1) a₁, aff2d 0 1 (-b₁)]
  refine ⟨?_, (Metric.isBounded_closedBall : Bornology.IsBounded
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|a₀| + |b₀| + |a₁| + |b₁|))).subset
      fun x hx ↦ ?_⟩
  · rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} =
        {x | ∀ i : Fin 4, φ i x ≤ 0} from Set.ext fun x ↦ by
      change (a₀ ≤ x 0 ∧ x 0 ≤ b₀) ∧ (a₁ ≤ x 1 ∧ x 1 ≤ b₁) ↔ ∀ i : Fin 4, φ i x ≤ 0
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ i
        fin_cases i <;> dsimp [φ] <;> rw [aff2d_apply] <;> linarith
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        dsimp [φ] at h0 h1 h2 h3
        change -1 * x 0 + 0 * x 1 + a₀ ≤ 0 at h0
        change 1 * x 0 + 0 * x 1 + -b₀ ≤ 0 at h1
        change 0 * x 0 + -1 * x 1 + a₁ ≤ 0 at h2
        change 0 * x 0 + 1 * x 1 + -b₁ ≤ 0 at h3
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩]
    exact isConvexPolyhedron_setOf_forall φ
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |x 0| ≤ |a₀| + |b₀| := abs_le.2
      ⟨by linarith [hx.1.1, neg_abs_le a₀, abs_nonneg b₀],
       by linarith [hx.1.2, le_abs_self b₀, abs_nonneg a₀]⟩
    have h1 : |x 1| ≤ |a₁| + |b₁| := abs_le.2
      ⟨by linarith [hx.2.1, neg_abs_le a₁, abs_nonneg b₁],
       by linarith [hx.2.2, le_abs_self b₁, abs_nonneg a₁]⟩
    have hx0_sq : x 0 ^ 2 ≤ (|a₀| + |b₀|) ^ 2 := by
      rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hx1_sq : x 1 ^ 2 ≤ (|a₁| + |b₁|) ^ 2 := by
      rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq : ‖x‖ ^ 2 ≤ (|a₀| + |b₀| + |a₁| + |b₁|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hab₀ : 0 ≤ |a₀| + |b₀| := add_nonneg (abs_nonneg a₀) (abs_nonneg b₀)
      have hab₁ : 0 ≤ |a₁| + |b₁| := add_nonneg (abs_nonneg a₁) (abs_nonneg b₁)
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def nvProjX (k : Fin 2) : JointSpace 2 2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

private noncomputable def nvProjY (k : Fin 2) : JointSpace 2 2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

private lemma nvProjX_apply (k : Fin 2) (z : JointSpace 2 2) : nvProjX k z = z.fst k := rfl
private lemma nvProjY_apply (k : Fin 2) (z : JointSpace 2 2) : nvProjY k z = z.snd k := rfl

private lemma quad22_smooth (c₀ b₀ b₁ d : ℝ) :
    ContDiff ℝ 1 (fun z : JointSpace 2 2 ↦
      (z.fst 0 - c₀) ^ 2 + (z.fst 1) ^ 2 + b₀ * z.snd 0 + b₁ * z.snd 1 + d) ∧
    ConvexOn ℝ Set.univ (fun z : JointSpace 2 2 ↦
      (z.fst 0 - c₀) ^ 2 + (z.fst 1) ^ 2 + b₀ * z.snd 0 + b₁ * z.snd 1 + d) := by
  let φ : JointSpace 2 2 → ℝ := fun z ↦
    (z.fst 0 - c₀) ^ 2 + (z.fst 1) ^ 2 + b₀ * z.snd 0 + b₁ * z.snd 1 + d
  let Dφ : JointSpace 2 2 → (JointSpace 2 2 →L[ℝ] ℝ) := fun z ↦
    (2 * (z.fst 0 - c₀)) • nvProjX 0 + (2 * z.fst 1) • nvProjX 1 +
      b₀ • nvProjY 0 + b₁ • nvProjY 1
  have hhas : ∀ z : JointSpace 2 2, HasFDerivAt φ (Dφ z) z := fun z ↦ by
    have h0 : HasFDerivAt (fun w : JointSpace 2 2 ↦ (nvProjX 0 w - c₀) ^ 2)
        ((2 * (z.fst 0 - c₀)) • nvProjX 0) z := by
      have hp := (((nvProjX 0).hasFDerivAt (x := z)).sub_const c₀).pow 2
      have he : (2 • ((nvProjX 0 z - c₀) ^ (2 - 1))) • nvProjX 0 =
          (2 * (z.fst 0 - c₀)) • nvProjX 0 := by
        rw [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, nvProjX_apply]
      rw [← he]
      exact hp
    have h1 : HasFDerivAt (fun w : JointSpace 2 2 ↦ (nvProjX 1 w) ^ 2)
        ((2 * z.fst 1) • nvProjX 1) z := by
      have hp := ((nvProjX 1).hasFDerivAt (x := z)).pow 2
      have he : (2 • ((nvProjX 1 z) ^ (2 - 1))) • nvProjX 1 = (2 * z.fst 1) • nvProjX 1 := by
        rw [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, nvProjX_apply]
      rw [← he]
      exact hp
    have hy0 : HasFDerivAt (fun w : JointSpace 2 2 ↦ b₀ * nvProjY 0 w) (b₀ • nvProjY 0) z :=
      (nvProjY 0).hasFDerivAt.const_mul b₀
    have hy1 : HasFDerivAt (fun w : JointSpace 2 2 ↦ b₁ * nvProjY 1 w) (b₁ • nvProjY 1) z :=
      (nvProjY 1).hasFDerivAt.const_mul b₁
    exact (((h0.add h1).add hy0).add hy1).add_const d
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun z ↦ (hhas z).differentiableAt, ?_⟩,
    ⟨convex_univ, fun z₁ _ z₂ _ u v hu hv huv ↦ ?_⟩⟩
  · rw [show fderiv ℝ φ = Dφ from funext fun z ↦ (hhas z).fderiv]
    exact ((((continuous_const.mul ((nvProjX 0).continuous.sub continuous_const)).smul
        continuous_const).add
      ((continuous_const.mul (nvProjX 1).continuous).smul continuous_const)).add
      continuous_const).add continuous_const
  · obtain rfl : v = 1 - u := eq_sub_of_add_eq' huv
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, WithLp.add_fst, WithLp.add_snd,
      WithLp.smul_fst, WithLp.smul_snd]
    have hq0 : 0 ≤ u * (1 - u) * (z₁.fst 0 - z₂.fst 0) ^ 2 := by positivity
    have hq1 : 0 ≤ u * (1 - u) * (z₁.fst 1 - z₂.fst 1) ^ 2 := by positivity
    linarith

/-- Smooth standing assumptions `IsSmoothMINLPStanding` hold for `(nvf, nvg, nvX, nvY)`. -/
theorem nv_isSmoothMINLPStanding : IsSmoothMINLPStanding nvf nvg nvX nvY := by
  have hf_sc := quad22_smooth 0 (-1) (-2) 0
  have hg0_sc := quad22_smooth 0 1 1 (-5 / 2)
  have hg1_sc := quad22_smooth 1 3 0 (-1)
  have hf_eq : nvf = fun z : JointSpace 2 2 ↦
      (z.fst 0 - 0) ^ 2 + (z.fst 1) ^ 2 + (-1) * z.snd 0 + (-2) * z.snd 1 + 0 := by
    ext z; simp only [nvf_apply, sub_zero, add_zero]; ring
  have hg0_eq : nvg 0 = fun z : JointSpace 2 2 ↦
      (z.fst 0 - 0) ^ 2 + (z.fst 1) ^ 2 + 1 * z.snd 0 + 1 * z.snd 1 + (-5 / 2) := by
    ext z; simp only [nvg_zero, sub_zero, one_mul]; ring
  have hg1_eq : nvg 1 = fun z : JointSpace 2 2 ↦
      (z.fst 0 - 1) ^ 2 + (z.fst 1) ^ 2 + 3 * z.snd 0 + 0 * z.snd 1 + (-1) := by
    ext z; simp only [nvg_one, zero_mul, add_zero]; ring
  have hX_pb := box2_poly_bd 0 2 0 2
  have hY_pb := box2_poly_bd 0 1 0 1
  have hX_ne : nvX.Nonempty := ⟨nvVec2 0 0, by simp [mem_nvX_iff]⟩
  refine isSmoothMINLPStanding_iff.2 ⟨isMINLPStanding_iff.2 ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_,
      hX_pb.1, hX_ne, hX_pb.2, hY_pb.1⟩, ?_, fun i ↦ ?_⟩
  · rw [hf_eq]; exact hf_sc.2
  · rw [hf_eq]; exact hf_sc.1.continuous
  · fin_cases i <;> dsimp only
    · change ConvexOn ℝ Set.univ (nvg 0); rw [hg0_eq]; exact hg0_sc.2
    · change ConvexOn ℝ Set.univ (nvg 1); rw [hg1_eq]; exact hg1_sc.2
  · fin_cases i <;> dsimp only
    · change Continuous (nvg 0); rw [hg0_eq]; exact hg0_sc.1.continuous
    · change Continuous (nvg 1); rw [hg1_eq]; exact hg1_sc.1.continuous
  · rw [hf_eq]; exact hf_sc.1
  · fin_cases i <;> dsimp only
    · change ContDiff ℝ 1 (nvg 0); rw [hg0_eq]; exact hg0_sc.1
    · change ContDiff ℝ 1 (nvg 1); rw [hg1_eq]; exact hg1_sc.1

private lemma nv_intSubset_cases {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ intSubset nvY) :
    y = nvVec2 0 0 ∨ y = nvVec2 0 1 ∨ y = nvVec2 1 0 ∨ y = nvVec2 1 1 := by
  obtain ⟨hyY, hyint⟩ := mem_intSubset_iff.1 hy
  rw [mem_nvY_iff] at hyY
  obtain ⟨k₀, hk₀⟩ := (isIntegralVec_iff.1 hyint) 0
  obtain ⟨k₁, hk₁⟩ := (isIntegralVec_iff.1 hyint) 1
  have h0_range : k₀ = 0 ∨ k₀ = 1 := by
    have : (0 : ℤ) ≤ k₀ := by exact_mod_cast hk₀ ▸ hyY.1.1
    have : k₀ ≤ 1 := by exact_mod_cast hk₀ ▸ hyY.1.2
    omega
  have h1_range : k₁ = 0 ∨ k₁ = 1 := by
    have : (0 : ℤ) ≤ k₁ := by exact_mod_cast hk₁ ▸ hyY.2.1
    have : k₁ ≤ 1 := by exact_mod_cast hk₁ ▸ hyY.2.2
    omega
  have hmk : ∀ {a b : ℝ}, y 0 = a → y 1 = b → y = nvVec2 a b := fun ha hb ↦
    PiLp.ext fun j ↦ by fin_cases j <;> simp [nvVec2_zero, nvVec2_one, ha, hb]
  rcases h0_range with rfl | rfl <;> rcases h1_range with rfl | rfl
  · exact Or.inl (hmk (by simpa using hk₀) (by simpa using hk₁))
  · exact Or.inr (Or.inl (hmk (by simpa using hk₀) (by simpa using hk₁)))
  · exact Or.inr (Or.inr (Or.inl (hmk (by simpa using hk₀) (by simpa using hk₁))))
  · exact Or.inr (Or.inr (Or.inr (hmk (by simpa using hk₀) (by simpa using hk₁))))

private lemma nvVec2_mem_intSubset {s t : ℤ} (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    nvVec2 (s : ℝ) (t : ℝ) ∈ intSubset nvY := by
  refine mem_intSubset_iff.2 ⟨mem_nvY_iff.2 ⟨?_, ?_⟩, isIntegralVec_iff.2 fun k ↦ ?_⟩
  · rcases hs with rfl | rfl <;> norm_num [nvVec2_zero]
  · rcases ht with rfl | rfl <;> norm_num [nvVec2_one]
  · fin_cases k <;> [exact ⟨s, by simp⟩; exact ⟨t, by simp⟩]

private lemma nvVec2_00_mem : nvVec2 0 0 ∈ intSubset nvY := by
  simpa using nvVec2_mem_intSubset (Or.inl rfl) (Or.inl rfl)

private lemma nvVec2_01_mem : nvVec2 0 1 ∈ intSubset nvY := by
  simpa using nvVec2_mem_intSubset (Or.inl rfl) (Or.inr rfl)

private lemma nvVec2_10_mem : nvVec2 1 0 ∈ intSubset nvY := by
  simpa using nvVec2_mem_intSubset (Or.inr rfl) (Or.inl rfl)

private lemma nvVec2_11_mem : nvVec2 1 1 ∈ intSubset nvY := by
  simpa using nvVec2_mem_intSubset (Or.inr rfl) (Or.inr rfl)

/-- Finiteness and nonemptiness of `intSubset nvY = {(0,0), (0,1), (1,0), (1,1)}`. -/
theorem nv_intSubset_finite_nonempty : (intSubset nvY).Finite ∧ (intSubset nvY).Nonempty := by
  refine ⟨(((Set.finite_singleton (nvVec2 0 0)).insert (nvVec2 0 1)).insert
      (nvVec2 1 0)).insert (nvVec2 1 1) |>.subset fun y hy ↦ ?_,
    ⟨nvVec2 0 0, nvVec2_00_mem⟩⟩
  rcases nv_intSubset_cases hy with rfl | rfl | rfl | rfl <;> simp

/-- Classification of feasible and infeasible integer points: `(0, 0), (0, 1) ∈ T` and
`(1, 0), (1, 1) ∈ S`, and Slater condition `(A1)` holds for all `y ∈ T`. -/
theorem nv_branch_and_slater :
    nvVec2 0 0 ∈ feasibleYSet nvg nvX nvY ∧
    nvVec2 0 1 ∈ feasibleYSet nvg nvX nvY ∧
    nvVec2 1 0 ∈ infeasibleYSet nvg nvX nvY ∧
    nvVec2 1 1 ∈ infeasibleYSet nvg nvX nvY ∧
    HasMINLPSlater nvg nvX nvY := by
  have hx10 : nvVec2 1 0 ∈ nvX := by simp [mem_nvX_iff]
  have hsl_00 : ∀ i : Fin 2, nvg i (WithLp.toLp 2 (nvVec2 1 0, nvVec2 0 0)) < 0 := fun i ↦ by
    fin_cases i
    · simp [nvg_zero]; norm_num
    · simp [nvg_one]
  have hsl_01 : ∀ i : Fin 2, nvg i (WithLp.toLp 2 (nvVec2 1 0, nvVec2 0 1)) < 0 := fun i ↦ by
    fin_cases i
    · simp [nvg_zero]; norm_num
    · simp [nvg_one]
  have h10_inf : nvVec2 1 0 ∈ infeasibleYSet nvg nvX nvY :=
    mem_infeasibleYSet_iff.2 ⟨nvVec2_10_mem, fun ⟨_, hx⟩ ↦ by
      have h1 := (mem_nlpFeasibleSet_iff.1 hx).2 1
      simp only [nvg_one, WithLp.toLp_fst, WithLp.toLp_snd, nvVec2_zero] at h1
      nlinarith⟩
  have h11_inf : nvVec2 1 1 ∈ infeasibleYSet nvg nvX nvY :=
    mem_infeasibleYSet_iff.2 ⟨nvVec2_11_mem, fun ⟨_, hx⟩ ↦ by
      have h1 := (mem_nlpFeasibleSet_iff.1 hx).2 1
      simp only [nvg_one, WithLp.toLp_fst, WithLp.toLp_snd, nvVec2_zero] at h1
      nlinarith⟩
  refine ⟨mem_feasibleYSet_iff.2
      ⟨nvVec2_00_mem, ⟨nvVec2 1 0, mem_nlpFeasibleSet_iff.2 ⟨hx10, fun i ↦ (hsl_00 i).le⟩⟩⟩,
    mem_feasibleYSet_iff.2
      ⟨nvVec2_01_mem, ⟨nvVec2 1 0, mem_nlpFeasibleSet_iff.2 ⟨hx10, fun i ↦ (hsl_01 i).le⟩⟩⟩,
    h10_inf, h11_inf, hasMINLPSlater_iff.2 fun y hy ↦ ?_⟩
  rcases nv_intSubset_cases (mem_feasibleYSet_iff.1 hy).1 with rfl | rfl | rfl | rfl
  · exact hasSlaterCondition_iff.2 ⟨nvVec2 1 0, hx10, hsl_00⟩
  · exact hasSlaterCondition_iff.2 ⟨nvVec2 1 0, hx10, hsl_01⟩
  · exfalso
    obtain ⟨x, hx⟩ := (mem_feasibleYSet_iff.1 hy).2
    have h1 := (mem_nlpFeasibleSet_iff.1 hx).2 1
    simp only [nvg_one, WithLp.toLp_fst, WithLp.toLp_snd, nvVec2_zero] at h1
    nlinarith
  · exfalso
    obtain ⟨x, hx⟩ := (mem_feasibleYSet_iff.1 hy).2
    have h1 := (mem_nlpFeasibleSet_iff.1 hx).2 1
    simp only [nvg_one, WithLp.toLp_fst, WithLp.toLp_snd, nvVec2_zero] at h1
    nlinarith

/-- Exact global MINLP optimum `z* = ((0, 0), (0, 1))` with objective value `-2`, where
constraint `g₀` is strictly inactive (`g₀(z*) = -3/2 < 0`) and nonlinear constraint `g₁` is
active (`g₁(z*) = 0`). -/
theorem nv_isMINLPOptimal :
    let zStar : JointSpace 2 2 := WithLp.toLp 2 (nvVec2 0 0, nvVec2 0 1)
    IsMINLPOptimal nvf nvg nvX nvY zStar ∧
    0 ∈ inactiveIndices nvg (nvVec2 0 0) (nvVec2 0 1) ∧
    1 ∈ activeIndices nvg (nvVec2 0 0) (nvVec2 0 1) := by
  intro zStar
  refine ⟨isMINLPOptimal_iff.2 ⟨mem_minlpFeasibleSet_iff.2 ⟨?_, ?_, fun i ↦ ?_⟩, fun z hz ↦ ?_⟩,
    mem_inactiveIndices_iff.2 (by simp [nvg_zero]; norm_num),
    mem_activeIndices_iff.2 (by simp [nvg_one])⟩
  · simp [zStar, mem_nvX_iff]
  · exact nvVec2_01_mem
  · fin_cases i
    · simp [zStar, nvg_zero]; norm_num
    · simp [zStar, nvg_one]
  · obtain ⟨_, hzY, hzg⟩ := mem_minlpFeasibleSet_iff.1 hz
    have hnot1 : ∀ b : ℝ, z.snd ≠ nvVec2 1 b := fun b heq ↦ by
      have h1 := hzg 1
      rw [nvg_one, heq] at h1
      simp only [nvVec2_zero] at h1
      nlinarith
    have hy_cases : z.snd = nvVec2 0 0 ∨ z.snd = nvVec2 0 1 := by
      rcases nv_intSubset_cases hzY with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnot1 0)
      · exact absurd h (hnot1 1)
    rcases hy_cases with hy | hy <;>
      · change nvf zStar ≤ nvf z
        rw [nvf_apply, nvf_apply, hy]
        simp only [zStar, WithLp.toLp_fst, WithLp.toLp_snd, nvVec2_zero, nvVec2_one]
        nlinarith [sq_nonneg (z.fst 0), sq_nonneg (z.fst 1)]

/-! ### 3. Joint Non-Vacuity Theorem Across All Main Formulations -/

/-- **Non-vacuity verification (`nonvacuous_nonlinear_minlp_2d`)**: constructs a concrete
2-dimensional nonlinear multi-constraint convex MINLP (`n = 2`, `p = 2`, `m = 2`) where:
- `IsSmoothMINLPStanding`, `HasMINLPSlater`, `(intSubset Y).Finite`, and `(intSubset Y).Nonempty`
  all hold jointly;
- both `feasibleYSet` and `infeasibleYSet` are nonempty (`T` and `S` both exercised);
- the global MINLP optimum has nonempty active and inactive constraint indices; and
- the main theorems (`thm_3_2`, `thm_3_3_finite_termination`, `smoothNewMaster_equiv_minlp`,
  `classicOAMaster_equiv_minlp`, `thm_alg2_finite_termination`, and `thm_alg3_finite_termination`)
  all instantiate to produce concrete terminating runs and exact optimal master equivalences
  matching `z* = ((0, 0), (0, 1))`. -/
theorem nonvacuous_nonlinear_minlp_2d :
    ∃ (f : JointSpace 2 2 → ℝ) (g : Fin 2 → JointSpace 2 2 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 2))) (zOpt : JointSpace 2 2),
      IsSmoothMINLPStanding f g X Y ∧
      HasMINLPSlater g X Y ∧
      (intSubset Y).Finite ∧
      (intSubset Y).Nonempty ∧
      (feasibleYSet g X Y).Nonempty ∧
      (infeasibleYSet g X Y).Nonempty ∧
      IsMINLPOptimal f g X Y zOpt ∧
      (activeIndices g zOpt.fst zOpt.snd).Nonempty ∧
      (inactiveIndices g zOpt.fst zOpt.snd).Nonempty ∧
      (∃ (xT alpha : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
         (beta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
         (xiT : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
         (etaT : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
         (rho : EuclideanSpace ℝ (Fin 2) → ℝ)
         (xS : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
         (xiS : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
         (etaS : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
         (run : Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) (K : ℕ),
         minlpOptVal f g X Y = mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
         relaxedMPSet f g X Y (run.Tk K) (run.Sk K) xT alpha beta xiT etaT rho xS xiS etaS = ∅ ∧
         ∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar))) ∧
      (∃ (xT xS : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
         (run2 : Alg2Run f g X Y xT xS) (K2 : ℕ)
         (run3 : Alg3Run f g X Y xT xS) (K3 : ℕ),
         minlpOptVal f g X Y = smoothNewMasterOptVal f g X Y xT xS ∧
         minlpOptVal f g X Y = classicOAMasterOptVal f g X Y xT xS ∧
         smoothNewMPSet f g X Y (run2.Tk K2) (run2.Sk K2) xT xS = ∅ ∧
         (∃ yStar2 ∈ run2.Tk K2, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar2, yStar2))) ∧
         classicOAMPSet f g X Y (run3.Tk K3) (run3.Sk K3) xT xS = ∅ ∧
         (∃ yStar3 ∈ run3.Tk K3, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar3, yStar3)))) := by
  have hsm := nv_isSmoothMINLPStanding
  have hsl := nv_branch_and_slater.2.2.2.2
  have hYfn := nv_intSubset_finite_nonempty
  have hopt := nv_isMINLPOptimal
  have hne_feas : minlpFeasibleSet nvg nvX nvY ≠ ∅ :=
    Set.nonempty_iff_ne_empty.1 ⟨_, (isMINLPOptimal_iff.1 hopt.1).1⟩
  obtain ⟨xT, alpha, xS, beta, xiT, xiS, etaT, etaS, rho, hT, hrho, hS⟩ :=
    exists_valid_oa_data_of_slater hsm.toMINLPStanding hsl
  have hT_opt : ∀ yJ ∈ feasibleYSet nvg nvX nvY, IsNLPOptimal nvf nvg nvX yJ (xT yJ) :=
    fun yJ hyJ ↦ (hT yJ hyJ).1
  have hT_kkt : ∀ yJ ∈ feasibleYSet nvg nvX nvY, ∃ lam : Fin 2 → ℝ,
      IsFeasibleKKT nvf nvg nvX (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ) :=
    fun yJ hyJ ↦ (hT yJ hyJ).2
  have hS_in : ∀ yL ∈ infeasibleYSet nvg nvX nvY, xS yL ∈ nvX :=
    fun yL hyL ↦ (isInfeasOpt_iff.1 (hS yL hyL).1).1
  have hS_kkt : ∀ yL ∈ infeasibleYSet nvg nvX nvY, ∃ lam : Fin 2 → ℝ,
      IsInfeasibleKKT nvg nvX (xS yL) yL lam (xiS yL) (etaS yL) :=
    fun yL hyL ↦ (hS yL hyL).2
  have hmpeq := (thm_3_2 hsm.toMINLPStanding hYfn.1 hT_opt hT_kkt hrho hS_in hS_kkt).1
  obtain ⟨run1⟩ := exists_alg1Run nvf nvg nvX nvY hsm.toMINLPStanding.isCompact_X hYfn.1 hYfn.2
    xT alpha beta xiT etaT rho xS xiS etaS
  obtain ⟨K1, hK1_empty, hK1_res⟩ := thm_3_3_finite_termination hsm.toMINLPStanding hYfn.1
    hT_opt hT_kkt hrho hS_in hS_kkt run1
  obtain ⟨yStar1, hyStar1⟩ : ∃ yStar ∈ run1.Tk K1,
      IsMINLPOptimal nvf nvg nvX nvY (WithLp.toLp 2 (xT yStar, yStar)) :=
    hK1_res.elim (fun h ↦ absurd h.2 hne_feas) id
  have hT_ex : ∀ yJ : EuclideanSpace ℝ (Fin 2), ∃ xJ : EuclideanSpace ℝ (Fin 2),
      yJ ∈ feasibleYSet nvg nvX nvY → IsNLPOptimal nvf nvg nvX yJ xJ ∧
        ∃ lam : Fin 2 → ℝ, IsSmoothFeasibleKKT nvf nvg nvX xJ yJ lam := fun yJ ↦ by
    by_cases hyJ : yJ ∈ feasibleYSet nvg nvX nvY
    · obtain ⟨xJ, hxJ⟩ := exists_isNLPOptimal_of_mem_feasibleYSet hsm.toMINLPStanding hyJ
      obtain ⟨lam, hlam⟩ := exists_isSmoothFeasibleKKT_of_isNLPOptimal hsm hsl hyJ hxJ
      exact ⟨xJ, fun _ ↦ ⟨hxJ, lam, hlam⟩⟩
    · exact ⟨0, fun h ↦ absurd h hyJ⟩
  have hS_ex : ∀ yL : EuclideanSpace ℝ (Fin 2), ∃ xL : EuclideanSpace ℝ (Fin 2),
      yL ∈ infeasibleYSet nvg nvX nvY → IsInfeasOpt nvg nvX yL xL ∧
        ∃ lam : Fin 2 → ℝ, IsSmoothInfeasibleKKT nvg nvX xL yL lam := fun yL ↦ by
    by_cases hyL : yL ∈ infeasibleYSet nvg nvX nvY
    · obtain ⟨xL, hxL⟩ := hsm.toMINLPStanding.exists_isInfeasOpt yL
      obtain ⟨lam, hlam⟩ := exists_isSmoothInfeasibleKKT_of_isInfeasOpt hsm hxL
      exact ⟨xL, fun _ ↦ ⟨hxL, lam, hlam⟩⟩
    · exact ⟨0, fun h ↦ absurd h hyL⟩
  choose xTs hxTs using hT_ex
  choose xSs hxSs using hS_ex
  have hTs_opt : ∀ yJ ∈ feasibleYSet nvg nvX nvY, IsNLPOptimal nvf nvg nvX yJ (xTs yJ) :=
    fun yJ hyJ ↦ (hxTs yJ hyJ).1
  have hTs_kkt : ∀ yJ ∈ feasibleYSet nvg nvX nvY, ∃ lam : Fin 2 → ℝ,
      IsSmoothFeasibleKKT nvf nvg nvX (xTs yJ) yJ lam := fun yJ hyJ ↦ (hxTs yJ hyJ).2
  have hSs_in : ∀ yL ∈ infeasibleYSet nvg nvX nvY, xSs yL ∈ nvX :=
    fun yL hyL ↦ (isInfeasOpt_iff.1 (hxSs yL hyL).1).1
  have hSs_kkt : ∀ yL ∈ infeasibleYSet nvg nvX nvY, ∃ lam : Fin 2 → ℝ,
      IsSmoothInfeasibleKKT nvg nvX (xSs yL) yL lam := fun yL hyL ↦ (hxSs yL hyL).2
  have hsm_eq := (smoothNewMaster_equiv_minlp hsm hYfn.1 hTs_opt hTs_kkt hSs_in hSs_kkt).1
  have hcl_eq := (classicOAMaster_equiv_minlp hsm hTs_opt hTs_kkt hSs_in hSs_kkt).1
  obtain ⟨run2⟩ := exists_alg2Run nvf nvg nvX nvY hsm.toMINLPStanding.isCompact_X hYfn.1 hYfn.2
    xTs xSs
  obtain ⟨K2, hK2_empty, hK2_res⟩ :=
    thm_alg2_finite_termination hsm hYfn.1 hTs_opt hTs_kkt hSs_in hSs_kkt run2
  obtain ⟨yStar2, hyStar2⟩ : ∃ yStar2 ∈ run2.Tk K2,
      IsMINLPOptimal nvf nvg nvX nvY (WithLp.toLp 2 (xTs yStar2, yStar2)) :=
    hK2_res.elim (fun h ↦ absurd h.2 hne_feas) id
  obtain ⟨run3⟩ := exists_alg3Run nvf nvg nvX nvY hsm.toMINLPStanding.isCompact_X hYfn.1 hYfn.2
    xTs xSs
  obtain ⟨K3, hK3_empty, hK3_res⟩ :=
    thm_alg3_finite_termination hsm hYfn.1 hTs_opt hTs_kkt hSs_in hSs_kkt run3
  obtain ⟨yStar3, hyStar3⟩ : ∃ yStar3 ∈ run3.Tk K3,
      IsMINLPOptimal nvf nvg nvX nvY (WithLp.toLp 2 (xTs yStar3, yStar3)) :=
    hK3_res.elim (fun h ↦ absurd h.2 hne_feas) id
  exact ⟨nvf, nvg, nvX, nvY, WithLp.toLp 2 (nvVec2 0 0, nvVec2 0 1), hsm, hsl, hYfn.1, hYfn.2,
    ⟨nvVec2 0 0, nv_branch_and_slater.1⟩, ⟨nvVec2 1 0, nv_branch_and_slater.2.2.1⟩,
    hopt.1, ⟨1, hopt.2.2⟩, ⟨0, hopt.2.1⟩,
    ⟨xT, alpha, beta, xiT, etaT, rho, xS, xiS, etaS, run1, K1, hmpeq, hK1_empty, yStar1, hyStar1⟩,
    ⟨xTs, xSs, run2, K2, run3, K3, hsm_eq, hcl_eq, hK2_empty, ⟨yStar2, hyStar2⟩, hK3_empty,
      ⟨yStar3, hyStar3⟩⟩⟩

end Papers.arxiv_2602_04122
