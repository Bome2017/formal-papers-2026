module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2609_30049.MatrixKernels
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar Physical Benchmark Models and Manufactured Solutions (Sections 6.1–6.3)

This module formalizes Sections 6.1–6.3 (`\label{sec:numerical-experiments}`, lines 2120–2341) of
Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 6.1 (2D Poisson benchmark, Eq. `(6.1)`)**: `poissonManufacturedSol2D`,
  `poissonManufacturedForcing2D`, `contDiff_poissonManufacturedSol2D`, boundary vanishing,
  and strong 2D Poisson PDE `poissonManufacturedSol2D_pde` (`neg_trace_hessianMatrix_*`).
* **Section 6.2 (Semilinear elliptic problem)**: `semilinearEnergyDensity`, strict convexity,
  gradient coercivity, and `semilinearManufacturedSol2D_pde`.
* **Section 6.3 (`p`-Laplace problem & cusp solution, Eq. `(6.2)`)**: `pLaplaceEnergyDensity`,
  strict/joint convexity, `pLaplaceFunctional_coercive_w1p0`, and `pLaplaceNonsmoothSol`
  (`C^1`, boundary vanishing on `[-1, 1]^2`, `¬ ContDiff ℝ 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30049

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Set TauCeti TopologicalSpace
open Topology
open scoped ENNReal NNReal

/-! ### Private calculus, convexity, and domain helpers -/

section Helpers

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_sin_mul_coord {d : ℕ} (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (c * y i))
      ((c * Real.cos (c * x i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * x i) * c) (x i) :=
    (Real.hasDerivAt_sin (c * x i)).comp (x i) (by
      simpa using (hasDerivAt_id (x i)).const_mul c)
  refine (h1.comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_cos_mul_coord {d : ℕ} (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (c * y i))
      (-(c * Real.sin (c * x i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-Real.sin (c * x i) * c) (x i) :=
    (Real.hasDerivAt_cos (c * x i)).comp (x i) (by
      simpa using (hasDerivAt_id (x i)).const_mul c)
  refine (h1.comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma proj_single_apply {d : ℕ} (i j : Fin d) :
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
  simp [PiLp.single_apply]

private lemma contDiff_sin_mul_coord {d : ℕ} (c : ℝ) (i : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (c * y i)) :=
  Real.contDiff_sin.comp
    (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

private lemma contDiff_cos_mul_coord {d : ℕ} (c : ℝ) (i : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (c * y i)) :=
  Real.contDiff_cos.comp
    (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

private lemma mem_frontier_box_finTwo {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Ioo a b}) :
    (x 0 = a ∨ x 0 = b) ∨ (x 1 = a ∨ x 1 = b) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i : Fin 2, y i ∈ Ioo a b}
  have hS_open : IsOpen S := by
    rw [show S = ⋂ i : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ⁻¹' Ioo a b by
      ext y; simp [S]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Icc a b} := by
    rw [show {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Icc a b} =
        ⋂ i : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ⁻¹' Icc a b by ext y; simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hx_cl : ∀ i : Fin 2, x i ∈ Icc a b :=
    (hcl.closure_subset_iff.mpr fun y hy i ↦
      Ioo_subset_Icc_self (by simpa [S] using hy i)) hx.1
  have hx_not : ¬ ∀ i : Fin 2, x i ∈ Ioo a b := by
    have hx' : x ∈ closure S \ S := by rwa [← hS_open.frontier_eq]
    exact hx'.2
  push Not at hx_not
  obtain ⟨i, hi⟩ := hx_not
  have hbound : x i = a ∨ x i = b := by
    have hle := hx_cl i
    rcases lt_or_eq_of_le hle.1 with ha | ha
    · rcases lt_or_eq_of_le hle.2 with hb | hb
      · exact absurd ⟨ha, hb⟩ hi
      · exact Or.inr hb
    · exact Or.inl ha.symm
  fin_cases i <;> [exact Or.inl hbound; exact Or.inr hbound]

private lemma strictConvexOn_innerProduct_norm_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ univ (fun v : H ↦ ‖v‖ ^ q) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hle : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  rcases ne_or_eq ‖x‖ ‖y‖ with hn | hn
  · calc ‖a • x + b • y‖ ^ q ≤ (a * ‖x‖ + b * ‖y‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hle hq0.le
      _ < a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 (norm_nonneg y))
              hn ha hb hab
  · have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hpar : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have hsub : a • x + b • y = x - b • (x - y) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1, sub_smul, one_smul, smul_sub]
        abel
      have hid := norm_sub_sq_real x (b • (x - y))
      have hdot : ⟪x, x - y⟫_ℝ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
        have h1 := norm_sub_sq_real x y
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by rw [hn]
        linarith [inner_sub_right (𝕜 := ℝ) x x y, real_inner_self_eq_norm_sq (F := H) x]
      rw [hsub, hid, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right, hdot]
      have ha1 : a = 1 - b := by linarith
      rw [hn, ha1]
      ring
    have hlt_sq : ‖a • x + b • y‖ ^ 2 < ‖x‖ ^ 2 := by
      have heq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hn, ← add_mul, hab, one_mul]
      have hpos_ab : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hxy_pos
      linarith
    have hlt : ‖a • x + b • y‖ < ‖x‖ := by
      nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x]
    calc ‖a • x + b • y‖ ^ q < ‖x‖ ^ q := Real.rpow_lt_rpow (norm_nonneg _) hlt hq0
      _ = a * ‖x‖ ^ q + b * ‖y‖ ^ q := by rw [← hn, ← add_mul, hab, one_mul]

private lemma hasDerivAt_abs_rpow {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ β) (β * Real.sign t * |t| ^ (β - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ β) =ᶠ[𝓝 t] fun s ↦ (-s) ^ β := by
      filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]
    have hd := (@Real.hasDerivAt_rpow_const (-t) β
      (Or.inl (neg_ne_zero.mpr ht.ne))).comp t (hasDerivAt_id t).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
    simp only [abs_zero, Real.zero_rpow hβ0.ne', Real.sign_zero, mul_zero, sub_zero,
      smul_eq_mul, zero_add]
    have hlim : Tendsto (fun h : ℝ ↦ Real.sign h * |h| ^ (β - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (β - 1)) 0 :=
        continuousAt_id.abs.rpow_const (Or.inr hβ1.le)
      have hsq : Tendsto (fun h : ℝ ↦ |h| ^ (β - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hβ1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
          (fun _ ↦ norm_nonneg _) fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases lt_trichotomy h 0 with hh | rfl | hh
      · simp [Real.sign_of_neg hh]
      · simp [Real.sign_zero, Real.zero_rpow hβ1.ne']
      · simp [Real.sign_of_pos hh]
    rw [show (0 : ℝ) * (0 : ℝ) ^ (β - 1) = 0 by ring]
    refine hlim.congr' (f₂ := fun t : ℝ ↦ t⁻¹ * |t| ^ β) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hdiv : |h| ^ β * |h|⁻¹ = |h| ^ (β - 1) := by
      rw [← Real.rpow_neg_one |h|, ← Real.rpow_add (abs_pos.mpr hh), sub_eq_add_neg]
    rcases lt_or_gt_of_ne hh with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul, ← hdiv, abs_of_neg hn, inv_neg, mul_neg, neg_neg,
        mul_comm h⁻¹]
    · rw [Real.sign_of_pos hp, one_mul, ← hdiv, abs_of_pos hp, mul_comm h⁻¹]
  · have hev : (fun s : ℝ ↦ |s| ^ β) =ᶠ[𝓝 t] fun s ↦ s ^ β := by
      filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]
    refine ((@Real.hasDerivAt_rpow_const t β
      (Or.inl ht.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_pos ht, abs_of_pos ht]; ring

private lemma contDiff_abs_rpow {β : ℝ} (hβ : 1 < β) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ β) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_abs_rpow hβ t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ |t| ^ β) = fun t ↦ β * Real.sign t * |t| ^ (β - 1) from
    funext fun t ↦ (hasDerivAt_abs_rpow hβ t).deriv, continuous_iff_continuousAt]
  intro t
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ContinuousAt.congr (f := fun s : ℝ ↦ -(β * (-s) ^ (β - 1)))
      ((continuousAt_const.mul ((continuousAt_id.neg).rpow_const
        (Or.inl (neg_ne_zero.mpr ht.ne)) :
          ContinuousAt (fun s : ℝ ↦ (-s) ^ (β - 1)) t)).neg) ?_
    filter_upwards [eventually_lt_nhds ht] with s hs
    rw [Real.sign_of_neg hs, abs_of_neg hs]; ring
  · rw [ContinuousAt, Real.sign_zero, mul_zero, zero_mul]
    have hlim : Tendsto (fun s : ℝ ↦ β * |s| ^ (β - 1)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ β * |s| ^ (β - 1)) 0 :=
        continuousAt_const.mul (continuousAt_id.abs.rpow_const (Or.inr hβ1.le))
      simpa [Real.zero_rpow hβ1.ne'] using hc.tendsto
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hβ),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    have hsign : |Real.sign s| ≤ 1 := by
      rcases lt_trichotomy s 0 with hs | rfl | hs <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
    have hp : 0 ≤ β * |s| ^ (β - 1) := mul_nonneg (zero_lt_one.trans hβ).le
      (Real.rpow_nonneg (abs_nonneg s) _)
    calc β * |Real.sign s| * |s| ^ (β - 1) = |Real.sign s| * (β * |s| ^ (β - 1)) := by ring
      _ ≤ 1 * (β * |s| ^ (β - 1)) := mul_le_mul_of_nonneg_right hsign hp
      _ = β * |s| ^ (β - 1) := one_mul _
  · refine ContinuousAt.congr (f := fun s : ℝ ↦ β * s ^ (β - 1))
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht.ne') :
        ContinuousAt (fun s : ℝ ↦ s ^ (β - 1)) t)) ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [Real.sign_of_pos hs, abs_of_pos hs]; ring

end Helpers

/-! ### Section 6.1: 2D Poisson Problem -/

section PoissonBenchmark

/-- Manufactured solution `u(x) = sin(π x₀) sin(π x₁) + 4 sin(4π x₀) sin(4π x₁)` on `[0, 1]^2`
(`Eq. (6.1)`, `eqn:Poisson-solution`). -/
def poissonManufacturedSol2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
    4 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)

theorem poissonManufacturedSol2D_def :
    poissonManufacturedSol2D = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        4 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  unfold poissonManufacturedSol2D; rfl

@[simp]
theorem poissonManufacturedSol2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonManufacturedSol2D x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        4 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  unfold poissonManufacturedSol2D; rfl

/-- Manufactured forcing `f(x) = -Δu(x)` for `poissonManufacturedSol2D` (`Section 6.1`). -/
def poissonManufacturedForcing2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
    128 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)

theorem poissonManufacturedForcing2D_def :
    poissonManufacturedForcing2D = fun x : EuclideanSpace ℝ (Fin 2) ↦
      2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        128 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  unfold poissonManufacturedForcing2D; rfl

@[simp]
theorem poissonManufacturedForcing2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonManufacturedForcing2D x =
      2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        128 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  unfold poissonManufacturedForcing2D; rfl

/-- `poissonManufacturedSol2D` is smooth (`ContDiff ℝ ⊤`) on `ℝ^2`. -/
theorem contDiff_poissonManufacturedSol2D : ContDiff ℝ ⊤ poissonManufacturedSol2D := by
  rw [poissonManufacturedSol2D_def]
  exact ((contDiff_sin_mul_coord Real.pi 0).mul (contDiff_sin_mul_coord Real.pi 1)).add
    ((contDiff_const.mul (contDiff_sin_mul_coord (4 * Real.pi) 0)).mul
      (contDiff_sin_mul_coord (4 * Real.pi) 1))

/-- `poissonManufacturedSol2D` vanishes on all four sides of `[0, 1]^2`. -/
theorem poissonManufacturedSol2D_eq_zero_of_boundary {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) : poissonManufacturedSol2D x = 0 := by
  have h4 : Real.sin (4 * Real.pi) = 0 := by simpa [mul_comm] using Real.sin_nat_mul_pi 4
  rcases hx with h | h | h | h <;> simp [poissonManufacturedSol2D_apply, h, h4]

/-- `poissonManufacturedSol2D` vanishes on the topological frontier of `(0, 1)^2`. -/
theorem poissonManufacturedSol2D_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Ioo (0 : ℝ) 1}) :
    poissonManufacturedSol2D x = 0 := by
  rcases mem_frontier_box_finTwo hx with (h | h) | (h | h) <;>
    exact poissonManufacturedSol2D_eq_zero_of_boundary (by tauto)

private lemma fderiv_poissonManufacturedSol2D_x0 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ poissonManufacturedSol2D x (EuclideanSpace.single 0 1) =
      Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        16 * Real.pi * Real.cos (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  have h1 := (hasFDerivAt_sin_mul_coord Real.pi 0 x).mul (hasFDerivAt_sin_mul_coord Real.pi 1 x)
  have h2 := ((hasFDerivAt_sin_mul_coord (4 * Real.pi) 0 x).const_mul 4).mul
    (hasFDerivAt_sin_mul_coord (4 * Real.pi) 1 x)
  have htot := h1.add h2
  have heq : (((fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y 0)) *
        fun y ↦ Real.sin (Real.pi * y 1)) +
      (fun y ↦ 4 * Real.sin (4 * Real.pi * y 0)) * fun y ↦ Real.sin (4 * Real.pi * y 1)) =
      poissonManufacturedSol2D := by
    ext y; simp [Pi.mul_apply, Pi.add_apply, mul_assoc]
  rw [← heq, htot.fderiv]; simp; ring

private lemma fderiv_poissonManufacturedSol2D_x1 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ poissonManufacturedSol2D x (EuclideanSpace.single 1 1) =
      Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) +
        16 * Real.pi * Real.sin (4 * Real.pi * x 0) * Real.cos (4 * Real.pi * x 1) := by
  have h1 := (hasFDerivAt_sin_mul_coord Real.pi 0 x).mul (hasFDerivAt_sin_mul_coord Real.pi 1 x)
  have h2 := ((hasFDerivAt_sin_mul_coord (4 * Real.pi) 0 x).const_mul 4).mul
    (hasFDerivAt_sin_mul_coord (4 * Real.pi) 1 x)
  have htot := h1.add h2
  have heq : (((fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y 0)) *
        fun y ↦ Real.sin (Real.pi * y 1)) +
      (fun y ↦ 4 * Real.sin (4 * Real.pi * y 0)) * fun y ↦ Real.sin (4 * Real.pi * y 1)) =
      poissonManufacturedSol2D := by
    ext y; simp [Pi.mul_apply, Pi.add_apply, mul_assoc]
  rw [← heq, htot.fderiv]; simp; ring

/-- Exact second partial derivative `∂₀² poissonManufacturedSol2D(x)`. -/
theorem fderiv2_poissonManufacturedSol2D_x0 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 0 1))
        x (EuclideanSpace.single 0 1) =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        64 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)) := by
  rw [show (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 0 1)) =
      fun z ↦ Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) +
        16 * Real.pi * Real.cos (4 * Real.pi * z 0) * Real.sin (4 * Real.pi * z 1) from
      funext fderiv_poissonManufacturedSol2D_x0]
  have h1 := ((hasFDerivAt_cos_mul_coord Real.pi 0 x).const_mul Real.pi).mul
    (hasFDerivAt_sin_mul_coord Real.pi 1 x)
  have h2 := ((hasFDerivAt_cos_mul_coord (4 * Real.pi) 0 x).const_mul (16 * Real.pi)).mul
    (hasFDerivAt_sin_mul_coord (4 * Real.pi) 1 x)
  have htot := h1.add h2
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) +
        16 * Real.pi * Real.cos (4 * Real.pi * z 0) * Real.sin (4 * Real.pi * z 1)) =
      ((fun y ↦ Real.pi * Real.cos (Real.pi * y 0)) * fun y ↦ Real.sin (Real.pi * y 1)) +
        (fun y ↦ 16 * Real.pi * Real.cos (4 * Real.pi * y 0)) *
          fun y ↦ Real.sin (4 * Real.pi * y 1) := by
    ext z; simp [Pi.mul_apply, Pi.add_apply, mul_assoc]
  rw [hfn, htot.fderiv]; simp; ring

/-- Exact second partial derivative `∂₁² poissonManufacturedSol2D(x)`. -/
theorem fderiv2_poissonManufacturedSol2D_x1 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 1 1) =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) +
        64 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)) := by
  rw [show (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 1 1)) =
      fun z ↦ Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) +
        16 * Real.pi * Real.sin (4 * Real.pi * z 0) * Real.cos (4 * Real.pi * z 1) from
      funext fderiv_poissonManufacturedSol2D_x1]
  have h1 := ((hasFDerivAt_sin_mul_coord Real.pi 0 x).const_mul Real.pi).mul
    (hasFDerivAt_cos_mul_coord Real.pi 1 x)
  have h2 := ((hasFDerivAt_sin_mul_coord (4 * Real.pi) 0 x).const_mul (16 * Real.pi)).mul
    (hasFDerivAt_cos_mul_coord (4 * Real.pi) 1 x)
  have htot := h1.add h2
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) +
        16 * Real.pi * Real.sin (4 * Real.pi * z 0) * Real.cos (4 * Real.pi * z 1)) =
      ((fun y ↦ Real.pi * Real.sin (Real.pi * y 0)) * fun y ↦ Real.cos (Real.pi * y 1)) +
        (fun y ↦ 16 * Real.pi * Real.sin (4 * Real.pi * y 0)) *
          fun y ↦ Real.cos (4 * Real.pi * y 1) := by
    ext z; simp [Pi.mul_apply, Pi.add_apply, mul_assoc]
  rw [hfn, htot.fderiv]; simp; ring

/-- **Strong 2D Poisson PDE (`Section 6.1`)**:
`-(∂₀² u + ∂₁² u) = poissonManufacturedForcing2D x` everywhere on `ℝ^2`. -/
theorem poissonManufacturedSol2D_pde (x : EuclideanSpace ℝ (Fin 2)) :
    -(fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 0 1))
        x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 1 1)) = poissonManufacturedForcing2D x := by
  rw [fderiv2_poissonManufacturedSol2D_x0, fderiv2_poissonManufacturedSol2D_x1,
    poissonManufacturedForcing2D_apply]
  ring

/-- Equivalent Hessian-trace form of the 2D Poisson PDE:
`-(∇² u(x)).trace = poissonManufacturedForcing2D x` everywhere on `ℝ^2`. -/
theorem neg_trace_hessianMatrix_poissonManufacturedSol2D (x : EuclideanSpace ℝ (Fin 2)) :
    -(hessianMatrix poissonManufacturedSol2D x).trace = poissonManufacturedForcing2D x := by
  have hdiff : Differentiable ℝ (fderiv ℝ poissonManufacturedSol2D) := fun s ↦
    ((contDiff_poissonManufacturedSol2D.of_le le_top).contDiffAt (x := s)).fderiv_right
      (m := 1) le_rfl |>.differentiableAt one_ne_zero
  dsimp only [Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_two, hessianMatrix_apply, hessianMatrix_apply,
    ← fderiv_clm_apply_const_apply (hdiff x), ← fderiv_clm_apply_const_apply (hdiff x)]
  exact poissonManufacturedSol2D_pde x

end PoissonBenchmark

/-! ### Section 6.2: Semilinear Elliptic Problem -/

section SemilinearBenchmark

/-- Semilinear elliptic integrand density
`G(x, u, ξ) = (1 / 2) ∑ j, ξ_j^2 + (1 / 4) u^4 - f(x) u` (`Section 6.2`, lines 2217–2223). -/
def semilinearEnergyDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ξ j ^ 2 + (1 / 4 : ℝ) * u ^ 4 - f x * u

theorem semilinearEnergyDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun (u : ℝ) (ξ : Fin d → ℝ) ↦ semilinearEnergyDensity f x u ξ) =
      fun u ξ ↦ (1 / 2 : ℝ) * ∑ j, ξ j ^ 2 + (1 / 4 : ℝ) * u ^ 4 - f x * u := by
  unfold semilinearEnergyDensity; rfl

@[simp]
theorem semilinearEnergyDensity_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) :
    semilinearEnergyDensity f x u ξ =
      (1 / 2 : ℝ) * ∑ j, ξ j ^ 2 + (1 / 4 : ℝ) * u ^ 4 - f x * u := by
  unfold semilinearEnergyDensity; rfl

/-- **Strict convexity of the semilinear elliptic energy density (`Condition C.2`)**:
for every `x`, `(u, ξ) ↦ semilinearEnergyDensity f x u ξ` is strictly convex. -/
theorem strictConvexOn_semilinearEnergyDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    StrictConvexOn ℝ univ (fun p : ℝ × (Fin d → ℝ) ↦ semilinearEnergyDensity f x p.1 p.2) := by
  refine ⟨convex_univ, fun ⟨u₁, ξ₁⟩ _ ⟨u₂, ξ₂⟩ _ hne a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, Pi.smul_apply, Pi.add_apply,
    semilinearEnergyDensity_apply]
  have hb_eq : b = 1 - a := by linarith
  have hgrad_gap :
      (a * ((1 / 2 : ℝ) * ∑ j, ξ₁ j ^ 2) + b * ((1 / 2 : ℝ) * ∑ j, ξ₂ j ^ 2)) -
        (1 / 2 : ℝ) * ∑ j, (a * ξ₁ j + b * ξ₂ j) ^ 2 =
        (1 / 2 : ℝ) * a * b * ∑ j, (ξ₁ j - ξ₂ j) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_eq]; ring
  have hpow4_gap :
      (a * ((1 / 4 : ℝ) * u₁ ^ 4) + b * ((1 / 4 : ℝ) * u₂ ^ 4)) -
        (1 / 4 : ℝ) * (a * u₁ + b * u₂) ^ 4 =
        (1 / 4 : ℝ) * a * b * ((u₁ ^ 2 - u₂ ^ 2) ^ 2 +
          (u₁ - u₂) ^ 2 * ((a * u₁ ^ 2 + b * u₂ ^ 2) + (a * u₁ + b * u₂) ^ 2)) := by
    rw [hb_eq]; ring
  have hgrad_nn : 0 ≤ (1 / 2 : ℝ) * a * b * ∑ j, (ξ₁ j - ξ₂ j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpow4_nn : 0 ≤ (1 / 4 : ℝ) * a * b * ((u₁ ^ 2 - u₂ ^ 2) ^ 2 +
      (u₁ - u₂) ^ 2 * ((a * u₁ ^ 2 + b * u₂ ^ 2) + (a * u₁ + b * u₂) ^ 2)) :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by positivity)))
  have hstrict : 0 < (1 / 2 : ℝ) * a * b * ∑ j, (ξ₁ j - ξ₂ j) ^ 2 +
      (1 / 4 : ℝ) * a * b * ((u₁ ^ 2 - u₂ ^ 2) ^ 2 +
        (u₁ - u₂) ^ 2 * ((a * u₁ ^ 2 + b * u₂ ^ 2) + (a * u₁ + b * u₂) ^ 2)) := by
    by_cases hu : u₁ = u₂
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp fun h ↦ hne (Prod.ext hu h)
      have hs : 0 < ∑ j, (ξ₁ j - ξ₂ j) ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)⟩
      linarith [mul_pos (by positivity : 0 < (1 / 2 : ℝ) * a * b) hs]
    · have hq : 0 < a * u₁ ^ 2 + b * u₂ ^ 2 := by
        by_cases h1 : u₁ = 0
        · subst h1; have := sq_pos_of_ne_zero (Ne.symm hu); positivity
        · have := sq_pos_of_ne_zero h1; positivity
      have hp : 0 < (1 / 4 : ℝ) * a * b * ((u₁ ^ 2 - u₂ ^ 2) ^ 2 +
          (u₁ - u₂) ^ 2 * ((a * u₁ ^ 2 + b * u₂ ^ 2) + (a * u₁ + b * u₂) ^ 2)) :=
        mul_pos (by positivity) (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu)) (by positivity)))
      linarith
  have hlin : a * (-(f x * u₁)) + b * (-(f x * u₂)) = -(f x * (a * u₁ + b * u₂)) := by ring
  linarith [hgrad_gap, hpow4_gap, hlin]

/-- **Pointwise gradient coercivity of `semilinearEnergyDensity`**:
`semilinearEnergyDensity f x u ξ ≥ (1 / 2) ∑ j, ξ_j^2 - (3 / 4) |f(x)|^{4/3}`. -/
theorem semilinearEnergyDensity_ge {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) :
    (1 / 2 : ℝ) * ∑ j, ξ j ^ 2 - (3 / 4 : ℝ) * |f x| ^ (4 / 3 : ℝ) ≤
      semilinearEnergyDensity f x u ξ := by
  have hyoung := Real.young_inequality (f x) u
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.HolderConjugate (4 / 3 : ℝ) 4)
  have hu4 : |u| ^ (4 : ℝ) = u ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hu4] at hyoung
  have hfu : f x * u ≤ |f x| * |u| := by rw [← abs_mul]; exact le_abs_self _
  have hfx : |f x| ^ (4 / 3 : ℝ) / (4 / 3 : ℝ) = (3 / 4 : ℝ) * |f x| ^ (4 / 3 : ℝ) := by ring
  rw [semilinearEnergyDensity_apply]
  linarith

/-- **Bounded-forcing coercivity (`Condition C.3`)**: if `|f x| ≤ M` on `s`, then
`(1 / 2) ∑ j, ξ_j^2 - (3 / 4) M^{4/3} ≤ semilinearEnergyDensity f x u ξ` on `s`. -/
theorem semilinearEnergyDensity_ge_of_abs_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hf : ∀ x ∈ s, |f x| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s) (u : ℝ) (ξ : Fin d → ℝ) :
    (1 / 2 : ℝ) * ∑ j, ξ j ^ 2 - (3 / 4 : ℝ) * M ^ (4 / 3 : ℝ) ≤
      semilinearEnergyDensity f x u ξ := by
  have hrpow : |f x| ^ (4 / 3 : ℝ) ≤ M ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (hf x hx) (by norm_num)
  linarith [semilinearEnergyDensity_ge f x u ξ]

/-- Manufactured forcing `f = -Δu + u^3` for the semilinear elliptic benchmark (`Section 6.2`). -/
def semilinearManufacturedForcing2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  poissonManufacturedForcing2D x + (poissonManufacturedSol2D x) ^ 3

theorem semilinearManufacturedForcing2D_def :
    semilinearManufacturedForcing2D = fun x ↦
      poissonManufacturedForcing2D x + (poissonManufacturedSol2D x) ^ 3 := by
  unfold semilinearManufacturedForcing2D; rfl

@[simp]
theorem semilinearManufacturedForcing2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    semilinearManufacturedForcing2D x =
      poissonManufacturedForcing2D x + (poissonManufacturedSol2D x) ^ 3 := by
  unfold semilinearManufacturedForcing2D; rfl

/-- **Exact semilinear elliptic PDE (`Section 6.2`)**: `-Δu(x) + u(x)^3 = f(x)` everywhere on
`ℝ^2` for `u = poissonManufacturedSol2D` and `f = semilinearManufacturedForcing2D`. -/
theorem semilinearManufacturedSol2D_pde (x : EuclideanSpace ℝ (Fin 2)) :
    -(fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 0 1))
        x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ fderiv ℝ poissonManufacturedSol2D z (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 1 1)) + (poissonManufacturedSol2D x) ^ 3 =
      semilinearManufacturedForcing2D x := by
  rw [poissonManufacturedSol2D_pde, semilinearManufacturedForcing2D_apply]

end SemilinearBenchmark

/-! ### Section 6.3: `p`-Laplace Problem and Nonsmooth Cusp Solution -/

section PLaplaceBenchmark

/-- `p`-Laplace variational energy density
`G(x, u, ξ) = (1 / p) (∑ j, ξ_j^2)^{p/2} - f(x) u` (`Section 6.3`, lines 2248–2250). -/
def pLaplaceEnergyDensity {d : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  (1 / p) * (∑ j, ξ j ^ 2) ^ (p / 2) - f x * u

theorem pLaplaceEnergyDensity_def {d : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun (u : ℝ) (ξ : Fin d → ℝ) ↦ pLaplaceEnergyDensity p f x u ξ) =
      fun u ξ ↦ (1 / p) * (∑ j, ξ j ^ 2) ^ (p / 2) - f x * u := by
  unfold pLaplaceEnergyDensity; rfl

@[simp]
theorem pLaplaceEnergyDensity_apply {d : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) :
    pLaplaceEnergyDensity p f x u ξ = (1 / p) * (∑ j, ξ j ^ 2) ^ (p / 2) - f x * u := by
  unfold pLaplaceEnergyDensity; rfl

private lemma sum_sq_rpow_half_eq_norm_rpow {d : ℕ} (p : ℝ) (ξ : Fin d → ℝ) :
    (∑ j, ξ j ^ 2) ^ (p / 2) = ‖WithLp.toLp 2 ξ‖ ^ p := by
  have hnorm_sq : ‖WithLp.toLp 2 ξ‖ ^ 2 = ∑ j : Fin d, ξ j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [← hnorm_sq, ← Real.rpow_natCast ‖WithLp.toLp 2 ξ‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1; norm_num; ring

/-- **Strict convexity of the `p`-Laplace gradient energy (`p > 1`, in particular `p > 2`)**. -/
theorem strictConvexOn_pLaplaceGradientEnergy {d : ℕ} {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun ξ : Fin d → ℝ ↦ (1 / p) * (∑ j, ξ j ^ 2) ^ (p / 2)) := by
  have hsc := strictConvexOn_innerProduct_norm_rpow (H := EuclideanSpace ℝ (Fin d)) hp
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hne' : WithLp.toLp 2 ξ₁ ≠ WithLp.toLp 2 ξ₂ := fun h ↦
    hne (funext fun j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h)
  have hlt := hsc.2 (mem_univ (WithLp.toLp 2 ξ₁)) (mem_univ (WithLp.toLp 2 ξ₂)) hne' ha hb hab
  have hlin : a • WithLp.toLp 2 ξ₁ + b • WithLp.toLp 2 ξ₂ = WithLp.toLp 2 (a • ξ₁ + b • ξ₂) := by
    ext j; simp
  rw [hlin] at hlt
  simp only [sum_sq_rpow_half_eq_norm_rpow, smul_eq_mul] at hlt ⊢
  have hp_pos : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans hp)
  nlinarith

/-- **Joint convexity of `pLaplaceEnergyDensity`** in `(u, ξ)` for `1 ≤ p` (hence `p > 2`). -/
theorem convexOn_pLaplaceEnergyDensity {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (fun q : ℝ × (Fin d → ℝ) ↦ pLaplaceEnergyDensity p f x q.1 q.2) := by
  have hc : ConvexOn ℝ univ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ p) :=
    convexOn_norm_rpow hp
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  have hle := hc.2 (mem_univ (WithLp.toLp 2 q₁.2)) (mem_univ (WithLp.toLp 2 q₂.2)) ha hb hab
  have hlin : a • WithLp.toLp 2 q₁.2 + b • WithLp.toLp 2 q₂.2 =
      WithLp.toLp 2 (a • q₁.2 + b • q₂.2) := by
    ext j; simp
  rw [hlin] at hle
  simp only [pLaplaceEnergyDensity_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    sum_sq_rpow_half_eq_norm_rpow, smul_eq_mul] at hle ⊢
  have hp_nn : 0 ≤ 1 / p := div_nonneg zero_le_one (zero_le_one.trans hp)
  have hmul : (1 / p) * ‖WithLp.toLp 2 (a • q₁.2 + b • q₂.2)‖ ^ p ≤
      a * ((1 / p) * ‖WithLp.toLp 2 q₁.2‖ ^ p) + b * ((1 / p) * ‖WithLp.toLp 2 q₂.2‖ ^ p) := by
    nlinarith
  have hlin_u : a * (f x * q₁.1) + b * (f x * q₂.1) =
      f x * (a * q₁.1 + b * q₂.1) := by ring
  linarith

/-- Pointwise Young lower bound for `pLaplaceEnergyDensity` when `p > 2`. -/
theorem pLaplaceEnergyDensity_ge_young {d : ℕ} {p : ℝ} (hp : 2 < p)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (ξ : Fin d → ℝ) :
    (1 / p) * (∑ j, ξ j ^ 2) ^ (p / 2) - (ε ^ p / p) * |u| ^ p -
        (|f x| / ε) ^ (p / (p - 1)) / (p / (p - 1)) ≤
      pLaplaceEnergyDensity p f x u ξ := by
  have hp1 : 1 < p := by linarith
  have hconj : Real.HolderConjugate p (p / (p - 1)) := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    have hp_ne : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp
    ring
  have hyoung := Real.young_inequality (ε * |u|) (|f x| / ε) hconj
  have hfu : f x * u ≤ (ε * |u|) * (|f x| / ε) := by
    have h1 : (ε * |u|) * (|f x| / ε) = |f x| * |u| := by field_simp [hε.ne']
    rw [h1, ← abs_mul]
    exact le_abs_self (f x * u)
  have hεu : |(ε * |u|)| ^ p = ε ^ p * |u| ^ p := by
    rw [abs_mul, abs_of_pos hε, abs_abs, Real.mul_rpow hε.le (abs_nonneg u)]
  have hfe : |(|f x| / ε)| ^ (p / (p - 1)) = (|f x| / ε) ^ (p / (p - 1)) := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hε.le)]
  rw [hεu, hfe] at hyoung
  rw [pLaplaceEnergyDensity_apply]
  linarith [show ε ^ p * |u| ^ p / p = (ε ^ p / p) * |u| ^ p by ring]

/-- Integrated `p`-Laplace variational functional on `W^{1,p}(Ω)` (`Section 6.3`, line 2250). -/
def pLaplaceFunctional {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : W1p volume Ω p) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ((1 / p.toReal) * ‖W1p.gradient u x‖ ^ p.toReal - f x * W1p.value u x)

theorem pLaplaceFunctional_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pLaplaceFunctional Ω p f = fun u ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((1 / p.toReal) * ‖W1p.gradient u x‖ ^ p.toReal - f x * W1p.value u x) := by
  unfold pLaplaceFunctional; rfl

@[simp]
theorem pLaplaceFunctional_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : W1p volume Ω p) :
    pLaplaceFunctional Ω p f u = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((1 / p.toReal) * ‖W1p.gradient u x‖ ^ p.toReal - f x * W1p.value u x) := by
  unfold pLaplaceFunctional; rfl

/-- **`p`-coercivity on `W_0^{1,p}(Ω)` (`Section 6.3`, `p > 2`)**: on a bounded domain
`Ω ⊆ B(c, R)` in `ℝ^{n+1}` with `2 < p < ∞` and bounded measurable forcing `f`,
`∃ C, ∀ u ∈ w1p0Submodule volume Ω p, (1 / (2 * p.toReal)) * ‖∇u‖^p - C ≤ J(u)`. -/
theorem pLaplaceFunctional_coercive_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (2 : ℝ≥0∞) < p) (hp_top : p ≠ ∞)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf_meas : AEStronglyMeasurable f
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M) :
    ∃ C : ℝ, ∀ u ∈ w1p0Submodule volume Ω p,
      (1 / (2 * p.toReal)) * ‖W1p.gradient u‖ ^ p.toReal - C ≤ pLaplaceFunctional Ω p f u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_real : (2 : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) hp_top).mpr hp
  have hp1 : 1 < p.toReal := by linarith
  have hp_pos : 0 < p.toReal := by linarith
  have hfin : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hΩ).trans_lt measure_ball_lt_top⟩
  let q_real : ℝ := p.toReal / (p.toReal - 1)
  have hconj_real : Real.HolderConjugate p.toReal q_real := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    simp only [q_real]; field_simp [(sub_pos.mpr hp1).ne']; ring
  let q : ℝ≥0∞ := ENNReal.ofReal q_real
  have hconj_enn : p.HolderConjugate q := by
    rw [← ENNReal.ofReal_toReal hp_top]
    exact hconj_real.ennrealOfReal
  have hf_ae_bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hf_bdd x hx
  have hmem_f : MemLp f q μ := MemLp.of_bound hf_meas M hf_ae_bd
  have hmem_f_real : MemLp (fun x ↦ |f x|) (ENNReal.ofReal q_real) μ := hmem_f.norm
  let ε : ℝ := (1 / 2 : ℝ) ^ (1 / p.toReal)
  have hε_pos : 0 < ε := by positivity
  have hε_pow : ε ^ p.toReal = 1 / 2 := by
    dsimp [ε]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  let V : ℝ := μ.real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let A : ℝ := M * V ^ (1 / q_real) * (2 * R)
  let C : ℝ := (A / ε) ^ q_real / q_real
  refine ⟨C, fun u hu ↦ ?_⟩
  have hgrad_int : Integrable (fun x ↦ (1 / p.toReal) * ‖W1p.gradient u x‖ ^ p.toReal) μ :=
    ((Lp.memLp (W1p.gradient u)).integrable_norm_rpow hp0 hp_top).const_mul (1 / p.toReal)
  have hfu_int : Integrable (fun x ↦ f x * W1p.value u x) μ := by
    have : ENNReal.HolderTriple p q 1 := hconj_enn
    exact ((Lp.memLp (W1p.value u)).integrable_mul hmem_f).congr
      (Eventually.of_forall fun x ↦ mul_comm (W1p.value u x) (f x))
  have hgrad_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (1 / p.toReal) * ‖W1p.gradient u x‖ ^ p.toReal =
      (1 / p.toReal) * ‖W1p.gradient u‖ ^ p.toReal := by
    rw [integral_const_mul, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient u)]
  have hpoinc : ‖W1p.value u‖ ≤ 2 * R * ‖W1p.gradient u‖ :=
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hu
  have hq_pos : 0 < q_real := zero_lt_one.trans (Real.holderConjugate_iff.mp hconj_real.symm).1
  have hval_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x * W1p.value u x ≤
      A * ‖W1p.gradient u‖ := by
    have : ENNReal.HolderTriple p q 1 := hconj_enn
    have hle1 : ∫ x, f x * W1p.value u x ∂μ ≤ ∫ x, |W1p.value u x| * |f x| ∂μ := by
      refine integral_mono hfu_int ((Lp.memLp (W1p.value u)).norm.integrable_mul hmem_f_real)
        fun x ↦ ?_
      rw [mul_comm |W1p.value u x| |f x|, ← abs_mul]
      exact le_abs_self _
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj_real
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [ENNReal.ofReal_toReal hp_top] using (Lp.memLp (W1p.value u)).norm) hmem_f_real
    have hval_p : (∫ x, |W1p.value u x| ^ p.toReal ∂μ) ^ (1 / p.toReal) = ‖W1p.value u‖ := by
      have heq : ∫ x, |W1p.value u x| ^ p.toReal ∂μ = ‖W1p.value u‖ ^ p.toReal := by
        simpa [Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.value u)
      rw [heq, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hfp_q : (∫ x, |f x| ^ q_real ∂μ) ^ (1 / q_real) ≤ M * V ^ (1 / q_real) := by
      have hint_M : Integrable (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ M ^ q_real) μ :=
        integrable_const _
      have hint_f : Integrable (fun x ↦ |f x| ^ q_real) μ := by
        have hq0 : q ≠ 0 := ENNReal.ofReal_pos.mpr hq_pos |>.ne'
        simpa [q, ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
          hmem_f_real.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
      have hle_int : ∫ x, |f x| ^ q_real ∂μ ≤ M ^ q_real * V := by
        calc ∫ x, |f x| ^ q_real ∂μ ≤ ∫ _, M ^ q_real ∂μ := by
              refine integral_mono_ae hint_f hint_M ?_
              filter_upwards [hf_ae_bd] with x hx
              exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hx)
                hq_pos.le
          _ = V * M ^ q_real := by simp [V]
          _ = M ^ q_real * V := mul_comm _ _
      calc (∫ x, |f x| ^ q_real ∂μ) ^ (1 / q_real)
          ≤ (M ^ q_real * V) ^ (1 / q_real) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hle_int (by positivity)
        _ = M * V ^ (1 / q_real) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hM _) hV_nn,
              ← Real.rpow_mul hM, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hV_prod : ‖W1p.value u‖ * (M * V ^ (1 / q_real)) ≤ A * ‖W1p.gradient u‖ := by
      calc ‖W1p.value u‖ * (M * V ^ (1 / q_real))
          ≤ (2 * R * ‖W1p.gradient u‖) * (M * V ^ (1 / q_real)) :=
            mul_le_mul_of_nonneg_right hpoinc (mul_nonneg hM (Real.rpow_nonneg hV_nn _))
        _ = A * ‖W1p.gradient u‖ := by dsimp [A]; ring
    have hprod_le : (∫ x, |W1p.value u x| ^ p.toReal ∂μ) ^ (1 / p.toReal) *
        (∫ x, |f x| ^ q_real ∂μ) ^ (1 / q_real) ≤ ‖W1p.value u‖ * (M * V ^ (1 / q_real)) := by
      rw [hval_p]
      exact mul_le_mul_of_nonneg_left hfp_q (norm_nonneg _)
    exact hle1.trans (hholder.trans (hprod_le.trans hV_prod))
  have hA_nn : 0 ≤ A := by
    by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hpos : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp (hΩ hx₀))
      have hR_nn : 0 ≤ 2 * R := by linarith
      have : 0 ≤ M * V ^ (1 / q_real) := mul_nonneg hM (Real.rpow_nonneg hV_nn _)
      exact mul_nonneg this hR_nn
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hV0 : V = 0 := by simp [V, μ, hne]
      have hA0 : A = 0 := by
        dsimp [A]; rw [hV0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne', mul_zero, zero_mul]
      rw [hA0]
  have hyoung_grad : A * ‖W1p.gradient u‖ ≤
      (1 / (2 * p.toReal)) * ‖W1p.gradient u‖ ^ p.toReal + C := by
    have hy := Real.young_inequality (ε * ‖W1p.gradient u‖) (A / ε) hconj_real
    have hprod : (ε * ‖W1p.gradient u‖) * (A / ε) = A * ‖W1p.gradient u‖ := by
      field_simp [hε_pos.ne']
    have h1 : |ε * ‖W1p.gradient u‖| ^ p.toReal = (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ p.toReal := by
      rw [abs_of_nonneg (mul_nonneg hε_pos.le (norm_nonneg _)),
        Real.mul_rpow hε_pos.le (norm_nonneg _), hε_pow]
    have h2 : |A / ε| ^ q_real = (A / ε) ^ q_real :=
      congrArg (· ^ q_real) (abs_of_nonneg (div_nonneg hA_nn hε_pos.le))
    rw [hprod, h1, h2] at hy
    calc A * ‖W1p.gradient u‖
        ≤ (1 / 2 : ℝ) * ‖W1p.gradient u‖ ^ p.toReal / p.toReal + C := hy
      _ = (1 / (2 * p.toReal)) * ‖W1p.gradient u‖ ^ p.toReal + C := by ring
  rw [pLaplaceFunctional_apply, integral_sub hgrad_int hfu_int, hgrad_eq]
  have hcoef : (1 / p.toReal) * ‖W1p.gradient u‖ ^ p.toReal -
      (1 / (2 * p.toReal)) * ‖W1p.gradient u‖ ^ p.toReal =
      (1 / (2 * p.toReal)) * ‖W1p.gradient u‖ ^ p.toReal := by ring
  linarith [hval_int, hyoung_grad, hcoef]

/-- Nonsmooth cusp manufactured solution `u(x) = (1 - |x₀|^β)(1 - |x₁|^β)` for `β ∈ (1, 2)` on
`Ω = [-1, 1]^2` (`Eq. (6.2)`, `eqn:p-Laplace-nonsmooth`, line 2288). -/
def pLaplaceNonsmoothSol (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - |x 0| ^ β) * (1 - |x 1| ^ β)

theorem pLaplaceNonsmoothSol_def (β : ℝ) :
    pLaplaceNonsmoothSol β = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 - |x 0| ^ β) * (1 - |x 1| ^ β) := by
  unfold pLaplaceNonsmoothSol; rfl

@[simp]
theorem pLaplaceNonsmoothSol_apply (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pLaplaceNonsmoothSol β x = (1 - |x 0| ^ β) * (1 - |x 1| ^ β) := by
  unfold pLaplaceNonsmoothSol; rfl

/-- `pLaplaceNonsmoothSol β` vanishes on the boundary of `[-1, 1]^2`. -/
theorem pLaplaceNonsmoothSol_eq_zero_of_boundary (β : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : |x 0| = 1 ∨ |x 1| = 1) : pLaplaceNonsmoothSol β x = 0 := by
  rcases hx with h | h <;> simp [pLaplaceNonsmoothSol_apply, h]

/-- `pLaplaceNonsmoothSol β` vanishes on the topological frontier of `(-1, 1)^2`. -/
theorem pLaplaceNonsmoothSol_eq_zero_on_frontier (β : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Ioo (-1 : ℝ) 1}) :
    pLaplaceNonsmoothSol β x = 0 := by
  refine pLaplaceNonsmoothSol_eq_zero_of_boundary β ?_
  rcases mem_frontier_box_finTwo hx with (h | h) | (h | h) <;> simp [h]

/-- `pLaplaceNonsmoothSol β` belongs to `C^1(ℝ^2)` whenever `1 < β`. -/
theorem contDiff_pLaplaceNonsmoothSol {β : ℝ} (hβ : 1 < β) :
    ContDiff ℝ 1 (pLaplaceNonsmoothSol β) := by
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - |x 0| ^ β) :=
    contDiff_const.sub ((contDiff_abs_rpow hβ).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - |x 1| ^ β) :=
    contDiff_const.sub ((contDiff_abs_rpow hβ).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  rw [pLaplaceNonsmoothSol_def]
  exact h0.mul h1

/-- Exact `x₀`-partial derivative of `pLaplaceNonsmoothSol β` everywhere on `ℝ^2`. -/
theorem fderiv_pLaplaceNonsmoothSol_x0 {β : ℝ} (hβ : 1 < β) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (pLaplaceNonsmoothSol β) x (EuclideanSpace.single 0 1) =
      -(β * (x 0).sign * |x 0| ^ (β - 1)) * (1 - |x 1| ^ β) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 0| ^ β)
      ((-(β * Real.sign (x 0) * |x 0| ^ (β - 1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_abs_rpow hβ (x 0)).const_sub 1).comp_hasFDerivAt x
      (hasFDerivAt_coord 0 x)
    exact hd.congr_fderiv (by ext v; simp [neg_smul])
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 1| ^ β)
      ((-(β * Real.sign (x 1) * |x 1| ^ (β - 1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_abs_rpow hβ (x 1)).const_sub 1).comp_hasFDerivAt x
      (hasFDerivAt_coord 1 x)
    exact hd.congr_fderiv (by ext v; simp [neg_smul])
  have htot := h0.mul h1
  have heq : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 0| ^ β) *
      fun y ↦ 1 - |y 1| ^ β) = pLaplaceNonsmoothSol β := by
    ext y; rfl
  rw [← heq, htot.fderiv]; simp; ring

/-- Exact `x₁`-partial derivative of `pLaplaceNonsmoothSol β` everywhere on `ℝ^2`. -/
theorem fderiv_pLaplaceNonsmoothSol_x1 {β : ℝ} (hβ : 1 < β) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (pLaplaceNonsmoothSol β) x (EuclideanSpace.single 1 1) =
      (1 - |x 0| ^ β) * (-(β * (x 1).sign * |x 1| ^ (β - 1))) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 0| ^ β)
      ((-(β * Real.sign (x 0) * |x 0| ^ (β - 1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_abs_rpow hβ (x 0)).const_sub 1).comp_hasFDerivAt x
      (hasFDerivAt_coord 0 x)
    exact hd.congr_fderiv (by ext v; simp [neg_smul])
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 1| ^ β)
      ((-(β * Real.sign (x 1) * |x 1| ^ (β - 1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_abs_rpow hβ (x 1)).const_sub 1).comp_hasFDerivAt x
      (hasFDerivAt_coord 1 x)
    exact hd.congr_fderiv (by ext v; simp [neg_smul])
  have htot := h0.mul h1
  have heq : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - |y 0| ^ β) *
      fun y ↦ 1 - |y 1| ^ β) = pLaplaceNonsmoothSol β := by
    ext y; rfl
  rw [← heq, htot.fderiv]; simp

/-- For `1 < β < 2`, `pLaplaceNonsmoothSol β` fails to be `C^2` at `(0, y)` whenever `|y| ≠ 1`,
because `∂₀² u` blows up as `x₀ → 0⁺`. -/
theorem not_contDiffAt_two_pLaplaceNonsmoothSol_of_x0_zero {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    {y : ℝ} (hy : |y| ≠ 1) :
    ¬ ContDiffAt ℝ 2 (pLaplaceNonsmoothSol β) (WithLp.toLp 2 ![0, y]) := by
  intro hcd
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hy_pow_ne : |y| ^ β ≠ 1 := by
    rcases lt_trichotomy |y| 1 with hlt | heq | hgt
    · exact (Real.rpow_lt_one (abs_nonneg y) hlt hβ_pos).ne
    · exact absurd heq hy
    · exact (Real.one_lt_rpow hgt hβ_pos).ne'
  let c : ℝ := 1 - |y| ^ β
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hy_pow_ne)
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, y]
  have hline_cd : ContDiff ℝ 2 line := by
    have heq : line = fun t : ℝ ↦
        t • EuclideanSpace.single (0 : Fin 2) 1 + y • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t i; fin_cases i <;> simp [line]
    rw [heq]; exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hg_cd : ContDiffAt ℝ 1
      (fun t ↦ fderiv ℝ (pLaplaceNonsmoothSol β) (line t) (EuclideanSpace.single 0 1)) 0 := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ (pLaplaceNonsmoothSol β)) (line 0) :=
      hcd.fderiv_right (m := 1) le_rfl
    exact (hfd.comp 0 ((hline_cd.contDiffAt (x := 0)).of_le (by norm_num))).clm_apply
      contDiffAt_const
  let g : ℝ → ℝ := fun t ↦ -(β * Real.sign t * |t| ^ (β - 1)) * c
  have hg_eq : (fun t ↦ fderiv ℝ (pLaplaceNonsmoothSol β) (line t) (EuclideanSpace.single 0 1)) =
      g := by
    ext t; rw [fderiv_pLaplaceNonsmoothSol_x0 hβ1 (line t)]
    simp [line, c, g]
  have hg_diff : DifferentiableAt ℝ g 0 := hg_eq ▸ hg_cd.differentiableAt one_ne_zero
  let L : ℝ := deriv g 0
  have hL : HasDerivAt g L 0 := hg_diff.hasDerivAt
  have hslope_nhds : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[>] 0) (𝓝 L) := by
    simpa [g, Real.sign_zero, smul_eq_mul, zero_add] using hL.tendsto_slope_zero_right
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * g t = -(β * c) * t ^ (β - 2) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [g]
    rw [Real.sign_of_pos ht, abs_of_pos ht, mul_one]
    calc t⁻¹ * (-(β * t ^ (β - 1)) * c)
        = -(β * c) * (t ^ (-1 : ℝ) * t ^ (β - 1)) := by rw [Real.rpow_neg_one t]; ring
      _ = -(β * c) * t ^ (β - 2) := by
          rw [← Real.rpow_add ht]; ring_nf
  have hrpow_top : Tendsto (fun t : ℝ ↦ t ^ (β - 2)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβ2)
  have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[>] 0) atTop ∨
      Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[>] 0) atBot := by
    rcases lt_or_gt_of_ne (mul_ne_zero hβ_pos.ne' hc_ne) with hk | hk
    · left
      exact (hrpow_top.const_mul_atTop (by linarith : 0 < -(β * c))).congr'
        (hslope_eq.mono fun t ht ↦ ht.symm)
    · right
      exact (hrpow_top.const_mul_atTop_of_neg (by linarith : -(β * c) < 0)).congr'
        (hslope_eq.mono fun t ht ↦ ht.symm)
  rcases hdiv with htop | hbot
  · exact not_tendsto_nhds_of_tendsto_atTop htop L hslope_nhds
  · exact not_tendsto_nhds_of_tendsto_atBot hbot L hslope_nhds

/-- For `1 < β < 2`, `pLaplaceNonsmoothSol β` is not `C^2` on `ℝ^2` (`Section 6.3`, line 2292). -/
theorem not_contDiff_two_pLaplaceNonsmoothSol {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    ¬ ContDiff ℝ 2 (pLaplaceNonsmoothSol β) := fun h ↦
  not_contDiffAt_two_pLaplaceNonsmoothSol_of_x0_zero hβ1 hβ2 (y := 0) (by simp) h.contDiffAt

end PLaplaceBenchmark

end Papers.arxiv_2609_30049

end
