module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import Papers.arxiv_2603_20935.PlanarBendixson
public import Papers.arxiv_2603_20935.ContractionPeriodic
public import Papers.arxiv_2603_20935.FinslerDefs

import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Case Studies: Nonisothermal CSTR Models (`A → Product` and `A → B → Product`)

Section 4 (`\label{sec_example}`, `L441-682` of `BCHD_periodic_preprint_revised.tex`) of
`arXiv:2603.20935v3`:

1. **Section 4.1 (`L442-581`, `A → Product`, `\eqref{CSTR_affine}`)**:
   Repaired drift `cstr2Drift` (and printed expression `cstr2PrintedDrift` for errata analysis),
   open simply connected domain `cstr2Domain`, equilibrium `cstr2Drift 0 = 0`, real-analyticity,
   rigorous proof of `divergence cstr2Drift x < -1` on `cstr2Box = (-0.999, 0.999)^2`,
   Corollary 1 (`\label{cor1}`, `L556`) Bendixson equilibrium characterizations
   (`cstr2_bendixson_drift`, `cstr2_bendixson_order1`), and explicit Table 1 (`L536-550`)
   `F^{(2)}` Lie bracket formula `cstr2_lieBracket_f1_f2`.
2. **Section 4.2 (`L583-682`, `A → B → Product`, `\eqref{CSTR3_affine}`)**:
   Drift `cstr3Drift`, constant control vector fields `cstr3G`, Lyapunov matrix `cstr3MPaper`
   (matrix `Q` at `L655-660`, `PosDef`), printed box `cstr3PaperD0` (`L663`), certified repaired
   contraction box `cstr3CertifiedBox`, intermediate-value equilibrium proof `exists_cstr3Equil`,
   certified `IsLyapunovLMI` on `cstr3CertifiedBox`, uniform Hurwitz
   eigenvalue bound `cstr3_jacobian_isHurwitzStable_at_equil` (Remark 3 `\label{rem3}`),
   Theorem 2 (`\label{thm2}`, `L670`) + Remark 3 (`\label{rem3}`, `L418-439`, `L666`)
   instantiation `cstr3_thm2_applied`, and
   `cstr3_finslerLyapunov_on_certifiedBox`, plus steady-control witness `cstr3_steady_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2603_20935

noncomputable section

/-! ### 1. Section 4.1 (`L442-581`): Nonisothermal CSTR `A → Product` -/

section CSTRTwoState

/-- State domain `D = (-1, +∞)²` for `\eqref{CSTR_affine}` (`L450`). -/
def cstr2Domain : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 < x 0 ∧ -1 < x 1}
theorem cstr2Domain_def :
    cstr2Domain = {x : EuclideanSpace ℝ (Fin 2) | -1 < x 0 ∧ -1 < x 1} := by rfl
@[simp] theorem mem_cstr2Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cstr2Domain ↔ -1 < x 0 ∧ -1 < x 1 := by rfl

/-- Open box `(-0.999, 0.999)²` used in the Bendixson divergence test (`L551-556`, Corollary 1). -/
def cstr2Box : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| < 999 / 1000 ∧ |x 1| < 999 / 1000}
theorem cstr2Box_def :
    cstr2Box = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 999 / 1000 ∧ |x 1| < 999 / 1000} := by rfl
@[simp] theorem mem_cstr2Box_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cstr2Box ↔ |x 0| < 999 / 1000 ∧ |x 1| < 999 / 1000 := by rfl

/-- Admissible control box `U = [-1.798, 1.798] × [-0.06663, 0.06663]` (`\eqref{CSTR_affine}`,
`L453`, `L473`). -/
def cstr2U : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Icc (-1798 / 1000) (1798 / 1000) ∧ u 1 ∈ Icc (-6663 / 100000) (6663 / 100000)}
theorem cstr2U_def :
    cstr2U = {u : Fin 2 → ℝ | u 0 ∈ Icc (-1798 / 1000) (1798 / 1000) ∧
      u 1 ∈ Icc (-6663 / 100000) (6663 / 100000)} := by rfl
@[simp] theorem mem_cstr2U_iff {u : Fin 2 → ℝ} :
    u ∈ cstr2U ↔ u 0 ∈ Icc (-1798 / 1000) (1798 / 1000) ∧
      u 1 ∈ Icc (-6663 / 100000) (6663 / 100000) := by rfl

/-- Repaired drift vector field `f₀` of `\eqref{CSTR_affine}` (`L457-460`, `L471-473`). -/
def cstr2Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let r := Real.exp (-(1777 / 100 : ℝ)) -
    (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
  WithLp.toLp 2 ![-(x 0) + 58190000 * r, -(x 1) - 899000 * r]
theorem cstr2Drift_def : cstr2Drift = fun x ↦
    let r := Real.exp (-(1777 / 100 : ℝ)) -
      (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
    WithLp.toLp 2 ![-(x 0) + 58190000 * r, -(x 1) - 899000 * r] := by rfl
@[simp] theorem cstr2Drift_apply (x : EuclideanSpace ℝ (Fin 2)) : cstr2Drift x =
    let r := Real.exp (-(1777 / 100 : ℝ)) -
      (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
    WithLp.toLp 2 ![-(x 0) + 58190000 * r, -(x 1) - 899000 * r] := by rfl

/-- Printed drift formula from `L457-460` (omitting parentheses around `exp(-κ) - ...`). -/
def cstr2PrintedDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let e := (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
  WithLp.toLp 2 ![-(x 0) + 58190000 * Real.exp (-(1777 / 100 : ℝ)) - e,
    -(x 1) - 899000 * Real.exp (-(1777 / 100 : ℝ)) - e]
theorem cstr2PrintedDrift_def : cstr2PrintedDrift = fun x ↦
    let e := (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
    WithLp.toLp 2 ![-(x 0) + 58190000 * Real.exp (-(1777 / 100 : ℝ)) - e,
      -(x 1) - 899000 * Real.exp (-(1777 / 100 : ℝ)) - e] := by rfl
@[simp] theorem cstr2PrintedDrift_apply (x : EuclideanSpace ℝ (Fin 2)) : cstr2PrintedDrift x =
    let e := (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
    WithLp.toLp 2 ![-(x 0) + 58190000 * Real.exp (-(1777 / 100 : ℝ)) - e,
      -(x 1) - 899000 * Real.exp (-(1777 / 100 : ℝ)) - e] := by rfl

/-- Constant control vector fields `g₁ = (1, 0)ᵀ`, `g₂ = (0, 1)ᵀ` (`\eqref{CSTR_affine}`, `L461`).
-/
def cstr2G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 1 1]
theorem cstr2G_def : cstr2G =
    ![fun _ ↦ EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ EuclideanSpace.single 1 1] := by rfl
@[simp] theorem cstr2G_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    cstr2G j x = EuclideanSpace.single j (1 : ℝ) := by fin_cases j <;> rfl

/-- Bang-bang switching scenario `u^{(1)} = u^{\max}`, `u^{(2)} = u^{\min}`
(`\eqref{control_parameters}`). -/
def cstr2USeq : Fin 2 → Fin 2 → ℝ :=
  ![ ![1798 / 1000, 6663 / 100000], ![-1798 / 1000, -6663 / 100000] ]
theorem cstr2USeq_def :
    cstr2USeq = ![ ![1798 / 1000, 6663 / 100000], ![-1798 / 1000, -6663 / 100000] ] := by rfl
theorem cstr2USeq_mem (k : Fin 2) : cstr2USeq k ∈ cstr2U := by
  fin_cases k <;> simp [cstr2USeq] <;> norm_num

/-- Switching weights `α = (1/2, 1/2)` (`\eqref{control_parameters}`). -/
def cstr2Alpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]
theorem cstr2Alpha_def : cstr2Alpha = ![1 / 2, 1 / 2] := by rfl

theorem cstr2Domain_isOpen : IsOpen cstr2Domain := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  rw [cstr2Domain_def, show {x : EuclideanSpace ℝ (Fin 2) | -1 < x 0 ∧ -1 < x 1} =
      (fun x ↦ x 0) ⁻¹' Ioi (-1) ∩ (fun x ↦ x 1) ⁻¹' Ioi (-1) by rfl]
  exact (isOpen_Ioi.preimage h0).inter (isOpen_Ioi.preimage h1)

theorem cstr2Domain_convex : Convex ℝ cstr2Domain := by
  have h0 := convex_halfSpace_gt
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap.isLinear (-1)
  have h1 := convex_halfSpace_gt
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap.isLinear (-1)
  have heq : cstr2Domain =
      {x : EuclideanSpace ℝ (Fin 2) | -1 < (EuclideanSpace.proj (𝕜 := ℝ) 0) x} ∩
      {x : EuclideanSpace ℝ (Fin 2) | -1 < (EuclideanSpace.proj (𝕜 := ℝ) 1) x} := by
    ext x; rfl
  rw [heq]; exact h0.inter h1

theorem cstr2Domain_isSimplyConnected :
    IsSimplyConnected (euclideanTwoEquivComplex '' cstr2Domain) :=
  isSimplyConnected_image_euclideanTwoEquivComplex_iff.mpr
    (cstr2Domain_convex.isSimplyConnected ⟨0, by simp⟩)

theorem cstr2Box_subset_domain : cstr2Box ⊆ cstr2Domain := fun _ hx ↦ by
  rw [mem_cstr2Box_iff] at hx; rw [mem_cstr2Domain_iff]
  exact ⟨by linarith [(abs_lt.mp hx.1).1], by linarith [(abs_lt.mp hx.2).1]⟩

theorem cstr2Box_isOpen : IsOpen cstr2Box := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  have heq : cstr2Box =
      (fun x ↦ x 0) ⁻¹' Ioo (-(999 / 1000)) (999 / 1000) ∩
      (fun x ↦ x 1) ⁻¹' Ioo (-(999 / 1000)) (999 / 1000) := by
    ext x; simp only [mem_cstr2Box_iff, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt]
  rw [heq]; exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

theorem cstr2Box_convex : Convex ℝ cstr2Box := by
  have h0l := convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap.isLinear
    (-(999 / 1000 : ℝ))
  have h0u := convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap.isLinear
    (999 / 1000 : ℝ)
  have h1l := convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap.isLinear
    (-(999 / 1000 : ℝ))
  have h1u := convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap.isLinear
    (999 / 1000 : ℝ)
  have heq : cstr2Box =
      ({x : EuclideanSpace ℝ (Fin 2) | -(999 / 1000 : ℝ) < (EuclideanSpace.proj (𝕜 := ℝ) 0) x} ∩
       {x : EuclideanSpace ℝ (Fin 2) | (EuclideanSpace.proj (𝕜 := ℝ) 0) x < (999 / 1000 : ℝ)}) ∩
      ({x : EuclideanSpace ℝ (Fin 2) | -(999 / 1000 : ℝ) < (EuclideanSpace.proj (𝕜 := ℝ) 1) x} ∩
       {x : EuclideanSpace ℝ (Fin 2) | (EuclideanSpace.proj (𝕜 := ℝ) 1) x < (999 / 1000 : ℝ)}) := by
    ext x
    simp only [mem_cstr2Box_iff, mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩⟩
  rw [heq]; exact (h0l.inter h0u).inter (h1l.inter h1u)

theorem cstr2Box_isSimplyConnected : IsSimplyConnected cstr2Box :=
  cstr2Box_convex.isSimplyConnected ⟨0, by simp⟩

theorem cstr2Drift_zero : cstr2Drift 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma cstr2Drift_eq_sum (x : EuclideanSpace ℝ (Fin 2)) :
    cstr2Drift x =
      (-(x 0) + 58190000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1)))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-(x 1) - 899000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (x 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1)))) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem cstr2Drift_analyticOnNhd : AnalyticOnNhd ℝ cstr2Drift cstr2Domain := by
  intro x hx
  have hx1 : x 1 + 1 ≠ 0 := by linarith [(mem_cstr2Domain_iff.mp hx).2]
  have hp0 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt x
  have hp1 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt x
  have hinv : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 + 1)⁻¹) x :=
    (hp1.fun_add analyticAt_const).inv hx1
  have hr : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1777 / 100 : ℝ)) - (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1))) x := by
    have hexp : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(1777 / 100 : ℝ) * (y 1 + 1)⁻¹)) x :=
      (analyticAt_const.fun_mul hinv).rexp
    simpa only [div_eq_mul_inv] using
      analyticAt_const.fun_sub ((hp0.fun_add analyticAt_const).fun_mul hexp)
  rw [show cstr2Drift = fun y ↦
      (-(y 0) + 58190000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1)))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-(y 1) - 899000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1)))) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext cstr2Drift_eq_sum]
  exact ((hp0.fun_neg.fun_add (analyticAt_const.fun_mul hr)).fun_smul analyticAt_const).fun_add
    ((hp1.fun_neg.fun_sub (analyticAt_const.fun_mul hr)).fun_smul analyticAt_const)

theorem cstr2G_analyticOnNhd (j : Fin 2) : AnalyticOnNhd ℝ (cstr2G j) cstr2Domain := by
  intro x _; fin_cases j <;> exact analyticAt_const

private lemma cstr2Drift_hasFDerivAt {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cstr2Domain) :
    let e := Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
    let d := (1777 / 100 : ℝ) * (x 0 + 1) / (x 1 + 1) ^ 2 * e
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let dr := (-e) • p0 + (-d) • p1
    HasFDerivAt cstr2Drift
      (((-1 : ℝ) • p0 + (58190000 : ℝ) • dr).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
        ((-1 : ℝ) • p1 - (899000 : ℝ) • dr).smulRight (EuclideanSpace.single (1 : Fin 2) 1)) x := by
  intro e d p0 p1 dr
  have hx1 : x 1 + 1 ≠ 0 := by linarith [(mem_cstr2Domain_iff.mp hx).2]
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 + 1)⁻¹)
      (-((x 1 + 1) ^ 2)⁻¹ • p1) x := by
    simpa only [Function.comp_def, add_zero] using
      (hasDerivAt_inv hx1).comp_hasFDerivAt x (hp1.fun_add (hasFDerivAt_const 1 x))
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1)))
      ((e * ((1777 / 100 : ℝ) / (x 1 + 1) ^ 2)) • p1) x := by
    have h := HasFDerivAt.exp (hinv.const_mul (-(1777 / 100 : ℝ)))
    simp only [smul_smul] at h
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [div_eq_mul_inv])).congr_fderiv ?_
    ext v; simp only [e, div_eq_mul_inv, smul_apply, smul_eq_mul]; ring
  have hr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1777 / 100 : ℝ)) -
        (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1))) dr x := by
    have h := (hasFDerivAt_const (Real.exp (-(1777 / 100 : ℝ))) x).fun_sub
      ((hp0.fun_add (hasFDerivAt_const 1 x)).fun_mul hexp)
    convert h using 1; ext v
    simp only [dr, e, d, zero_sub, add_zero, add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  rw [show cstr2Drift = fun y ↦
      (-(y 0) + 58190000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1)))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-(y 1) - 899000 * (Real.exp (-(1777 / 100 : ℝ)) -
          (y 0 + 1) * Real.exp (-(1777 / 100 : ℝ) / (y 1 + 1)))) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext cstr2Drift_eq_sum]
  have h0 := (hp0.fun_neg.fun_add (hr.const_mul 58190000)).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h1 := (hp1.fun_neg.fun_sub (hr.const_mul 899000)).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  convert h0.fun_add h1 using 1; ext v i
  fin_cases i <;> simp [neg_apply, smul_eq_mul]

/-- Explicit Jacobian matrix of `cstr2Drift` on `cstr2Domain`. -/
theorem cstr2Drift_jacobianMatrix {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cstr2Domain) :
    jacobianMatrix cstr2Drift x =
      let e := Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
      let d := (1777 / 100 : ℝ) * (x 0 + 1) / (x 1 + 1) ^ 2 * e
      !![-1 - 58190000 * e, -58190000 * d; 899000 * e, -1 + 899000 * d] := by
  ext i j; rw [jacobianMatrix_apply, (cstr2Drift_hasFDerivAt hx).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, EuclideanSpace.proj]; ring

/-- Exact divergence `< -1` on `(-0.999, 0.999)²` (`L551-556`, Corollary 1 `L556`). -/
theorem cstr2_div_drift_neg_on_box {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| < 999 / 1000) (hx1 : |x 1| < 999 / 1000) :
    divergence cstr2Drift x < -1 := by
  have hxD : x ∈ cstr2Domain := cstr2Box_subset_domain ⟨hx0, hx1⟩
  rw [divergence_def, cstr2Drift_jacobianMatrix hxD, Matrix.trace_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set s : ℝ := 1 / (x 1 + 1)
  set e : ℝ := Real.exp (-(1777 / 100 : ℝ) / (x 1 + 1))
  have hx0_lo : 0 < x 0 + 1 := by linarith [(abs_lt.mp hx0).1]
  have hx0_hi : x 0 + 1 < 1999 / 1000 := by linarith [(abs_lt.mp hx0).2]
  have hx1_pos : 0 < x 1 + 1 := by linarith [(abs_lt.mp hx1).1]
  have hs_pos : 0 < s := div_pos zero_lt_one hx1_pos
  have he_pos : 0 < e := Real.exp_pos _
  have hdiv : (-1 - 58190000 * e) + (-1 + 899000 * ((1777 / 100 : ℝ) * (x 0 + 1) /
      (x 1 + 1) ^ 2 * e)) = -2 + (15975230 * (x 0 + 1) * s ^ 2 - 58190000) * e := by
    simp only [s]; field_simp [hx1_pos.ne']; ring
  rw [hdiv]
  rcases le_or_gt s (134 / 100) with hs_le | hs_gt
  · have hcoeff : 15975230 * (x 0 + 1) * s ^ 2 - 58190000 < 0 := by
      have hs2 : s ^ 2 ≤ (134 / 100 : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith [mul_neg_of_neg_of_pos hcoeff he_pos]
  · set t : ℝ := (1777 / 100 : ℝ) * s
    have ht_pos : 0 < t := by positivity
    have hpow := Real.pow_div_factorial_le_exp t ht_pos.le 12
    have hexp_t : Real.exp t = e⁻¹ := by simp only [e, t, s, ← Real.exp_neg]; congr 1; ring
    have he_ub : e ≤ (Nat.factorial 12 : ℝ) / t ^ 12 := by
      have ht12 : 0 < t ^ 12 := pow_pos ht_pos 12
      have h1 : t ^ 12 ≤ Real.exp t * (Nat.factorial 12 : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hpow
      rw [← inv_inv e, ← hexp_t, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) ht12]
      linarith
    have h1 : 15975230 * (x 0 + 1) * s ^ 2 * e ≤
        15975230 * (x 0 + 1) * (Nat.factorial 12 : ℝ) / ((1777 / 100 : ℝ) ^ 12 * s ^ 10) := by
      have hmul := mul_le_mul_of_nonneg_left he_ub
        (by positivity : 0 ≤ 15975230 * (x 0 + 1) * s ^ 2)
      refine hmul.trans_eq ?_; have hs0 : s ≠ 0 := hs_pos.ne'; simp only [t]; field_simp
    have h2 : 15975230 * (x 0 + 1) * (Nat.factorial 12 : ℝ) / ((1777 / 100 : ℝ) ^ 12 * s ^ 10) <
        15975230 * (1999 / 1000) * (Nat.factorial 12 : ℝ) /
          ((1777 / 100 : ℝ) ^ 12 * (134 / 100 : ℝ) ^ 10) := by
      have hs10 : (134 / 100 : ℝ) ^ 10 < s ^ 10 :=
        pow_lt_pow_left₀ hs_gt (by positivity) (by norm_num)
      have hden_pos : 0 < (1777 / 100 : ℝ) ^ 12 * (134 / 100 : ℝ) ^ 10 := by positivity
      have hnum_pos : 0 < 15975230 * (1999 / 1000 : ℝ) * (Nat.factorial 12 : ℝ) := by positivity
      have h_a : 15975230 * (x 0 + 1) * (Nat.factorial 12 : ℝ) / ((1777 / 100 : ℝ) ^ 12 * s ^ 10) <
          15975230 * (1999 / 1000) * (Nat.factorial 12 : ℝ) / ((1777 / 100 : ℝ) ^ 12 * s ^ 10) :=
        div_lt_div_of_pos_right (by gcongr) (by positivity)
      have h_b : 15975230 * (1999 / 1000 : ℝ) * (Nat.factorial 12 : ℝ) /
          ((1777 / 100 : ℝ) ^ 12 * s ^ 10) <
          15975230 * (1999 / 1000) * (Nat.factorial 12 : ℝ) /
            ((1777 / 100 : ℝ) ^ 12 * (134 / 100 : ℝ) ^ 10) :=
        div_lt_div_of_pos_left hnum_pos hden_pos (by gcongr)
      exact h_a.trans h_b
    have h3 : 15975230 * (1999 / 1000 : ℝ) * (Nat.factorial 12 : ℝ) /
          ((1777 / 100 : ℝ) ^ 12 * (134 / 100 : ℝ) ^ 10) < 1 := by norm_num [Nat.factorial]
    have hterm2 : 0 ≤ 58190000 * e := by positivity
    linarith

/-- First-order BCHD vector field for `cstr2Drift` under `cstr2Alpha` and `cstr2USeq` equals
`τ • cstr2Drift`. -/
theorem cstr2_order1_vf_eq (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bchSwitchedVF 1 cstr2Alpha τ (driftlessVectorField cstr2Drift cstr2G cstr2USeq) x =
      τ • cstr2Drift x := by
  simp only [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_zero, bchMultiStepVF_cons_cons,
    bchMultiStepVF_singleton, bchStepVF_apply, Finset.Icc_self, Finset.sum_singleton]
  have hd : dynkinCompositions 1 = [[(0, 1)], [(1, 0)]] := by
    rw [dynkinCompositions_succ]
    simp [pairsWithSum_def, List.range_succ, dynkinCompositions_zero]
  have hc1 : (dynkinTermCoeff [(0, 1)] : ℝ) = 1 := by
    rw [dynkinTermCoeff_cons]; norm_num [Nat.factorial]
  have hc2 : (dynkinTermCoeff [(1, 0)] : ℝ) = 1 := by
    rw [dynkinTermCoeff_cons]; norm_num [Nat.factorial]
  simp only [vfBchDynkinHomog_apply, hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, dynkinWordList_cons, dynkinWordList_nil, List.replicate_zero, List.replicate_one,
    List.nil_append, List.append_nil, vfIteratedBracketRight_singleton, hc1, hc2, one_smul]
  ext i
  fin_cases i <;>
    simp [cstr2Alpha, cstr2USeq, driftlessVectorField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Corollary 1 (`\label{cor1}`, `L556`; `v1` Theorem 2 and Remark 2) Bendixson equilibrium
characterization for `cstr2Drift` on `cstr2Box`. -/
theorem cstr2_bendixson_drift {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ cstr2Box) :
    HasFlowValue cstr2Box cstr2Drift τ x₀ x₀ ↔ cstr2Drift x₀ = 0 := by
  have hcd : ContDiffOn ℝ 1 cstr2Drift cstr2Box :=
    ((cstr2Drift_analyticOnNhd.mono cstr2Box_subset_domain).contDiffOn
      cstr2Box_isOpen.uniqueDiffOn).of_le le_top
  have hdiv : ∀ᵐ x ∂volume.restrict cstr2Box, divergence cstr2Drift x < 0 :=
    (ae_restrict_iff' cstr2Box_isOpen.measurableSet).mpr <|
      Eventually.of_forall fun x hx ↦ by linarith [cstr2_div_drift_neg_on_box hx.1 hx.2]
  exact hasFlowValue_fixed_iff_eq_zero_of_ae_div_neg cstr2Box_isOpen cstr2Box_isSimplyConnected
    hcd hdiv hτ hx₀

/-- First-order Bendixson equilibrium characterization (`M = 1`, Table 1 `L536-550`, Corollary 1
`L556`) on `cstr2Box`. -/
theorem cstr2_bendixson_order1 {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ cstr2Box) :
    HasFlowValue cstr2Box
      (bchSwitchedVF 1 cstr2Alpha τ (driftlessVectorField cstr2Drift cstr2G cstr2USeq)) 1 x₀ x₀ ↔
      bchSwitchedVF 1 cstr2Alpha τ (driftlessVectorField cstr2Drift cstr2G cstr2USeq) x₀ = 0 := by
  let F₁ := bchSwitchedVF 1 cstr2Alpha τ (driftlessVectorField cstr2Drift cstr2G cstr2USeq)
  have hF₁_eq : F₁ = fun y ↦ τ • cstr2Drift y := funext (cstr2_order1_vf_eq τ)
  have hcd : ContDiffOn ℝ 1 F₁ cstr2Box := by
    rw [hF₁_eq]
    exact (((cstr2Drift_analyticOnNhd.mono cstr2Box_subset_domain).contDiffOn
      cstr2Box_isOpen.uniqueDiffOn).of_le le_top).const_smul τ
  have hdiv : ∀ᵐ x ∂volume.restrict cstr2Box, divergence F₁ x < 0 := by
    refine (ae_restrict_iff' cstr2Box_isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hdiff : DifferentiableAt ℝ cstr2Drift x :=
      (cstr2Drift_analyticOnNhd x (cstr2Box_subset_domain hx)).differentiableAt
    have hfd : fderiv ℝ F₁ x = τ • fderiv ℝ cstr2Drift x := by
      rw [hF₁_eq]; exact fderiv_const_smul hdiff τ
    have hdx : divergence F₁ x = τ * divergence cstr2Drift x := by
      rw [divergence_eq_trace, divergence_eq_trace, hfd]
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (τ • (fderiv ℝ cstr2Drift x).toLinearMap) = _
      rw [map_smul, smul_eq_mul]
    rw [hdx]; nlinarith [cstr2_div_drift_neg_on_box hx.1 hx.2]
  exact hasFlowValue_fixed_iff_eq_zero_of_ae_div_neg cstr2Box_isOpen cstr2Box_isSimplyConnected
    hcd hdiv zero_lt_one hx₀

/-- Explicit Table 1 (`L536-550`, `L543`) `F^{(2)}` formula (`(1/8)[f₁, f₂]`) via
`jacobianMatrix cstr2Drift x`. -/
theorem cstr2_lieBracket_f1_f2 (x : EuclideanSpace ℝ (Fin 2)) :
    ((1 / 8 : ℝ) • VectorField.lieBracket ℝ
      (driftlessVectorField cstr2Drift cstr2G cstr2USeq 0)
      (driftlessVectorField cstr2Drift cstr2G cstr2USeq 1) x).ofLp =
      (1 / 4 : ℝ) • (jacobianMatrix cstr2Drift x *ᵥ ![1798 / 1000, 6663 / 100000]) := by
  have hg : ∀ j y, cstr2G j y = EuclideanSpace.single j (1 : ℝ) := cstr2G_apply
  have hJ0 := jacobianMatrix_controlAffineField_of_const (f₀ := cstr2Drift) hg x (cstr2USeq 0)
  have hJ1 := jacobianMatrix_controlAffineField_of_const (f₀ := cstr2Drift) hg x (cstr2USeq 1)
  have hdiff : ((ODE.controlAffineField cstr2Drift cstr2G (cstr2USeq 0)) x).ofLp -
      ((ODE.controlAffineField cstr2Drift cstr2G (cstr2USeq 1)) x).ofLp =
      (2 : ℝ) • ![1798 / 1000, 6663 / 100000] := by
    ext i; fin_cases i <;>
      simp [cstr2USeq, EuclideanSpace.single, Fin.isValue,
        Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  change (1 / 8 : ℝ) • (VectorField.lieBracket ℝ _ _ x).ofLp = _
  rw [vectorFieldBracket_euclidean_eq, show driftlessVectorField cstr2Drift cstr2G cstr2USeq 0 =
      ODE.controlAffineField cstr2Drift cstr2G (cstr2USeq 0) from
        driftlessVectorField_def _ _ _ 0,
    show driftlessVectorField cstr2Drift cstr2G cstr2USeq 1 =
      ODE.controlAffineField cstr2Drift cstr2G (cstr2USeq 1) from
        driftlessVectorField_def _ _ _ 1,
    hJ0, hJ1, ← Matrix.mulVec_sub, hdiff, Matrix.mulVec_smul, smul_smul]
  norm_num

end CSTRTwoState

/-! ### 2. Section 4.2 (`L583-682`): Nonisothermal CSTR `A → B → Product` -/

section CSTRThreeState

/-- Physical temperature domain `D = {x ∈ ℝ³ | x₃ > 0}` for `\eqref{CSTR3_affine}` (`L585-587`).
-/
def cstr3Domain : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 2}
theorem cstr3Domain_def : cstr3Domain = {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2} := by rfl
@[simp] theorem mem_cstr3Domain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cstr3Domain ↔ 0 < x 2 := by rfl

/-- Control box `U = [0.5, 1.5] × [300, 400]` for `\eqref{CSTR3_affine}` (`L613`). -/
def cstr3U : Set (Fin 2 → ℝ) := {u | u 0 ∈ Icc (1 / 2) (3 / 2) ∧ u 1 ∈ Icc 300 400}
theorem cstr3U_def :
    cstr3U = {u : Fin 2 → ℝ | u 0 ∈ Icc (1 / 2) (3 / 2) ∧ u 1 ∈ Icc 300 400} := by rfl
@[simp] theorem mem_cstr3U_iff {u : Fin 2 → ℝ} :
    u ∈ cstr3U ↔ u 0 ∈ Icc (1 / 2) (3 / 2) ∧ u 1 ∈ Icc 300 400 := by rfl

/-- Drift vector field `f₀` for `\eqref{CSTR3_affine}` (`L591-595`, `L598-609`). -/
def cstr3Drift (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
  let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
  WithLp.toLp 2 ![-((1 + r₁) * x 0), r₁ * x 0 - (1 + r₂) * x 1,
    -(x 2 + (-50000) * r₁ * x 0 / 4200 + (-70000) * r₂ * x 1 / 4200)]
theorem cstr3Drift_def : cstr3Drift = fun x ↦
    let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
    let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
    WithLp.toLp 2 ![-((1 + r₁) * x 0), r₁ * x 0 - (1 + r₂) * x 1,
      -(x 2 + (-50000) * r₁ * x 0 / 4200 + (-70000) * r₂ * x 1 / 4200)] := by rfl
@[simp] theorem cstr3Drift_apply (x : EuclideanSpace ℝ (Fin 3)) : cstr3Drift x =
    let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
    let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
    WithLp.toLp 2 ![-((1 + r₁) * x 0), r₁ * x 0 - (1 + r₂) * x 1,
      -(x 2 + (-50000) * r₁ * x 0 / 4200 + (-70000) * r₂ * x 1 / 4200)] := by rfl

/-- Constant control fields `g₁ = (1, 0, 0)ᵀ`, `g₂ = (0, 0, 1)ᵀ` (`\eqref{CSTR3_affine}`, `L589`).
-/
def cstr3G : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 2 1]
theorem cstr3G_def : cstr3G =
    ![fun _ ↦ EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ EuclideanSpace.single 2 1] := by rfl
@[simp] theorem cstr3G_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    cstr3G j x = if j = 0 then EuclideanSpace.single 0 (1 : ℝ) else
      EuclideanSpace.single 2 1 := by fin_cases j <;> rfl

/-- Numerical Lyapunov matrix `Q` from Section 4.2 (`L655-660` of
`BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`). -/
def cstr3MPaper : Matrix (Fin 3) (Fin 3) ℝ :=
  !![321045 / 10000, 13812 / 10000, 41283 / 10000;
     13812 / 10000,  5365 / 10000,  1375 / 10000;
     41283 / 10000,  1375 / 10000,  6974 / 10000]
theorem cstr3MPaper_def : cstr3MPaper =
    !![321045 / 10000, 13812 / 10000, 41283 / 10000;
       13812 / 10000,  5365 / 10000,  1375 / 10000;
       41283 / 10000,  1375 / 10000,  6974 / 10000] := by rfl

/-- Certified closed convex neighborhood of the steady equilibrium `\bar x` (`L610`, `L663`). -/
def cstr3CertifiedBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (368 / 1000) (369 / 1000) ∧ x 1 ∈ Icc (618 / 1000) (620 / 1000) ∧
       x 2 ∈ Icc (35773 / 100) (35774 / 100)}
theorem cstr3CertifiedBox_def : cstr3CertifiedBox =
    {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Icc (368 / 1000) (369 / 1000) ∧
      x 1 ∈ Icc (618 / 1000) (620 / 1000) ∧ x 2 ∈ Icc (35773 / 100) (35774 / 100)} := by rfl
@[simp] theorem mem_cstr3CertifiedBox_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cstr3CertifiedBox ↔ x 0 ∈ Icc (368 / 1000) (369 / 1000) ∧
      x 1 ∈ Icc (618 / 1000) (620 / 1000) ∧ x 2 ∈ Icc (35773 / 100) (35774 / 100) := by rfl

theorem cstr3Domain_isOpen : IsOpen cstr3Domain := by
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := (EuclideanSpace.proj 2).continuous
  rw [cstr3Domain_def, show {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2} =
      (fun x ↦ x 2) ⁻¹' Ioi 0 by rfl]
  exact isOpen_Ioi.preimage h2

theorem cstr3CertifiedBox_subset_domain : cstr3CertifiedBox ⊆ cstr3Domain := fun _ hx ↦ by
  rw [mem_cstr3CertifiedBox_iff] at hx; rw [mem_cstr3Domain_iff]; linarith [hx.2.2.1]

theorem cstr3CertifiedBox_isClosed : IsClosed cstr3CertifiedBox := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := (EuclideanSpace.proj 2).continuous
  have heq : cstr3CertifiedBox =
      ((fun x ↦ x 0) ⁻¹' Icc (368 / 1000) (369 / 1000) ∩
       (fun x ↦ x 1) ⁻¹' Icc (618 / 1000) (620 / 1000)) ∩
       (fun x ↦ x 2) ⁻¹' Icc (35773 / 100) (35774 / 100) := by
    ext x; simp [and_assoc]
  rw [heq]; exact ((isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)).inter
    (isClosed_Icc.preimage h2)

theorem cstr3CertifiedBox_convex : Convex ℝ cstr3CertifiedBox := by
  have box1 : ∀ (i : Fin 3) (a b : ℝ), Convex ℝ
      {x : EuclideanSpace ℝ (Fin 3) | (EuclideanSpace.proj (𝕜 := ℝ) i) x ∈ Icc a b} :=
    fun i a b ↦ by
      have hl := convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.isLinear a
      have hu := convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.isLinear b
      convert hl.inter hu using 1; ext x; simp [mem_Icc]
  have heq : cstr3CertifiedBox =
      ({x : EuclideanSpace ℝ (Fin 3) |
          (EuclideanSpace.proj (𝕜 := ℝ) 0) x ∈ Icc (368 / 1000) (369 / 1000)} ∩
       {x : EuclideanSpace ℝ (Fin 3) |
          (EuclideanSpace.proj (𝕜 := ℝ) 1) x ∈ Icc (618 / 1000) (620 / 1000)}) ∩
       {x : EuclideanSpace ℝ (Fin 3) |
          (EuclideanSpace.proj (𝕜 := ℝ) 2) x ∈ Icc (35773 / 100) (35774 / 100)} := by
    ext x; simp [and_assoc]
  rw [heq]; exact ((box1 0 _ _).inter (box1 1 _ _)).inter (box1 2 _ _)

/-- Printed §4.2 box `D₀ = {x | |xᵢ - x̄ᵢ| ≤ δᵢ x̄ᵢ}` (`δ = (0.3, 0.65, 0.999)`, `L663`). -/
def cstr3PaperD0 (xBar : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0 - xBar 0| ≤ (3 / 10 : ℝ) * xBar 0 ∧
    |x 1 - xBar 1| ≤ (65 / 100 : ℝ) * xBar 1 ∧
    |x 2 - xBar 2| ≤ (999 / 1000 : ℝ) * xBar 2}
theorem cstr3PaperD0_def (xBar : EuclideanSpace ℝ (Fin 3)) :
    cstr3PaperD0 xBar = {x : EuclideanSpace ℝ (Fin 3) |
      |x 0 - xBar 0| ≤ (3 / 10 : ℝ) * xBar 0 ∧
      |x 1 - xBar 1| ≤ (65 / 100 : ℝ) * xBar 1 ∧
      |x 2 - xBar 2| ≤ (999 / 1000 : ℝ) * xBar 2} := by rfl
@[simp] theorem mem_cstr3PaperD0_iff {x xBar : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cstr3PaperD0 xBar ↔ |x 0 - xBar 0| ≤ (3 / 10 : ℝ) * xBar 0 ∧
      |x 1 - xBar 1| ≤ (65 / 100 : ℝ) * xBar 1 ∧
      |x 2 - xBar 2| ≤ (999 / 1000 : ℝ) * xBar 2 := by rfl

theorem cstr3PaperD0_subset_domain {xBar : EuclideanSpace ℝ (Fin 3)} (hx2 : 0 < xBar 2) :
    cstr3PaperD0 xBar ⊆ cstr3Domain := fun _ hx ↦ by
  rw [mem_cstr3PaperD0_iff] at hx
  rw [mem_cstr3Domain_iff]
  linarith [(abs_sub_le_iff.mp hx.2.2).2]

theorem cstr3PaperD0_isClosed (xBar : EuclideanSpace ℝ (Fin 3)) :
    IsClosed (cstr3PaperD0 xBar) := by
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ |x i - xBar i| :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs
  have heq : cstr3PaperD0 xBar =
      ((fun x ↦ |x 0 - xBar 0|) ⁻¹' Iic ((3 / 10 : ℝ) * xBar 0) ∩
       (fun x ↦ |x 1 - xBar 1|) ⁻¹' Iic ((65 / 100 : ℝ) * xBar 1)) ∩
       (fun x ↦ |x 2 - xBar 2|) ⁻¹' Iic ((999 / 1000 : ℝ) * xBar 2) := by
    ext x; simp [and_assoc]
  rw [heq]
  exact ((isClosed_Iic.preimage (hc 0)).inter (isClosed_Iic.preimage (hc 1))).inter
    (isClosed_Iic.preimage (hc 2))

theorem cstr3PaperD0_convex (xBar : EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ (cstr3PaperD0 xBar) := by
  have box1 (i : Fin 3) (d : ℝ) : Convex ℝ
      {x : EuclideanSpace ℝ (Fin 3) |
        |((EuclideanSpace.proj (𝕜 := ℝ) i) x) - xBar i| ≤ d} := by
    have hl := convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.isLinear
      (xBar i - d)
    have hu := convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.isLinear
      (xBar i + d)
    convert hl.inter hu using 1
    ext x
    simp only [PiLp.proj_apply, mem_ofPred_eq, ContinuousLinearMap.coe_coe,
      mem_inter_iff, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq : cstr3PaperD0 xBar =
      ({x : EuclideanSpace ℝ (Fin 3) |
          |((EuclideanSpace.proj (𝕜 := ℝ) 0) x) - xBar 0| ≤ (3 / 10 : ℝ) * xBar 0} ∩
       {x : EuclideanSpace ℝ (Fin 3) |
          |((EuclideanSpace.proj (𝕜 := ℝ) 1) x) - xBar 1| ≤ (65 / 100 : ℝ) * xBar 1}) ∩
       {x : EuclideanSpace ℝ (Fin 3) |
          |((EuclideanSpace.proj (𝕜 := ℝ) 2) x) - xBar 2| ≤ (999 / 1000 : ℝ) * xBar 2} := by
    ext x; simp [and_assoc]
  rw [heq]
  exact ((box1 0 _).inter (box1 1 _)).inter (box1 2 _)

theorem cstr3CertifiedBox_subset_cstr3PaperD0 {xBar : EuclideanSpace ℝ (Fin 3)}
    (hxBar : xBar ∈ cstr3CertifiedBox) :
    cstr3CertifiedBox ⊆ cstr3PaperD0 xBar := fun _ hx ↦ by
  obtain ⟨hx0, hx1, hx2⟩ := mem_cstr3CertifiedBox_iff.mp hx
  obtain ⟨hb0, hb1, hb2⟩ := mem_cstr3CertifiedBox_iff.mp hxBar
  refine mem_cstr3PaperD0_iff.mpr ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩,
    abs_sub_le_iff.mpr ⟨?_, ?_⟩, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2,
      hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2]

private lemma cstr3Drift_eq_sum (x : EuclideanSpace ℝ (Fin 3)) :
    let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
    let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
    cstr3Drift x = (-((1 + r₁) * x 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (r₁ * x 0 - (1 + r₂) * x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-(x 2 + (-50000) * r₁ * x 0 / 4200 + (-70000) * r₂ * x 1 / 4200)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem cstr3Drift_analyticOnNhd : AnalyticOnNhd ℝ cstr3Drift cstr3Domain := by
  intro x hx
  have hx2 : x 2 ≠ 0 := (mem_cstr3Domain_iff.mp hx).ne'
  have hp0 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt x
  have hp1 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt x
  have hp2 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).analyticAt x
  have hinv2 : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2)⁻¹) x := hp2.inv hx2
  have hrate : ∀ (A c : ℝ), AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      A * Real.exp (c / ((8314 / 1000 : ℝ) * y 2))) x := fun A c ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        A * Real.exp (c / ((8314 / 1000 : ℝ) * y 2))) =
        fun y ↦ A * Real.exp ((c / (8314 / 1000 : ℝ)) * (y 2)⁻¹) := by ext y; congr 2; ring
    rw [heq]
    exact (analyticAt_const : AnalyticAt ℝ (fun _ ↦ A) x).fun_mul
      (((analyticAt_const : AnalyticAt ℝ (fun _ ↦ c / (8314 / 1000 : ℝ)) x).fun_mul
        hinv2).rexp)
  have hr1 := hrate 72000000000 (-72750)
  have hr2 := hrate 10000000000 (-80000)
  rw [show cstr3Drift = fun y ↦
      (-((1 + (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2))) * y 0)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      ((72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2)) * y 0 -
          (1 + (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * y 2))) * y 1) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-(y 2 + (-50000) * ((72000000000 : ℝ) *
          Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2))) * y 0 / 4200 +
          (-70000) * ((10000000000 : ℝ) *
          Real.exp (-80000 / ((8314 / 1000 : ℝ) * y 2))) * y 1 / 4200)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext cstr3Drift_eq_sum]
  have hc0 := (((analyticAt_const : AnalyticAt ℝ (fun _ ↦ (1 : ℝ)) x).fun_add hr1).fun_mul
    hp0).fun_neg.fun_smul
    (analyticAt_const : AnalyticAt ℝ (fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x)
  have hc1 := ((hr1.fun_mul hp0).fun_sub
    (((analyticAt_const : AnalyticAt ℝ (fun _ ↦ (1 : ℝ)) x).fun_add hr2).fun_mul hp1)).fun_smul
    (analyticAt_const : AnalyticAt ℝ (fun _ ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) x)
  have hc2 := (((hp2.fun_add ((((analyticAt_const : AnalyticAt ℝ (fun _ ↦ (-50000 : ℝ)) x).fun_mul
    hr1).fun_mul hp0).div_const (c := 4200))).fun_add
    ((((analyticAt_const : AnalyticAt ℝ (fun _ ↦ (-70000 : ℝ)) x).fun_mul hr2).fun_mul
      hp1).div_const (c := 4200))).fun_neg).fun_smul
    (analyticAt_const : AnalyticAt ℝ (fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x)
  exact (hc0.fun_add hc1).fun_add hc2

theorem cstr3G_analyticOnNhd (j : Fin 2) : AnalyticOnNhd ℝ (cstr3G j) cstr3Domain := by
  intro x _; fin_cases j <;> exact analyticAt_const

private lemma cstr3Drift_hasFDerivAt {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cstr3Domain) :
    let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
    let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
    let dr₁ := r₁ * 72750 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
    let dr₂ := r₂ * 80000 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    HasFDerivAt cstr3Drift
      (((-(1 + r₁)) • p0 + (-x 0 * dr₁) • p2).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
       ((r₁ • p0 + (-(1 + r₂)) • p1) +
          (x 0 * dr₁ - x 1 * dr₂) • p2).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
       (((250 / 21 : ℝ) * r₁) • p0 + ((50 / 3 : ℝ) * r₂) • p1 +
          ((-1 + (250 / 21 : ℝ) * x 0 * dr₁ + (50 / 3 : ℝ) * x 1 * dr₂) • p2)).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) x := by
  intro r₁ r₂ dr₁ dr₂ p0 p1 p2
  have hx2 : x 2 ≠ 0 := (mem_cstr3Domain_iff.mp hx).ne'
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) p2 x := p2.hasFDerivAt
  have hinv2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2)⁻¹)
      (-(x 2 ^ 2)⁻¹ • p2) x :=
    (hasDerivAt_inv hx2).comp_hasFDerivAt x hp2
  have hrate : ∀ (A E : ℝ), HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      A * Real.exp (-E / ((8314 / 1000 : ℝ) * y 2)))
      (((A * Real.exp (-E / ((8314 / 1000 : ℝ) * x 2)) * E) /
        ((8314 / 1000 : ℝ) * x 2 ^ 2)) • p2) x := fun A E ↦ by
    have h := (HasFDerivAt.exp (hinv2.const_mul (-E / (8314 / 1000 : ℝ)))).const_mul A
    simp only [smul_smul] at h
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by congr 2; ring)).congr_fderiv
      ?_
    ext v; simp only [smul_apply, smul_eq_mul]
    rw [show -E / (8314 / 1000 : ℝ) * (x 2)⁻¹ = -E / ((8314 / 1000 : ℝ) * x 2) by ring]; ring
  have hR1 := hrate 72000000000 72750
  have hR2 := hrate 10000000000 80000
  have hc0 := (((hasFDerivAt_const 1 x).fun_add hR1).fun_mul hp0).fun_neg
  have hc1 := (hR1.fun_mul hp0).fun_sub (((hasFDerivAt_const 1 x).fun_add hR2).fun_mul hp1)
  have hc2 := ((hp2.fun_add (((hR1.const_mul (-50000)).fun_mul hp0).const_mul
    (1 / 4200 : ℝ))).fun_add (((hR2.const_mul (-70000)).fun_mul hp1).const_mul
      (1 / 4200 : ℝ))).fun_neg
  rw [show cstr3Drift = fun y ↦
      (-((1 + (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2))) * y 0)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      ((72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2)) * y 0 -
          (1 + (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * y 2))) * y 1) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-(y 2 + (-50000) * ((72000000000 : ℝ) *
          Real.exp (-72750 / ((8314 / 1000 : ℝ) * y 2))) * y 0 / 4200 +
          (-70000) * ((10000000000 : ℝ) *
          Real.exp (-80000 / ((8314 / 1000 : ℝ) * y 2))) * y 1 / 4200)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext cstr3Drift_eq_sum]
  convert ((hc0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
    (hc1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_add
    (hc2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) using 1
  · ext y i; fin_cases i
    · simp
    · simp
    · simp; ring
  · ext v i; fin_cases i <;>
      simp [r₁, r₂, dr₁, dr₂, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul] <;> ring

/-- Explicit Jacobian matrix of `cstr3Drift` on `cstr3Domain`. -/
theorem cstr3Drift_jacobianMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cstr3Domain) :
    jacobianMatrix cstr3Drift x =
      let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
      let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
      let p₁ := x 0 * r₁ * 72750 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
      let p₂ := x 1 * r₂ * 80000 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
      !![-(1 + r₁), 0, -p₁; r₁, -(1 + r₂), p₁ - p₂;
         (250 / 21 : ℝ) * r₁, (50 / 3 : ℝ) * r₂,
           -1 + (250 / 21 : ℝ) * p₁ + (50 / 3 : ℝ) * p₂] := by
  ext i j; rw [jacobianMatrix_apply, (cstr3Drift_hasFDerivAt hx).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, EuclideanSpace.proj] <;> ring

theorem cstr3MPaper_isHermitian : cstr3MPaper.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [cstr3MPaper]

theorem cstr3MPaper_posDef : cstr3MPaper.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨cstr3MPaper_isHermitian, fun v hv ↦ ?_⟩
  let a := v 0; let b := v 1; let c := v 2
  let d₀ : ℝ := 321045 / 10000
  let l₁₀ : ℝ := (13812 / 10000) / d₀
  let l₂₀ : ℝ := (41283 / 10000) / d₀
  let d₁ : ℝ := 5365 / 10000 - d₀ * l₁₀ ^ 2
  let l₂₁ : ℝ := (1375 / 10000 - d₀ * l₁₀ * l₂₀) / d₁
  let d₂ : ℝ := 6974 / 10000 - d₀ * l₂₀ ^ 2 - d₁ * l₂₁ ^ 2
  have hd₀ : 0 < d₀ := by norm_num [d₀]
  have hd₁ : 0 < d₁ := by norm_num [d₁, d₀, l₁₀]
  have hd₂ : 0 < d₂ := by norm_num [d₂, d₁, d₀, l₁₀, l₂₀, l₂₁]
  have hid : star v ⬝ᵥ cstr3MPaper *ᵥ v =
      d₀ * (a + l₁₀ * b + l₂₀ * c) ^ 2 + d₁ * (b + l₂₁ * c) ^ 2 + d₂ * c ^ 2 := by
    dsimp only [a, b, c, d₀, l₁₀, l₂₀, d₁, l₂₁, d₂]
    norm_num [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, cstr3MPaper]
    ring
  rw [hid]
  have hq0 : 0 ≤ d₀ * (a + l₁₀ * b + l₂₀ * c) ^ 2 := mul_nonneg hd₀.le (sq_nonneg _)
  have hq1 : 0 ≤ d₁ * (b + l₂₁ * c) ^ 2 := mul_nonneg hd₁.le (sq_nonneg _)
  have hq2 : 0 ≤ d₂ * c ^ 2 := mul_nonneg hd₂.le (sq_nonneg _)
  by_contra hle; push Not at hle
  have hc0 : c = 0 := by
    have : d₂ * c ^ 2 ≤ 0 := by linarith
    have hc2 : c ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c))
  have hb0 : b = 0 := by
    have hb1 : d₁ * b ^ 2 ≤ 0 := by
      have : d₁ * (b + l₂₁ * c) ^ 2 ≤ 0 := by linarith
      simpa [hc0] using this
    have hb2 : b ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hb2 (sq_nonneg b))
  have ha0 : a = 0 := by
    have ha1 : d₀ * a ^ 2 ≤ 0 := by
      have : d₀ * (a + l₁₀ * b + l₂₀ * c) ^ 2 ≤ 0 := by linarith
      simpa [hb0, hc0] using this
    have ha2 : a ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

private lemma exp_one_gt_271828 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg zero_le_one 10
  have hs : (271828 / 100000 : ℝ) ≤ ∑ i ∈ Finset.range 10, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hs.trans h

private lemma exp_one_lt_271829 : Real.exp 1 ≤ (271829 / 100000 : ℝ) :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma cstr3_rate_ge {A E T lo : ℝ} (k : ℕ) (r : ℝ) (hlo : 0 < lo) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (harg : E / ((8314 / 1000 : ℝ) * T) ≤ k + r)
    (hnum : lo * ((271829 / 100000 : ℝ) ^ k * ((∑ m ∈ Finset.range 7, r ^ m / m.factorial) +
      r ^ 7 * 8 / ((Nat.factorial 7 : ℝ) * 7))) ≤ A) :
    lo ≤ A * Real.exp (-E / ((8314 / 1000 : ℝ) * T)) := by
  have hexp : Real.exp (E / ((8314 / 1000 : ℝ) * T)) ≤ A / lo := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp ((k : ℝ) + r) = (Real.exp 1) ^ k * Real.exp r := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
    have hk := pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_lt_271829 k
    have hr := Real.exp_bound' hr0 hr1 (n := 7) (by norm_num)
    exact (h1.trans (h2 ▸ mul_le_mul hk hr (Real.exp_nonneg r) (by positivity))).trans
      ((le_div_iff₀ hlo).mpr (by linarith))
  rw [show -E / ((8314 / 1000 : ℝ) * T) = -(E / ((8314 / 1000 : ℝ) * T)) by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hexp hlo.le
  rwa [mul_div_cancel₀ _ hlo.ne'] at this

private lemma cstr3_rate_le {A E T hi : ℝ} (k : ℕ) (r : ℝ) (hhi : 0 < hi) (hr0 : 0 ≤ r)
    (harg : (k : ℝ) + r ≤ E / ((8314 / 1000 : ℝ) * T))
    (hnum : A ≤ hi * ((271828 / 100000 : ℝ) ^ k * (∑ m ∈ Finset.range 7, r ^ m / m.factorial))) :
    A * Real.exp (-E / ((8314 / 1000 : ℝ) * T)) ≤ hi := by
  have hexp : A / hi ≤ Real.exp (E / ((8314 / 1000 : ℝ) * T)) := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp ((k : ℝ) + r) = (Real.exp 1) ^ k * Real.exp r := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
    have hk := pow_le_pow_left₀ (by positivity) exp_one_gt_271828 k
    have hr := Real.sum_le_exp_of_nonneg hr0 7
    exact ((div_le_iff₀ hhi).mpr (by linarith)).trans
      ((mul_le_mul hk hr (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
        (h2 ▸ h1))
  rw [show -E / ((8314 / 1000 : ℝ) * T) = -(E / ((8314 / 1000 : ℝ) * T)) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hexp hhi.le
  rwa [mul_div_cancel₀ _ hhi.ne'] at this

private lemma cstr3_rate1_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * a)) ≤
      (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * b)) := by
  have harg : -72750 / ((8314 / 1000 : ℝ) * a) ≤ -72750 / ((8314 / 1000 : ℝ) * b) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)

private lemma cstr3_rate2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * a)) ≤
      (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * b)) := by
  have harg : -80000 / ((8314 / 1000 : ℝ) * a) ≤ -80000 / ((8314 / 1000 : ℝ) * b) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)

/-- Existence of the steady-state equilibrium `\bar x` (`u = ![1, 350]`, `L608-610`) inside
`cstr3CertifiedBox`. -/
theorem exists_cstr3Equil :
    ∃ xBar ∈ cstr3CertifiedBox,
      xBar 0 ∈ Icc (3682 / 10000 : ℝ) (3684 / 10000) ∧
      xBar 1 ∈ Icc (6188 / 10000 : ℝ) (6190 / 10000) ∧
      xBar 2 ∈ Icc (35773 / 100 : ℝ) (35774 / 100) ∧
      ODE.controlAffineField cstr3Drift cstr3G ![1, 350] xBar = 0 := by
  let r₁ : ℝ → ℝ := fun T ↦ (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * T))
  let r₂ : ℝ → ℝ := fun T ↦ (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * T))
  let x₀f : ℝ → ℝ := fun T ↦ 1 / (1 + r₁ T)
  let x₁f : ℝ → ℝ := fun T ↦ r₁ T / ((1 + r₁ T) * (1 + r₂ T))
  let res : ℝ → ℝ := fun T ↦
    350 + (250 / 21 : ℝ) * r₁ T * x₀f T + (50 / 3 : ℝ) * r₂ T * x₁f T - T
  have hr1_lo_T : (171514 / 100000 : ℝ) ≤ r₁ (357734 / 1000) :=
    cstr3_rate_ge 24 (11509 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2_lo_T : (20812 / 1000000 : ℝ) ≤ r₂ (357734 / 1000) :=
    cstr3_rate_ge 26 (89799 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr1_hi_T : r₁ (357737 / 1000) ≤ (171570 / 100000 : ℝ) :=
    cstr3_rate_le 24 (9203 / 20000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2_hi_T : r₂ (357737 / 1000) ≤ (20821 / 1000000 : ℝ) :=
    cstr3_rate_le 26 (3591 / 4000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hfrac_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → a / (1 + a) ≤ b / (1 + b) := fun ha hab ↦ by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hres_pos : 0 ≤ res (357734 / 1000) := by
    have h1p : (1 : ℝ) + r₁ (357734 / 1000) ≠ 0 := by positivity
    have h2p : (1 : ℝ) + r₂ (357734 / 1000) ≠ 0 := by positivity
    have hq1 := hfrac_mono (by norm_num) hr1_lo_T
    have hq2 := hfrac_mono (by norm_num) hr2_lo_T
    have hprod : (171514 / 100000 : ℝ) / (1 + 171514 / 100000) *
        ((20812 / 1000000 : ℝ) / (1 + 20812 / 1000000)) ≤
        r₁ (357734 / 1000) * x₀f (357734 / 1000) *
          (r₂ (357734 / 1000) / (1 + r₂ (357734 / 1000))) := by
      rw [show r₁ (357734 / 1000) * x₀f (357734 / 1000) =
          r₁ (357734 / 1000) / (1 + r₁ (357734 / 1000)) by dsimp [x₀f]; ring]
      exact mul_le_mul hq1 hq2 (by positivity) (by positivity)
    have hres_eq : res (357734 / 1000) =
        350 + (250 / 21 : ℝ) * (r₁ (357734 / 1000) / (1 + r₁ (357734 / 1000))) +
        (50 / 3 : ℝ) * (r₁ (357734 / 1000) * x₀f (357734 / 1000) *
          (r₂ (357734 / 1000) / (1 + r₂ (357734 / 1000)))) - (357734 / 1000) := by
      dsimp only [res, x₀f, x₁f]; field_simp
    rw [hres_eq]
    nlinarith [show r₁ (357734 / 1000) * x₀f (357734 / 1000) =
      r₁ (357734 / 1000) / (1 + r₁ (357734 / 1000)) by dsimp [x₀f]; ring]
  have hres_neg : res (357737 / 1000) ≤ 0 := by
    have h1p : (1 : ℝ) + r₁ (357737 / 1000) ≠ 0 := by positivity
    have h2p : (1 : ℝ) + r₂ (357737 / 1000) ≠ 0 := by positivity
    have hq1 := hfrac_mono (by positivity) hr1_hi_T
    have hq2 := hfrac_mono (by positivity) hr2_hi_T
    have hprod : r₁ (357737 / 1000) * x₀f (357737 / 1000) *
        (r₂ (357737 / 1000) / (1 + r₂ (357737 / 1000))) ≤
        (171570 / 100000 : ℝ) / (1 + 171570 / 100000) *
        ((20821 / 1000000 : ℝ) / (1 + 20821 / 1000000)) := by
      rw [show r₁ (357737 / 1000) * x₀f (357737 / 1000) =
          r₁ (357737 / 1000) / (1 + r₁ (357737 / 1000)) by dsimp [x₀f]; ring]
      exact mul_le_mul hq1 hq2 (by positivity) (by positivity)
    have hres_eq : res (357737 / 1000) =
        350 + (250 / 21 : ℝ) * (r₁ (357737 / 1000) / (1 + r₁ (357737 / 1000))) +
        (50 / 3 : ℝ) * (r₁ (357737 / 1000) * x₀f (357737 / 1000) *
          (r₂ (357737 / 1000) / (1 + r₂ (357737 / 1000)))) - (357737 / 1000) := by
      dsimp only [res, x₀f, x₁f]; field_simp
    rw [hres_eq]
    nlinarith [show r₁ (357737 / 1000) * x₀f (357737 / 1000) =
      r₁ (357737 / 1000) / (1 + r₁ (357737 / 1000)) by dsimp [x₀f]; ring]
  have hcont : ContinuousOn res (Icc (357734 / 1000) (357737 / 1000)) := by
    have hrc : ∀ A E : ℝ, ContinuousOn (fun T : ℝ ↦ A * Real.exp (E / ((8314 / 1000 : ℝ) * T)))
        (Icc (357734 / 1000) (357737 / 1000)) := fun A E ↦
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun T hT ↦ by positivity [show 0 < T by linarith [hT.1]]))
    have hr1c := hrc 72000000000 (-72750)
    have hr2c := hrc 10000000000 (-80000)
    have hx0c : ContinuousOn x₀f (Icc (357734 / 1000) (357737 / 1000)) :=
      continuousOn_const.div (continuousOn_const.add hr1c) fun T _ ↦ by positivity
    have hx1c : ContinuousOn x₁f (Icc (357734 / 1000) (357737 / 1000)) :=
      hr1c.div ((continuousOn_const.add hr1c).mul (continuousOn_const.add hr2c))
        fun T _ ↦ by positivity
    exact (((continuousOn_const.add ((continuousOn_const.mul hr1c).mul hx0c)).add
      ((continuousOn_const.mul hr2c).mul hx1c)).sub continuousOn_id)
  obtain ⟨Tstar, hTstar, hres0⟩ :=
    intermediate_value_Icc' (by norm_num : (357734 / 1000 : ℝ) ≤ 357737 / 1000) hcont
      ⟨hres_neg, hres_pos⟩
  let xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀f Tstar, x₁f Tstar, Tstar]
  have hr1_bd : r₁ Tstar ∈ Icc (171514 / 100000 : ℝ) (171570 / 100000) :=
    ⟨hr1_lo_T.trans (cstr3_rate1_mono (by norm_num) hTstar.1),
     (cstr3_rate1_mono (by linarith [hTstar.1]) hTstar.2).trans hr1_hi_T⟩
  have hr2_bd : r₂ Tstar ∈ Icc (20812 / 1000000 : ℝ) (20821 / 1000000) :=
    ⟨hr2_lo_T.trans (cstr3_rate2_mono (by norm_num) hTstar.1),
     (cstr3_rate2_mono (by linarith [hTstar.1]) hTstar.2).trans hr2_hi_T⟩
  have h1p : (1 : ℝ) + r₁ Tstar ≠ 0 := by positivity
  have h2p : (1 : ℝ) + r₂ Tstar ≠ 0 := by positivity
  have hx0_bd : xBar 0 ∈ Icc (3682 / 10000 : ℝ) (3684 / 10000) := by
    change x₀f Tstar ∈ _; dsimp [x₀f]; refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith [hr1_bd.1])]; nlinarith [hr1_bd.2]
    · rw [div_le_iff₀ (by linarith [hr1_bd.1])]; nlinarith [hr1_bd.1]
  have hx1_bd : xBar 1 ∈ Icc (6188 / 10000 : ℝ) (6190 / 10000) := by
    change x₁f Tstar ∈ _; dsimp [x₁f]
    have hq_lo := hfrac_mono (by norm_num) hr1_bd.1
    have hq_hi := hfrac_mono (by positivity) hr1_bd.2
    have hd_lo : (1 + 20812 / 1000000 : ℝ) ≤ 1 + r₂ Tstar := by linarith [hr2_bd.1]
    have hd_hi : 1 + r₂ Tstar ≤ (1 + 20821 / 1000000 : ℝ) := by linarith [hr2_bd.2]
    rw [show r₁ Tstar / ((1 + r₁ Tstar) * (1 + r₂ Tstar)) =
        (r₁ Tstar / (1 + r₁ Tstar)) / (1 + r₂ Tstar) by field_simp]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  have hx2_bd : xBar 2 ∈ Icc (35773 / 100 : ℝ) (35774 / 100) := by
    change Tstar ∈ _; exact ⟨by linarith [hTstar.1], by linarith [hTstar.2]⟩
  have hxBox : xBar ∈ cstr3CertifiedBox :=
    ⟨⟨by linarith [hx0_bd.1], by linarith [hx0_bd.2]⟩,
     ⟨by linarith [hx1_bd.1], by linarith [hx1_bd.2]⟩, hx2_bd⟩
  refine ⟨xBar, hxBox, hx0_bd, hx1_bd, hx2_bd, ?_⟩
  have hxB0 : xBar 0 = x₀f Tstar := rfl
  have hxB1 : xBar 1 = x₁f Tstar := rfl
  have hxB2 : xBar 2 = Tstar := rfl
  have hG00 : cstr3G 0 xBar 0 = 1 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hG01 : cstr3G 0 xBar 1 = 0 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hG02 : cstr3G 0 xBar 2 = 0 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hG10 : cstr3G 1 xBar 0 = 0 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hG11 : cstr3G 1 xBar 1 = 0 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hG12 : cstr3G 1 xBar 2 = 1 := by simp [cstr3G_apply, EuclideanSpace.single]
  have hu0 : (![1, 350] : Fin 2 → ℝ) 0 = 1 := rfl
  have hu1 : (![1, 350] : Fin 2 → ℝ) 1 = 350 := rfl
  have hd0 : cstr3Drift xBar 0 = -((1 + r₁ Tstar) * x₀f Tstar) := by
    simp [cstr3Drift_apply, r₁, hxB0, hxB2]
  have hd1 : cstr3Drift xBar 1 = r₁ Tstar * x₀f Tstar - (1 + r₂ Tstar) * x₁f Tstar := by
    simp [cstr3Drift_apply, r₁, r₂, hxB0, hxB1, hxB2]
  have hd2 : cstr3Drift xBar 2 =
      -(Tstar + (-50000) * r₁ Tstar * x₀f Tstar / 4200 +
        (-70000) * r₂ Tstar * x₁f Tstar / 4200) := by
    simp [cstr3Drift_apply, r₁, r₂, hxB0, hxB1, hxB2]
  have hc0 : ODE.controlAffineField cstr3Drift cstr3G ![1, 350] xBar 0 = 0 := by
    simp only [ODE.controlAffineField_apply, PiLp.add_apply, Fin.sum_univ_two, Fin.isValue,
      PiLp.smul_apply, smul_eq_mul, hd0, hG00, hG10, hu0, hu1]
    dsimp [x₀f, r₁]; field_simp; ring
  have hc1 : ODE.controlAffineField cstr3Drift cstr3G ![1, 350] xBar 1 = 0 := by
    simp only [ODE.controlAffineField_apply, PiLp.add_apply, Fin.sum_univ_two, Fin.isValue,
      PiLp.smul_apply, smul_eq_mul, hd1, hG01, hG11, hu0, hu1]
    dsimp [x₀f, x₁f, r₁, r₂]; field_simp; ring
  have hc2 : ODE.controlAffineField cstr3Drift cstr3G ![1, 350] xBar 2 = 0 := by
    simp only [ODE.controlAffineField_apply, PiLp.add_apply, Fin.sum_univ_two, Fin.isValue,
      PiLp.smul_apply, smul_eq_mul, hd2, hG02, hG12, hu0, hu1]
    have hres_z : res Tstar = 0 := hres0
    dsimp only [res, x₀f, x₁f, r₁, r₂] at hres_z ⊢
    field_simp at hres_z ⊢
    linarith [hres_z]
  ext i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

private lemma cstr3_entry_bound_on_box {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cstr3CertifiedBox) (i j : Fin 3) :
    let J := jacobianMatrix cstr3Drift x
    |(cstr3MPaper * J + Jᵀ * cstr3MPaper + 1) i j| ≤ 1 / 10 := by
  intro J
  have hxD : x ∈ cstr3Domain := cstr3CertifiedBox_subset_domain hx
  have hx2_pos : 0 < x 2 := mem_cstr3Domain_iff.mp hxD
  obtain ⟨hx0, hx1, hx2⟩ := mem_cstr3CertifiedBox_iff.mp hx
  set r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * x 2))
  set r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * x 2))
  set p₁ := x 0 * r₁ * 72750 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
  set p₂ := x 1 * r₂ * 80000 / ((8314 / 1000 : ℝ) * x 2 ^ 2)
  have hr1_35773 : (17145 / 10000 : ℝ) ≤
      (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * (35773 / 100))) :=
    cstr3_rate_ge 24 (4607 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr1_35774 : (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * (35774 / 100))) ≤
      (17163 / 10000 : ℝ) :=
    cstr3_rate_le 24 (2299 / 5000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2_35773 : (2079 / 100000 : ℝ) ≤
      (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * (35773 / 100))) :=
    cstr3_rate_ge 26 (1797 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2_35774 : (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * (35774 / 100))) ≤
      (2084 / 100000 : ℝ) :=
    cstr3_rate_le 26 (359 / 400) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr1_lo := hr1_35773.trans (cstr3_rate1_mono (by norm_num) hx2.1)
  have hr1_hi := (cstr3_rate1_mono hx2_pos hx2.2).trans hr1_35774
  have hr2_lo := hr2_35773.trans (cstr3_rate2_mono (by norm_num) hx2.1)
  have hr2_hi := (cstr3_rate2_mono hx2_pos hx2.2).trans hr2_35774
  have hden_lo : (8314 / 1000 : ℝ) * (35773 / 100) ^ 2 ≤ (8314 / 1000 : ℝ) * x 2 ^ 2 := by
    nlinarith [hx2.1, hx2.2]
  have hden_hi : (8314 / 1000 : ℝ) * x 2 ^ 2 ≤ (8314 / 1000 : ℝ) * (35774 / 100) ^ 2 := by
    nlinarith [hx2.1, hx2.2]
  have hr1_nn : 0 ≤ r₁ := by positivity
  have hr2_nn : 0 ≤ r₂ := by positivity
  have hx0_nn : 0 ≤ x 0 := by linarith [hx0.1]
  have hx1_nn : 0 ≤ x 1 := by linarith [hx1.1]
  change (17145 / 10000 : ℝ) ≤ r₁ at hr1_lo
  change r₁ ≤ (17163 / 10000 : ℝ) at hr1_hi
  change (2079 / 100000 : ℝ) ≤ r₂ at hr2_lo
  change r₂ ≤ (2084 / 100000 : ℝ) at hr2_hi
  have hp1_lo : (431 / 10000 : ℝ) ≤ p₁ := by
    have hnum : (368 / 1000 : ℝ) * (17145 / 10000) * 72750 ≤ x 0 * r₁ * 72750 := by
      nlinarith [hx0.1, hr1_lo, hr1_nn, hx0_nn]
    dsimp [p₁]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hp1_hi : p₁ ≤ (434 / 10000 : ℝ) := by
    have hnum : x 0 * r₁ * 72750 ≤ (369 / 1000 : ℝ) * (17163 / 10000) * 72750 := by
      nlinarith [hx0.2, hr1_hi, hx0_nn, hr1_nn]
    dsimp [p₁]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hp2_lo : (96 / 100000 : ℝ) ≤ p₂ := by
    have hnum : (618 / 1000 : ℝ) * (2079 / 100000) * 80000 ≤ x 1 * r₂ * 80000 := by
      nlinarith [hx1.1, hr2_lo, hr2_nn, hx1_nn]
    dsimp [p₂]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hp2_hi : p₂ ≤ (98 / 100000 : ℝ) := by
    have hnum : x 1 * r₂ * 80000 ≤ (620 / 1000 : ℝ) * (2084 / 100000) * 80000 := by
      nlinarith [hx1.2, hr2_hi, hx1_nn, hr2_nn]
    dsimp [p₂]; rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [show J = !![-(1 + r₁), 0, -p₁; r₁, -(1 + r₂), p₁ - p₂;
      (250 / 21 : ℝ) * r₁, (50 / 3 : ℝ) * r₂, -1 + (250 / 21 : ℝ) * p₁ + (50 / 3 : ℝ) * p₂] from
    cstr3Drift_jacobianMatrix hxD]
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
       Fin.sum_univ_three, cstr3MPaper, Matrix.of_apply, Matrix.vecHead, Matrix.vecTail,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue];
     norm_num; rw [abs_le]; constructor <;>
       linarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi, hp1_lo, hp1_hi, hp2_lo, hp2_hi])

/-- Certified Lyapunov LMI `\eqref{Lyapunov_LMI}` / `\eqref{LMI_f0}` (`L427`, `L435`, `L663`)
with `cstr3MPaper` (`Q` at `L655-660`) and `β = 1 / 2` on `cstr3CertifiedBox`. -/
theorem cstr3_lyapunovLMI_on_certifiedBox :
    IsLyapunovLMI cstr3MPaper (1 / 2) cstr3CertifiedBox cstr3Drift := by
  rw [isLyapunovLMI_iff]
  refine ⟨cstr3MPaper_posDef, by norm_num, fun x hx ↦ ?_⟩
  let J := jacobianMatrix cstr3Drift x
  let Q1 : Matrix (Fin 3) (Fin 3) ℝ := cstr3MPaper * J + Jᵀ * cstr3MPaper + 1
  have hQ1_symm : Q1.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Q1, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, (Matrix.isHermitian_iff_isSymm.mp cstr3MPaper_isHermitian).eq]; abel
  have hhalf_symm : ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm])
  have hQ1_le : Q1 ≤ (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hQ1_symm hhalf_symm]
    intro v
    have hdot : ⟪v, Q1.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ Q1 *ᵥ v.ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM Q1 v v
    have hrhs : ⟪v, ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin v⟫_ℝ =
        (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hdot, hrhs]
    have hcs : (∑ i : Fin 3, |v i|) ^ 2 ≤ (3 : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 := sq_abs (v 0); have h1 := sq_abs (v 1); have h2 := sq_abs (v 2)
      nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 0| - |v 2|), sq_nonneg (|v 1| - |v 2|)]
    have hbound : v.ofLp ⬝ᵥ Q1 *ᵥ v.ofLp ≤ (1 / 10 : ℝ) * (∑ i : Fin 3, |v i|) ^ 2 := by
      calc v.ofLp ⬝ᵥ Q1 *ᵥ v.ofLp
          = ∑ i : Fin 3, ∑ j : Fin 3, v i * (Q1 i j * v j) := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i * (Q1 i j * v j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i| * ((1 / 10 : ℝ) * |v j|) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (cstr3_entry_bound_on_box hx i j) (abs_nonneg _))
              (abs_nonneg _)
        _ = (1 / 10 : ℝ) * (∑ i : Fin 3, |v i|) ^ 2 := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
    linarith [sq_nonneg ‖v‖]
  have h1 : Q1 + (-1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
      (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simpa [add_comm] using add_le_add_right hQ1_le (-1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hL : Q1 + (-1 : Matrix (Fin 3) (Fin 3) ℝ) = cstr3MPaper * J + Jᵀ * cstr3MPaper := by
    simp [Q1]
  have hR : (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-1 : Matrix (Fin 3) (Fin 3) ℝ) =
      -((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]; norm_num
    · simp [hij]
  rwa [hL, hR] at h1

/-- Every eigenvalue of the drift Jacobian at any point of `cstr3CertifiedBox` (in particular
`\bar x`) has strictly negative real part (Remark 3 `\label{rem3}`, `L437`, `L653`, `L666`). -/
theorem cstr3_jacobian_isHurwitzStable_at_equil {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cstr3CertifiedBox) :
    ∀ z : ℂ, Polynomial.aeval z (jacobianMatrix cstr3Drift x).charpoly = 0 → z.re < 0 :=
  rem3_lmi_implies_hurwitz cstr3_lyapunovLMI_on_certifiedBox hx

/-- Instantiation of Theorem 2 (`\label{thm2}`, `L342-358`, `L670`) and Remark 3 (`\label{rem3}`,
`L418-439`, `L666`) on `cstr3CertifiedBox` for `\eqref{CSTR3_affine}`
(`BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`). -/
theorem cstr3_thm2_applied {u : ℝ → Fin 2 → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hτ : 0 < τ) (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ cstr3U)
    (hu_per : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + τ) = u t)
    (hx : IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin 3),
      IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u xStar ∧
      Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∃ K > 0, ∃ c > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u y →
          (∀ t ≥ 0, ‖y t - xStar t‖ ≤ K * Real.exp (-c * t) * ‖y 0 - xStar 0‖) ∧
          Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) := by
  have hf₀ : ContDiffOn ℝ 1 cstr3Drift cstr3Domain :=
    (cstr3Drift_analyticOnNhd.contDiffOn cstr3Domain_isOpen.uniqueDiffOn).of_le le_top
  exact rem3_thm2_const_lmi_existsUnique_periodic_attractive cstr3Domain_isOpen
    cstr3CertifiedBox_subset_domain cstr3CertifiedBox_isClosed cstr3CertifiedBox_convex hf₀
    cstr3G_apply cstr3_lyapunovLMI_on_certifiedBox hτ hu_lp hu_mem hu_per hx

/-- Concrete steady-control witness (`u ≡ ![1, 350]`, `x ≡ xBar`) demonstrating joint
satisfiability of every hypothesis of `cstr3_thm2_applied`. -/
theorem cstr3_steady_witness :
    ∃ xBar ∈ cstr3CertifiedBox,
      let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 350]
      let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ xBar
      IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u x ∧
      (∃ xStar : ℝ → EuclideanSpace ℝ (Fin 3),
        IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u xStar ∧
        Function.Periodic xStar 1 ∧ (∀ t ≥ 0, xStar t = xBar)) := by
  obtain ⟨xBar, hxBar_box, -, -, -, hxBar_eq⟩ := exists_cstr3Equil
  let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 350]
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ xBar
  have hu_in : ![1, 350] ∈ cstr3U := by simp; norm_num
  have hx_sol : IsCaratheodoryControlSolution cstr3CertifiedBox cstr3U cstr3Drift cstr3G u x := by
    rw [isCaratheodoryControlSolution_iff]
    refine ⟨fun _ _ ↦ hxBar_box, Eventually.of_forall fun _ ↦ hu_in,
      fun b _ ↦ contDiffOn_const.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ ?_⟩
    rw [show ODE.controlAffineField cstr3Drift cstr3G (u t) (x t) = 0 from hxBar_eq]
    exact hasDerivAt_const t xBar
  have hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))) :=
    memLp_top_of_bound aestronglyMeasurable_const ‖(![1, 350] : Fin 2 → ℝ)‖
      (Eventually.of_forall fun _ ↦ le_rfl)
  obtain ⟨xStar, hxStar_sol, hxStar_per, -, -, huniq⟩ :=
    cstr3_thm2_applied zero_lt_one hu_lp (Eventually.of_forall fun _ ↦ hu_in)
      (Eventually.of_forall fun _ ↦ rfl) hx_sol
  exact ⟨xBar, hxBar_box, hx_sol, xStar, hxStar_sol, hxStar_per,
    fun t ht ↦ (huniq x hx_sol (fun _ _ ↦ rfl) t ht).symm⟩

open scoped Matrix.Norms.L2Operator in
/-- Certified quadratic Finsler–Lyapunov function `V(x, δx) = δxᵀ Q δx` (`\eqref{Vquad}`) with
`Q = cstr3MPaper` (`L655-660`) on `cstr3Domain` and control-affine decay `\eqref{Vdot}` on
`cstr3CertifiedBox` for every control `u : ℝ → Fin 2 → ℝ` (Remark 3 `\label{rem3}`, `L418-439`,
and Section 4.2 `L663-670` of `BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`). -/
theorem cstr3_finslerLyapunov_on_certifiedBox :
    let V := quadFinslerLyapunov cstr3MPaper
    IsFinslerLyapunov cstr3Domain V (Matrix.minEig cstr3MPaper) ‖cstr3MPaper‖ 2 ∧
      ∀ u : ℝ → Fin 2 → ℝ,
        IsFinslerLyapunovControlDecay cstr3CertifiedBox V cstr3Drift cstr3G u
          (fun r ↦ ((1 / 2 : ℝ) / ‖cstr3MPaper‖) * r) := by
  refine ⟨quadFinslerLyapunov_isFinslerLyapunov (by norm_num) cstr3MPaper_posDef cstr3Domain,
    fun u ↦ ?_⟩
  exact quadFinslerLyapunov_controlDecay_of_const_lmi (n := 3) (m := 2) (by norm_num)
    (c := ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 2 1])
    (fun j x ↦ by fin_cases j <;> rfl) cstr3_lyapunovLMI_on_certifiedBox u

end CSTRThreeState

end

end Papers.arxiv_2603_20935
